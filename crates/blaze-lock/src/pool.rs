//! `#![no_std]` OS-page-backed slab and registry backing for [`crate::Contention`] slots and
//! [`crate::graph`]'s active wait table: zero `std::`, zero `alloc::`, and zero global heap
//! traffic on contended lock slow paths.

#![expect(
    unsafe_code,
    reason = "manages anonymous OS page slabs and raw `Contention` / `WaitRow` slot storage"
)]

use core::{
    mem::{ManuallyDrop, align_of, size_of},
    ptr,
};

use crate::raw;

const SLAB_BYTES: usize = 64 * 1024;

#[cold]
fn mapping_failed(operation: &str, len: usize, cause: impl core::fmt::Debug) -> ! {
    crate::fatal(format_args!("blaze-lock: {operation} of {len} bytes failed ({cause:?})"))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn map_pages(len: usize) -> *mut u8 {
    use blaze_sys::posix::io::{MapFlags, Prot, mmap};
    // SAFETY: anonymous private RW mapping with no fixed address hint.
    match unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::PRIVATE | MapFlags::ANONYMOUS, None, 0) } {
        Ok(ptr) => ptr.as_ptr(),
        Err(err) => mapping_failed("mmap", len, err.raw()),
    }
}

#[cfg(windows)]
fn map_pages(len: usize) -> *mut u8 {
    use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
    // SAFETY: anonymous committed RW pages with no fixed address hint.
    match unsafe { virtual_alloc(core::ptr::null_mut(), len, Allocation::COMMIT | Allocation::RESERVE, Protect::ReadWrite) } {
        Ok(ptr) => ptr.as_ptr().cast::<u8>(),
        Err(err) => mapping_failed("VirtualAlloc", len, err),
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn map_pages(len: usize) -> *mut u8 {
    mapping_failed("anonymous page allocation", len, "unsupported target")
}

/// # Safety
/// Pass the original mapping base and length, with no remaining users.
#[cfg(any(target_os = "linux", target_os = "macos"))]
// SAFETY: only grow retires mappings, after moving the entire initialized prefix.
unsafe fn unmap_pages(ptr: *mut u8, len: usize) {
    use core::ptr::NonNull;
    if let Some(nn) = NonNull::new(ptr) {
        // SAFETY: caller guarantees `ptr..ptr + len` came from `map_pages` and is no longer used.
        if let Err(err) = unsafe { blaze_sys::posix::io::munmap(nn, len) } {
            mapping_failed("munmap", len, err.raw());
        }
    }
}

/// # Safety
/// Pass the original reservation base and length, with no remaining users.
#[cfg(windows)]
// SAFETY: only grow retires reservations, after moving the entire initialized prefix.
unsafe fn unmap_pages(ptr: *mut u8, len: usize) {
    use core::ffi::c_void;
    use core::ptr::NonNull;
    use blaze_sys::windows::memory::{MemFree, virtual_free};
    if let Some(nn) = NonNull::new(ptr.cast::<c_void>()) {
        // SAFETY: caller guarantees `ptr` came from `map_pages` and is no longer used.
        if let Err(err) = unsafe { virtual_free(nn, MemFree::Release) } {
            mapping_failed("VirtualFree", len, err);
        }
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
// SAFETY: map_pages never returns on these targets, so no mapping can need release.
unsafe fn unmap_pages(_ptr: *mut u8, _len: usize) {}

// --- Contention slot freelist pool ------------------------------------------------------------

// free_contention recovers the slot from its value pointer. Both fields
// must start at offset zero, which Rust's default union layout does not promise.
#[repr(C)]
union Slot {
    next: *mut Slot,
    value: ManuallyDrop<crate::Contention>,
}

struct Pool {
    free: *mut Slot,
    cur: *mut Slot,
    end: *mut Slot,
}

// SAFETY: the process-wide mappings never move or expire. Only free and unused
// slots are accessible via Pool, and POOL's release/acquire transfers their ownership.
unsafe impl Send for Pool {}

#[expect(
    blaze::process_static,
    reason = "recycles contended-lock slots across the process without global heap traffic"
)]
static POOL: raw::Mutex<Pool> = raw::Mutex::new(Pool {
    free: ptr::null_mut(),
    cur: ptr::null_mut(),
    end: ptr::null_mut(),
});

pub(crate) fn alloc_contention(value: crate::Contention) -> *mut crate::Contention {
    let slot = {
        let mut pool = POOL.lock();
        if !pool.free.is_null() {
            let head = pool.free;
            // SAFETY: every node on `pool.free` is a valid, uninitialized-value `Slot` with `next` set.
            pool.free = unsafe { (*head).next };
            head
        } else {
            if pool.cur == pool.end {
                const STRIDE: usize = size_of::<Slot>();
                const _: () = assert!(STRIDE <= SLAB_BYTES / 16);
                let base = map_pages(SLAB_BYTES);
                // Padding is the distance to the next aligned address modulo
                // align, hence strictly less than one stride even at usize::MAX.
                let padding = (base as usize).wrapping_neg() & (align_of::<Slot>() - 1);
                let count = (SLAB_BYTES - padding) / STRIDE;
                let start = base.wrapping_add(padding).cast::<Slot>();
                pool.cur = start;
                // At least 15 slots fit and padding + count * STRIDE
                // is at most SLAB_BYTES, so end is at most one past this slab.
                pool.end = start.wrapping_add(count);
            }
            let at = pool.cur;
            // cur precedes end in the same mapped slab.
            pool.cur = at.wrapping_add(1);
            at
        }
    };
    // SAFETY: removal under POOL transferred exclusive use of this aligned
    // slot. The C union's value is at offset zero and ManuallyDrop is transparent.
    unsafe {
        ptr::write(&raw mut (*slot).value, ManuallyDrop::new(value));
    }
    slot.cast::<crate::Contention>()
}

/// # Safety
/// Pass a live result of alloc_contention exactly once, after all borrows end.
// SAFETY: the losing CAS owns an unpublished allocation. Meta::drop has
// exclusive access to the winning slot. Neither path retains any borrows.
pub(crate) unsafe fn free_contention(ptr: *mut crate::Contention) {
    // SAFETY: caller guarantees `ptr` came from `alloc_contention` and is no longer referenced.
    unsafe {
        ptr::drop_in_place(ptr);
    }
    let slot = ptr.cast::<Slot>();
    let mut pool = POOL.lock();
    // SAFETY: the zero-offset value pointer retains the slab provenance. No
    // live borrows remain, and POOL protects the new link until publication.
    unsafe {
        (*slot).next = pool.free;
    }
    pool.free = slot;
}

// --- Process-static growable page vector (for graph::WAITS) -----------------------------------

pub(crate) struct PageVec<T> {
    ptr: *mut T,
    len: usize,
    cap: usize,
    mapped_bytes: usize,
}

// SAFETY: PageVec exclusively owns its process-wide mapping. Moving it to
// another thread transfers only the initialized prefix, whose T values are Send.
unsafe impl<T: Send> Send for PageVec<T> {}

impl<T> PageVec<T> {
    pub(crate) const fn new() -> PageVec<T> {
        PageVec { ptr: ptr::null_mut(), len: 0, cap: 0, mapped_bytes: 0 }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        if self.len == 0 {
            return &[];
        }
        // SAFETY: grow checks alignment and the isize byte bound. The initialized
        // prefix stays in this mapping because mutation requires &mut self.
        unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
    }

    pub(crate) fn at(&self, index: usize) -> &T {
        match self.as_slice().get(index) {
            Some(value) => value,
            None => crate::fatal(format_args!(
                "blaze-lock: PageVec::at index {index} out of bounds for length {}", self.len
            )),
        }
    }

    pub(crate) fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    /// Reject over-aligned rows before mapping, even for zero-sized types.
    pub(crate) fn push(&mut self, value: T) -> bool {
        // PageVec retains the mapping base for unmap, so its first element must
        // fit the minimum alignment of an OS page on every supported target.
        if align_of::<T>() > 4096 {
            return false;
        }
        if self.len == self.cap {
            self.grow();
        }
        // SAFETY: exclusive access, len < cap, and grow reserves at least one
        // byte per element even for ZSTs. The aligned tail is uninitialized.
        unsafe {
            self.ptr.add(self.len).write(value);
        }
        self.len += 1;
        true
    }

    pub(crate) fn swap_remove(&mut self, index: usize) -> T {
        if index >= self.len {
            crate::fatal(format_args!(
                "blaze-lock: PageVec::swap_remove index {index} out of bounds for length {}", self.len
            ));
        }
        let last = self.len - 1;
        // SAFETY: both indices are initialized, and &mut self excludes slices.
        // Move each value once and shrink len before any operation can unwind.
        unsafe {
            let removed = self.ptr.add(index).read();
            if index != last {
                let tail = self.ptr.add(last).read();
                self.ptr.add(index).write(tail);
            }
            self.len = last;
            removed
        }
    }

    #[cold]
    fn grow(&mut self) {
        let elem = size_of::<T>().max(1);
        let requested = if self.mapped_bytes == 0 {
            elem.checked_mul(64).and_then(|bytes| bytes.max(4096).checked_next_power_of_two())
        } else {
            self.mapped_bytes.checked_mul(2)
        };
        let Some(new_bytes) = requested.filter(|&bytes| isize::try_from(bytes).is_ok()) else {
            mapping_failed("wait table growth", self.mapped_bytes, "capacity overflow");
        };
        // Initially at least 64 rows, then doubling the mapping at least doubles capacity.
        let new_cap = new_bytes / elem;
        let raw = map_pages(new_bytes);
        if raw as usize % align_of::<T>() != 0 {
            crate::fatal(format_args!(
                "blaze-lock: page mapping of {new_bytes} bytes lacks {}-byte alignment", align_of::<T>()
            ));
        }
        let new_ptr = raw.cast::<T>();
        if self.len > 0 {
            // SAFETY: distinct live mappings, both aligned, len <= old cap <
            // new_cap. Exclusive access lets us move the prefix without dropping it.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr, new_ptr, self.len);
            }
        }
        let old_ptr = self.ptr;
        let old_bytes = self.mapped_bytes;
        // Commit the new mapping before releasing the old pages.
        self.ptr = new_ptr;
        self.cap = new_cap;
        self.mapped_bytes = new_bytes;
        if !old_ptr.is_null() {
            // SAFETY: original, unadjusted base and length. No old slices can
            // coexist with &mut self, and all values now belong to new_ptr.
            unsafe {
                unmap_pages(old_ptr.cast::<u8>(), old_bytes);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use super::PageVec;

    #[test]
    fn page_alignment_is_required_even_for_zero_sized_rows() {
        #[repr(align(8192))]
        struct OverAligned;
        let mut rows = PageVec::new();
        assert!(!rows.push(OverAligned));
        assert_eq!(rows.len(), 0);
        assert_eq!(rows.mapped_bytes, 0);
    }
}
