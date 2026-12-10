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

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn map_pages(len: usize) -> *mut u8 {
    use blaze_sys::posix::io::{MapFlags, Prot, mmap};
    // SAFETY: anonymous private RW mapping with no fixed address hint.
    match unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::PRIVATE | MapFlags::ANONYMOUS, None, 0) } {
        Ok(ptr) => ptr.as_ptr(),
        Err(err) => panic!("blaze-lock: anonymous page allocation of {len} bytes failed (errno {})", err.raw()),
    }
}

#[cfg(windows)]
fn map_pages(len: usize) -> *mut u8 {
    use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
    // SAFETY: anonymous committed RW pages with no fixed address hint.
    match unsafe { virtual_alloc(core::ptr::null_mut(), len, Allocation::COMMIT | Allocation::RESERVE, Protect::ReadWrite) } {
        Ok(ptr) => ptr.as_ptr().cast::<u8>(),
        Err(err) => panic!("blaze-lock: VirtualAlloc of {len} bytes failed ({err:?})"),
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn map_pages(_len: usize) -> *mut u8 {
    panic!("blaze-lock: anonymous page allocation is unsupported on this target")
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
unsafe fn unmap_pages(ptr: *mut u8, len: usize) {
    use core::ptr::NonNull;
    if let Some(nn) = NonNull::new(ptr) {
        // SAFETY: caller guarantees `ptr..ptr + len` came from `map_pages` and is no longer used.
        let _ = unsafe { blaze_sys::posix::io::munmap(nn, len) };
    }
}

#[cfg(windows)]
unsafe fn unmap_pages(ptr: *mut u8, _len: usize) {
    use core::ffi::c_void;
    use core::ptr::NonNull;
    use blaze_sys::windows::memory::{MemFree, virtual_free};
    if let Some(nn) = NonNull::new(ptr.cast::<c_void>()) {
        // SAFETY: caller guarantees `ptr` came from `map_pages` and is no longer used.
        let _ = unsafe { virtual_free(nn, MemFree::Release) };
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
unsafe fn unmap_pages(_ptr: *mut u8, _len: usize) {}

// --- Contention slot freelist pool ------------------------------------------------------------

union Slot {
    next: *mut Slot,
    value: ManuallyDrop<crate::Contention>,
}

struct Pool {
    free: *mut Slot,
    cur: *mut Slot,
    end: *mut Slot,
}

// SAFETY: `Pool` is only accessed while holding `POOL`'s raw mutex; its pointers own
// process-wide anonymous page mappings.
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
                let stride = size_of::<Slot>();
                let align = align_of::<Slot>();
                let bytes = SLAB_BYTES.max(stride * 16);
                let base = map_pages(bytes);
                let base_addr = base.addr();
                let aligned_addr = (base_addr + align - 1) & !(align - 1);
                let avail = bytes.saturating_sub(aligned_addr - base_addr);
                let count = avail / stride;
                assert!(count > 0, "blaze-lock: slab too small for Contention slot");
                let start = base.with_addr(aligned_addr).cast::<Slot>();
                pool.cur = start;
                // SAFETY: `count * size_of::<Slot>() <= avail <= bytes` within the fresh mapping.
                pool.end = unsafe { start.add(count) };
            }
            let at = pool.cur;
            // SAFETY: `pool.cur < pool.end`, both within the same mapped slab.
            pool.cur = unsafe { at.add(1) };
            at
        }
    };
    // SAFETY: `slot` is exclusively owned, aligned for `Slot` (and therefore `Contention`),
    // and valid for writes.
    unsafe {
        ptr::write(&raw mut (*slot).value, ManuallyDrop::new(value));
        (&raw mut (*slot).value).cast::<crate::Contention>()
    }
}

pub(crate) unsafe fn free_contention(ptr: *mut crate::Contention) {
    // SAFETY: caller guarantees `ptr` came from `alloc_contention` and is no longer referenced.
    unsafe {
        ptr::drop_in_place(ptr);
    }
    let slot = ptr.cast::<Slot>();
    let mut pool = POOL.lock();
    // SAFETY: `slot` is exclusively owned after dropping its `Contention` value.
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

// SAFETY: `PageVec<T>` owns its anonymous mapping and its initialized `0..len` prefix of `T`.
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
        // SAFETY: `self.ptr` points to `self.len` initialized elements of `T`.
        unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
    }

    pub(crate) fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub(crate) fn push(&mut self, value: T) {
        if self.len == self.cap {
            self.grow();
        }
        // SAFETY: `self.len < self.cap`, so `self.ptr.add(self.len)` is within the mapping.
        unsafe {
            self.ptr.add(self.len).write(value);
        }
        self.len += 1;
    }

    pub(crate) fn swap_remove(&mut self, index: usize) -> T {
        assert!(index < self.len, "blaze-lock: PageVec::swap_remove index out of bounds");
        let last = self.len - 1;
        // SAFETY: both `index` and `last` are in `0..self.len`.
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
        let new_bytes = if self.mapped_bytes == 0 {
            (64 * elem).max(4096).next_power_of_two()
        } else {
            self.mapped_bytes.checked_mul(2).expect("blaze-lock: wait table overflow")
        };
        let new_cap = new_bytes / elem;
        assert!(new_cap > self.cap, "blaze-lock: wait table growth produced no capacity");
        let raw = map_pages(new_bytes);
        debug_assert_eq!(raw.addr() % align_of::<T>(), 0);
        let new_ptr = raw.cast::<T>();
        if self.len > 0 {
            // SAFETY: `self.ptr` holds `self.len` initialized `T`s and `new_ptr` is disjoint with `new_cap >= self.len`.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr, new_ptr, self.len);
            }
        }
        if !self.ptr.is_null() {
            // SAFETY: elements moved to `new_ptr`; the old mapping is no longer referenced.
            unsafe {
                unmap_pages(self.ptr.cast::<u8>(), self.mapped_bytes);
            }
        }
        self.ptr = new_ptr;
        self.cap = new_cap;
        self.mapped_bytes = new_bytes;
    }
}
