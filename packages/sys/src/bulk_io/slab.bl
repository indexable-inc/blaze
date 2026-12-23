//! Fixed, 2 MiB-aligned hugepage slab pool allocated once per worker and reused across tasks.
//!
//! Eliminates per-file `mmap`/`munmap` churn and cross-core TLB shootdowns across Linux, macOS,
//! and Windows using exclusively existing `blaze-sys` VM primitives.

use core::ptr::NonNull;
use core::sync::atomic::{AtomicU64, Ordering};

use super::{BulkError, BulkOp, FixedSlabPoolOpts, SLAB_ALIGN, SlabBacking};
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use super::SlabPolicy;

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use crate::linux::{Advice, MapFlags, Prot, madvise, mmap, munmap};
#[cfg(target_os = "macos")]
use crate::posix::io::{MapFlags, Prot, mmap, munmap};
#[cfg(windows)]
use crate::windows::memory::{
    MEM_COMMIT, MEM_RESERVE, MemFree, PAGE_NOACCESS, PAGE_READWRITE, VirtualAlloc, virtual_free,
};

/// Monotonic slab identifier distinguishing recycled virtual addresses across `io_uring` buffer
/// registrations (`IORING_REGISTER_BUFFERS`).
static NEXT_SLAB_ID: AtomicU64 = AtomicU64::new(1);

/// A nonempty byte count divisible by a power of two and representable as
/// a slice length. The OS must separately guarantee a live, aligned base.
#[must_use]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AlignedByteLen<const ALIGN: usize>(usize);

impl<const ALIGN: usize> AlignedByteLen<ALIGN> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn new(bytes: usize) -> Option<Self> {
        if ALIGN.is_power_of_two() && bytes != 0
            && bytes <= usize::from_ne_bytes(isize::MAX.to_ne_bytes())
            && bytes & ALIGN.wrapping_sub(1) == 0
        {
            Some(Self(bytes))
        } else {
            None
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn get(self) -> usize {
        self.0
    }

    #[cfg(any(
        windows,
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    #[blaze::noalloc]
    fn reservation(self) -> Result<usize, BulkError> {
        self.get().checked_add(ALIGN).and_then(Self::new).map(Self::get)
            .ok_or(BulkError::InvalidArg {
                op: BulkOp::SlabAlloc,
                what: "over-allocated slab length exceeds isize::MAX",
            })
    }

    #[blaze::noalloc]
    fn rounded(bytes: usize) -> Option<Self> {
        let mask = ALIGN.wrapping_sub(1);
        Self::new(bytes.checked_add(mask)? & !mask)
    }
}

/// Reusable upfront 2 MiB-aligned slab pool partitioned into `slot_count` fixed slots of
/// `slot_bytes` each.
pub struct FixedSlabPool {
    id: u64,
    base: NonNull<u8>,
    /// Original OS reservation base on Windows (`VirtualFree(MEM_RELEASE)` requires the exact base).
    #[cfg(windows)]
    reserve_base: NonNull<core::ffi::c_void>,
    slot_bytes: usize,
    slot_count: usize,
    total_len: AlignedByteLen<SLAB_ALIGN>,
    backing: SlabBacking,
}

// SAFETY: the process-wide mapping moves with its sole owner. Writes require
// an exclusive pool borrow, including until any kernel writes have completed.
unsafe impl Send for FixedSlabPool {}

impl FixedSlabPool {
    /// Allocates a fresh 2 MiB-aligned slab pool once with `opts`.
    #[blaze::noalloc]
    pub fn try_new(opts: FixedSlabPoolOpts) -> Result<Self, BulkError> {
        if opts.slot_bytes == 0 || opts.slot_count == 0 {
            return Err(BulkError::InvalidArg {
                op: BulkOp::SlabAlloc,
                what: "slot_bytes and slot_count must be non-zero",
            });
        }
        let raw_bytes = opts.slot_bytes.checked_mul(opts.slot_count).ok_or(BulkError::InvalidArg {
            op: BulkOp::SlabAlloc,
            what: "slab pool byte length overflows usize",
        })?;
        let total_len = AlignedByteLen::<SLAB_ALIGN>::rounded(raw_bytes).ok_or(BulkError::InvalidArg {
            op: BulkOp::SlabAlloc,
            what: "aligned slab pool length exceeds isize::MAX",
        })?;

        // Only uniqueness is needed. Reusing an ID could select stale registered pages
        // if the OS also recycles this pool's virtual address.
        let Ok(id) = NEXT_SLAB_ID.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1)) else {
            // Only u64::MAX can cause checked_add(1) to refuse the update.
            return Err(BulkError::InvalidArg {
                op: BulkOp::SlabAlloc,
                what: "slab identity space exhausted",
            });
        };

        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            let (base, backing) = alloc_linux(total_len, opts.policy)?;
            Ok(Self {
                id,
                base,
                slot_bytes: opts.slot_bytes,
                slot_count: opts.slot_count,
                total_len,
                backing,
            })
        }

        #[cfg(target_os = "macos")]
        {
            let _ = opts.policy;
            let base = alloc_aligned_unix(total_len)?;
            Ok(Self {
                id,
                base,
                slot_bytes: opts.slot_bytes,
                slot_count: opts.slot_count,
                total_len,
                backing: SlabBacking::AlignedAnon2M,
            })
        }

        #[cfg(windows)]
        {
            let _ = opts.policy;
            let (reserve_base, base) = alloc_windows(total_len)?;
            Ok(Self {
                id,
                base,
                reserve_base,
                slot_bytes: opts.slot_bytes,
                slot_count: opts.slot_count,
                total_len,
                backing: SlabBacking::VirtualAlloc2M,
            })
        }

        #[cfg(not(any(
            target_os = "macos",
            windows,
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        )))]
        {
            let _ = (id, total_len);
            Err(BulkError::UnsupportedTarget { op: BulkOp::SlabAlloc })
        }
    }

    /// Monotonic identity of this pool allocation (distinguishes recycled virtual addresses).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Logical byte capacity of each slot.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn slot_bytes(&self) -> usize {
        self.slot_bytes
    }

    /// Number of fixed slots in this pool.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn slot_count(&self) -> usize {
        self.slot_count
    }

    /// Total mapped VM byte length (always a multiple of [`SLAB_ALIGN`]).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn total_bytes(&self) -> usize {
        self.total_len.get()
    }

    /// OS VM backing selected when this pool was created.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn backing(&self) -> SlabBacking {
        self.backing
    }

    /// Base pointer of slot 0 (guaranteed 2 MiB aligned).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn as_ptr(&self) -> *const u8 {
        self.base.as_ptr()
    }

    /// Returns `true` when the slab base pointer is aligned to [`SLAB_ALIGN`] (2 MiB).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_2mib_aligned(&self) -> bool {
        (self.base.as_ptr().addr() & (SLAB_ALIGN - 1)) == 0
    }

    /// Borrows slot `slot_index` as an immutable byte slice.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn slot_slice(&self, slot_index: usize) -> Result<&[u8], BulkError> {
        if slot_index >= self.slot_count {
            return Err(BulkError::SlotOutOfRange {
                slot: slot_index,
                slot_count: self.slot_count,
            });
        }
        let offset = slot_index.wrapping_mul(self.slot_bytes);
        // SAFETY: `slot_index < self.slot_count` and `slot_count * slot_bytes <= total_len <= isize::MAX`.
        // The anonymous VM mapping is zero-initialized by the OS and exclusively owned by `self`.
        Ok(unsafe { core::slice::from_raw_parts(self.base.as_ptr().add(offset), self.slot_bytes) })
    }

    /// Borrows slot `slot_index` as a mutable byte slice.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn slot_slice_mut(&mut self, slot_index: usize) -> Result<&mut [u8], BulkError> {
        if slot_index >= self.slot_count {
            return Err(BulkError::SlotOutOfRange {
                slot: slot_index,
                slot_count: self.slot_count,
            });
        }
        let offset = slot_index.wrapping_mul(self.slot_bytes);
        // SAFETY: `slot_index < self.slot_count`, `slot_count * slot_bytes <= total_len <= isize::MAX`,
        // and `&mut self` gives exclusive access to these initially zero-filled bytes.
        Ok(unsafe {
            core::slice::from_raw_parts_mut(self.base.as_ptr().add(offset), self.slot_bytes)
        })
    }

    /// Copies `data` into slot `slot_index` starting at `offset`.
    #[blaze::noalloc]
    pub fn write_slot(
        &mut self,
        slot_index: usize,
        offset: usize,
        data: &[u8],
    ) -> Result<(), BulkError> {
        let slot = self.slot_slice_mut(slot_index)?;
        let end = offset.checked_add(data.len()).ok_or(BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "slot write offset overflows usize",
        })?;
        let Some(dst) = slot.get_mut(offset..end) else {
            return Err(BulkError::BufferTooSmall { needed: end, capacity: slot.len() });
        };
        dst.copy_from_slice(data);
        Ok(())
    }

    /// Fills `out` with `[base_addr, slot_bytes]` iovec pairs for `IORING_REGISTER_BUFFERS`,
    /// returning the number of slots written (`min(self.slot_count, out.len())`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_iovecs(&self, out: &mut [[usize; 2]]) -> usize {
        let count = self.slot_count.min(out.len());
        let base_addr = self.base.as_ptr().expose_provenance();
        let mut idx = 0usize;
        while idx < count {
            if let Some(entry) = out.get_mut(idx) {
                *entry = [base_addr.wrapping_add(idx.wrapping_mul(self.slot_bytes)), self.slot_bytes];
            }
            idx = idx.wrapping_add(1);
        }
        count
    }

    /// Raw mutable pointer to slot `slot_index` (for `io_uring` fixed-buffer SQEs).
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(super) fn slot_ptr(&self, slot_index: usize) -> Result<*mut u8, BulkError> {
        if slot_index >= self.slot_count {
            return Err(BulkError::SlotOutOfRange {
                slot: slot_index,
                slot_count: self.slot_count,
            });
        }
        let offset = slot_index.wrapping_mul(self.slot_bytes);
        Ok(self.base.as_ptr().wrapping_add(offset))
    }
}

impl Drop for FixedSlabPool {
    fn drop(&mut self) {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            // SAFETY: `self` uniquely owns `[self.base, self.base + self.total_len)` and no
            // borrows can outlive `Drop`.
            if let Err(_errno) = unsafe { munmap(self.base, self.total_len.get()) } {
                // Drop has no error channel. The OS reclaims leaked pages at process exit.
            }
        }
        #[cfg(windows)]
        {
            // SAFETY: `self.reserve_base` is the exact base returned by `VirtualAlloc(MEM_RESERVE)`.
            if let Err(_error) = unsafe { virtual_free(self.reserve_base, MemFree::Release) } {
                // Drop cannot return a failed release. Windows reclaims it at process exit.
            }
        }
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[blaze::noalloc]
fn alloc_aligned_unix(length: AlignedByteLen<SLAB_ALIGN>) -> Result<NonNull<u8>, BulkError> {
    let total_len = length.get();
    let over_len = length.reservation()?;
    // SAFETY: anonymous private mapping at a kernel-chosen address; nothing aliases it.
    let raw = unsafe {
        mmap(
            None,
            over_len,
            Prot::READ | Prot::WRITE,
            MapFlags::PRIVATE | MapFlags::ANONYMOUS,
            None,
            0,
        )
    }
    .map_err(|errno| BulkError::Os { op: BulkOp::SlabAlloc, errno })?;

    // Distance to the next boundary modulo SLAB_ALIGN. Both trims are page multiples.
    let leading = raw.as_ptr().addr().wrapping_neg() & (SLAB_ALIGN - 1);
    let trailing = SLAB_ALIGN - leading;
    // SAFETY: leading < SLAB_ALIGN, so both starts are inside the live over-allocation.
    // Derive them before unmapping any part of it.
    let (aligned, tail) = unsafe {
        let aligned = raw.add(leading);
        (aligned, aligned.add(total_len))
    };
    if leading > 0 {
        // SAFETY: the prefix precedes the slab and has never been exposed.
        if let Err(errno) = unsafe { munmap(raw, leading) } {
            // SAFETY: the failed trim left the whole private mapping owned by us.
            unsafe { munmap(raw, over_len) }
                .map_err(|errno| BulkError::Os { op: BulkOp::SlabAlloc, errno })?;
            return Err(BulkError::Os { op: BulkOp::SlabAlloc, errno });
        }
    }
    // SAFETY: the nonempty suffix starts immediately after the slab and is still ours.
    if let Err(errno) = unsafe { munmap(tail, trailing) } {
        // SAFETY: release only the remaining mapping, excluding any freed prefix.
        unsafe { munmap(aligned, over_len - leading) }
            .map_err(|errno| BulkError::Os { op: BulkOp::SlabAlloc, errno })?;
        return Err(BulkError::Os { op: BulkOp::SlabAlloc, errno });
    }
    Ok(aligned)
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
#[blaze::noalloc]
fn alloc_linux(length: AlignedByteLen<SLAB_ALIGN>, policy: SlabPolicy) -> Result<(NonNull<u8>, SlabBacking), BulkError> {
    let total_len = length.get();
    if matches!(policy, SlabPolicy::HugePagePreferred | SlabPolicy::StrictHugetlb) {
        let flags = MapFlags::PRIVATE
            | MapFlags::ANONYMOUS
            | MapFlags::HUGETLB
            | MapFlags::HUGE_2MB;
        // SAFETY: anonymous 2 MiB hugetlb mapping at a kernel-chosen address; nothing aliases it.
        match unsafe { mmap(None, total_len, Prot::READ | Prot::WRITE, flags, None, 0) } {
            Ok(ptr) => return Ok((ptr, SlabBacking::Hugetlb2M)),
            Err(errno) if matches!(policy, SlabPolicy::StrictHugetlb) => {
                return Err(BulkError::Os { op: BulkOp::SlabAlloc, errno });
            }
            Err(_) => {}
        }
    }

    let aligned = alloc_aligned_unix(length)?;
    if matches!(policy, SlabPolicy::HugePagePreferred | SlabPolicy::TransparentHugePage) {
        // SAFETY: `aligned..aligned + total_len` is our freshly mapped 2 MiB-aligned anonymous region.
        if unsafe { madvise(aligned, total_len, Advice::HugePage) }.is_ok() {
            return Ok((aligned, SlabBacking::TransparentHugePage2M));
        }
    }
    Ok((aligned, SlabBacking::AlignedAnon2M))
}

#[cfg(windows)]
#[blaze::noalloc]
fn alloc_windows(
    length: AlignedByteLen<SLAB_ALIGN>,
) -> Result<(NonNull<core::ffi::c_void>, NonNull<u8>), BulkError> {
    let total_len = length.get();
    let reserve_len = length.reservation()?;
    // SAFETY: null base creates a fresh uncommitted virtual reservation owned exclusively by us.
    let raw = unsafe { VirtualAlloc(core::ptr::null(), reserve_len, MEM_RESERVE, PAGE_NOACCESS) };
    let Some(reserve_base) = NonNull::new(raw) else {
        let errno = crate::windows::WinError::last().to_errno();
        return Err(BulkError::Os { op: BulkOp::SlabAlloc, errno });
    };
    let leading = reserve_base.as_ptr().addr().wrapping_neg() & (SLAB_ALIGN - 1);
    let aligned_ptr = reserve_base.as_ptr().cast::<u8>().wrapping_add(leading);
    // SAFETY: leading < SLAB_ALIGN leaves total_len bytes inside our exclusive reservation.
    let committed = unsafe {
        VirtualAlloc(aligned_ptr.cast(), total_len, MEM_COMMIT, PAGE_READWRITE)
    };
    let Some(committed_base) = NonNull::new(committed) else {
        let errno = crate::windows::WinError::last().to_errno();
        // SAFETY: release our entire reservation on commit failure.
        unsafe { virtual_free(reserve_base, MemFree::Release) }
            .map_err(|error| BulkError::Os { op: BulkOp::SlabAlloc, errno: error.to_errno() })?;
        return Err(BulkError::Os { op: BulkOp::SlabAlloc, errno });
    };
    Ok((reserve_base, committed_base.cast::<u8>()))
}
