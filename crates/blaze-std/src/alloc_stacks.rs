//! Hardware-floor multi-stack and size-classed allocators for `bstd`.
//!
//! Three orthogonal, `#![no_std]` stack/region allocators plugged directly behind Blaze's
//! canonical allocator interface (`core::alloc::Allocator`, [`blaze_own::Headed`],
//! [`blaze_own::BumpAlloc`], and [`blaze_own::Provide`] for [`Alloc`], [`Bump`], and
//! [`FrameArena`]):
//!
//! | allocator | strategy | reclaim | key invariant |
//! |---|---|---|---|
//! | [`SizeClassAlloc`] | 9 power-of-two bins (`16 B ..= 4 KiB`), contiguous slabs + intrusive LIFO free list | O(1) individual free + O(1) bulk [`SizeClassAlloc::reset`] | L1-hot LIFO reuse, 0% external fragmentation, explicit oversize policy (no silent heap fallback) |
//! | [`DualStackAlloc`] | single contiguous buffer, bottom `output` grows up, top `scratch` grows down | 1-instruction [`DualStackAlloc::with_scratch`] / [`ScratchMark`] rewind of top only | `out_cursor <= scratch_cursor` collision guard; surviving output stays intact with zero copies |
//! | [`VirtualStackAlloc`] | VA-reserved contiguous range (`OsVirtualDriver` over [`Region`] / `blaze-sys`, or [`SimVirtualDriver`] for deterministic tests) | [`VirtualStackAlloc::rewind`] + [`VirtualStackAlloc::decommit_tail`] | demand-committed pages, zero `realloc` copies, stable pointer addresses across growth |
//!
//! All OS virtual memory operations flow exclusively through [`blaze_mem::Region`] (which invokes
//! `blaze-sys` `mmap`/`mprotect`/`madvise`/`munmap` on Unix and `VirtualAlloc`/`VirtualFree` on
//! Windows), with zero raw OS FFI and zero ambient global heap allocation.

use core::alloc::{AllocError, Allocator, AllocatorClone, Layout};
use core::{
    cell::Cell,
    fmt,
    marker::PhantomData,
    mem::{MaybeUninit, size_of},
    num::NonZeroUsize,
    ptr::{self, NonNull},
};

use blaze_mem::{Region, Tag};
use blaze_own::{Alloc, Bump, BumpAlloc, Headed, Header, Provide};

use crate::mem::FrameArena;

// ---------------------------------------------------------------------------
// Shared internal helpers & error types
// ---------------------------------------------------------------------------

/// Number of power-of-two size classes in [`SizeClassAlloc`] (`16 B ..= 4096 B`).
pub const SIZE_CLASS_COUNT: usize = 9;

/// Smallest size class in bytes (`16 B`, always `>= size_of::<usize>()` for intrusive LIFO links).
pub const MIN_SIZE_CLASS: usize = 16;

/// Largest size class in bytes (`4 KiB`).
pub const MAX_SIZE_CLASS: usize = 4096;

/// Exact slot byte size for each of the 9 bins of [`SizeClassAlloc`].
pub const SIZE_CLASS_BYTES: [usize; SIZE_CLASS_COUNT] =
    [16, 32, 64, 128, 256, 512, 1024, 2048, 4096];

/// Target slab carve size (4 KiB) when a size-class bin pulls fresh slots from its backing buffer.
const DEFAULT_SLAB_BYTES: usize = 4096;

/// Empty intrusive LIFO free-list sentinel offset (any valid slot offset is `< backing.len() < usize::MAX`).
const FREE_NONE: usize = usize::MAX;

/// Reserved depth sentinel for [`DualStackAlloc`] if nested scratch scopes ever saturate `u32::MAX`.
const SCRATCH_DEPTH_OVERFLOW: u32 = u32::MAX;

const _: () = assert!(MIN_SIZE_CLASS >= size_of::<usize>());
const _: () = assert!(MIN_SIZE_CLASS >= core::mem::align_of::<usize>());

/// Returns a non-null, properly aligned dangling slice pointer for a zero-sized [`Layout`].
#[inline]
fn dangling_for(layout: Layout) -> NonNull<[u8]> {
    let ptr = match NonZeroUsize::new(layout.align()) {
        Some(align) => NonNull::without_provenance(align),
        None => NonNull::dangling(),
    };
    NonNull::slice_from_raw_parts(ptr, 0)
}

/// Maps `layout` to its [`SizeClassAlloc`] bin index `0..SIZE_CLASS_COUNT`, or `None` when
/// oversized (`size > 4096` or `align > 4096`).
///
/// Every bin `k` aligns its slab to `SIZE_CLASS_BYTES[k]`, so choosing
/// `effective = max(layout.size(), layout.align())` guarantees both size and alignment in one lookup.
#[inline]
#[must_use]
pub const fn size_class_index(layout: Layout) -> Option<usize> {
    let size = layout.size();
    let align = layout.align();
    let effective = if size >= align { size } else { align };
    if effective > MAX_SIZE_CLASS {
        return None;
    }
    if effective <= MIN_SIZE_CLASS {
        return Some(0);
    }
    let pow2 = effective.next_power_of_two();
    let shift = pow2.trailing_zeros() - 4;
    match shift {
        0 => Some(0),
        1 => Some(1),
        2 => Some(2),
        3 => Some(3),
        4 => Some(4),
        5 => Some(5),
        6 => Some(6),
        7 => Some(7),
        8 => Some(8),
        _ => None,
    }
}

/// Error returned when constructing a backing region for [`SizeClassAlloc`] or [`DualStackAlloc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AllocStackError {
    /// Requested backing size is zero.
    ZeroCapacity,
    /// Underlying [`blaze_mem::Region`] reservation failed.
    ReserveFailed { requested: usize },
    /// Underlying [`blaze_mem::Region`] commit failed.
    CommitFailed { requested: usize },
}

impl fmt::Display for AllocStackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            AllocStackError::ZeroCapacity => {
                f.write_str("alloc stack capacity must be greater than zero")
            }
            AllocStackError::ReserveFailed { requested } => {
                write!(f, "failed to reserve {requested} bytes of backing virtual memory")
            }
            AllocStackError::CommitFailed { requested } => {
                write!(f, "failed to commit {requested} bytes of backing virtual memory")
            }
        }
    }
}

impl core::error::Error for AllocStackError {}

/// Error returned when reserving, committing, rewinding, or decommitting a [`VirtualStackAlloc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VirtualMemError {
    /// Requested reservation size is zero or overflows alignment arithmetic.
    InvalidReserveSize { requested: usize },
    /// Page size is zero or not a power of two.
    InvalidPageSize { page_size: usize },
    /// Requested growth exceeds the virtual address reservation capacity.
    ReservationExhausted { reserved: usize, wanted: usize },
    /// Underlying OS or simulated driver refused to reserve virtual address space.
    ReserveFailed { requested: usize },
    /// Underlying OS or simulated driver refused to commit physical backing pages.
    CommitFailed { committed: usize, wanted: usize },
    /// Underlying OS or simulated driver refused to decommit tail pages.
    DecommitFailed { keep: usize, committed: usize },
    /// Rewind mark lies past the current stack cursor.
    InvalidMark { mark: usize, used: usize },
}

impl fmt::Display for VirtualMemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            VirtualMemError::InvalidReserveSize { requested } => {
                write!(f, "invalid virtual reservation size: {requested} bytes")
            }
            VirtualMemError::InvalidPageSize { page_size } => {
                write!(f, "invalid virtual page size: {page_size} bytes (must be a non-zero power of two)")
            }
            VirtualMemError::ReservationExhausted { reserved, wanted } => {
                write!(
                    f,
                    "virtual stack exhausted: wanted {wanted} bytes, reservation holds {reserved} bytes"
                )
            }
            VirtualMemError::ReserveFailed { requested } => {
                write!(f, "virtual driver refused reservation of {requested} bytes")
            }
            VirtualMemError::CommitFailed { committed, wanted } => {
                write!(
                    f,
                    "virtual driver refused commit from {committed} bytes to {wanted} bytes"
                )
            }
            VirtualMemError::DecommitFailed { keep, committed } => {
                write!(
                    f,
                    "virtual driver refused decommit past {keep} bytes (committed {committed} bytes)"
                )
            }
            VirtualMemError::InvalidMark { mark, used } => {
                write!(f, "invalid virtual rewind mark {mark} past current used cursor {used}")
            }
        }
    }
}

impl core::error::Error for VirtualMemError {}

/// Contiguous backing storage for [`SizeClassAlloc`] and [`DualStackAlloc`].
enum Backing<'buf> {
    /// Caller-borrowed byte buffer (stack array, frame slice, or static storage; zero syscalls).
    Borrowed {
        base: NonNull<u8>,
        len: usize,
        _marker: PhantomData<&'buf mut [MaybeUninit<u8>]>,
    },
    /// Owned OS virtual-memory [`Region`] committed up front for `[0, len)` and released on drop.
    Region {
        region: Region,
        len: usize,
    },
}

impl<'buf> Backing<'buf> {
    #[inline]
    fn from_uninit(buf: &'buf mut [MaybeUninit<u8>]) -> Self {
        let len = buf.len();
        let base = NonNull::from(buf).cast::<u8>();
        Backing::Borrowed { base, len, _marker: PhantomData }
    }

    #[inline]
    fn from_bytes(buf: &'buf mut [u8]) -> Self {
        let len = buf.len();
        let base = NonNull::from(buf).cast::<u8>();
        Backing::Borrowed { base, len, _marker: PhantomData }
    }

    fn from_region(bytes: usize, tag: Tag) -> Result<Backing<'static>, AllocStackError> {
        if bytes == 0 {
            return Err(AllocStackError::ZeroCapacity);
        }
        let region = Region::reserve(bytes, tag)
            .map_err(|_| AllocStackError::ReserveFailed { requested: bytes })?;
        region
            .ensure(bytes)
            .map_err(|_| AllocStackError::CommitFailed { requested: bytes })?;
        Ok(Backing::Region { region, len: bytes })
    }

    #[inline]
    fn base(&self) -> NonNull<u8> {
        match self {
            Backing::Borrowed { base, .. } => *base,
            Backing::Region { region, .. } => region.base(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Backing::Borrowed { len, .. } => *len,
            Backing::Region { len, .. } => *len,
        }
    }
}

/// Writes `value` into a freshly allocated block and returns a mutable reference with lifetime `'a`.
///
/// # Safety
///
/// `block` must point to an exclusive, properly aligned allocation of at least `size_of::<T>()`
/// bytes that remains valid and unaliased for the entire lifetime `'a`.
#[expect(
    unsafe_code,
    reason = "initializing a freshly allocated slot and binding it to the allocator borrow lifetime"
)]
#[inline]
unsafe fn init_copy_in<'a, T: Copy>(block: NonNull<[u8]>, value: T) -> &'a mut T {
    let mut ptr = block.cast::<T>();
    // SAFETY: caller guarantees `block` is valid, exclusive, and aligned for `T`.
    unsafe { ptr.write(value) };
    // SAFETY: `ptr` was just initialized with `value` and stays exclusively live for `'a`.
    unsafe { ptr.as_mut() }
}

/// Copies `values` into a freshly allocated block and returns a mutable slice with lifetime `'a`.
///
/// # Safety
///
/// `block` must point to an exclusive, properly aligned allocation of at least
/// `values.len() * size_of::<T>()` bytes that remains valid and unaliased for `'a`.
#[expect(
    unsafe_code,
    reason = "copying a `Copy` slice into freshly allocated memory and forming the resulting slice"
)]
#[inline]
unsafe fn init_slice_copy_in<'a, T: Copy>(block: NonNull<[u8]>, values: &[T]) -> &'a mut [T] {
    let dst = block.cast::<T>();
    if !values.is_empty() && size_of::<T>() > 0 {
        // SAFETY: `dst` is a fresh exclusive allocation of `values.len()` elements of `T`,
        // disjoint from `values`, aligned for `T`.
        unsafe { ptr::copy_nonoverlapping(values.as_ptr(), dst.as_ptr(), values.len()) };
    }
    // SAFETY: `dst` is non-null, aligned for `T`, initialized for `values.len()` elements, and
    // exclusively valid for `'a`.
    unsafe { core::slice::from_raw_parts_mut(dst.as_ptr(), values.len()) }
}

/// Copies `text` into a freshly allocated block and returns a mutable `str` with lifetime `'a`.
///
/// # Safety
///
/// `block` must point to an exclusive allocation of at least `text.len()` bytes that remains
/// valid and unaliased for `'a`.
#[expect(
    unsafe_code,
    reason = "reinterpreting a freshly copied UTF-8 byte buffer as `&mut str`"
)]
#[inline]
unsafe fn init_str_in<'a>(block: NonNull<[u8]>, text: &str) -> &'a mut str {
    // SAFETY: forwarded from caller contract for `block` and `text.as_bytes()`.
    let bytes = unsafe { init_slice_copy_in(block, text.as_bytes()) };
    // SAFETY: `bytes` is an exact byte-for-byte copy of valid UTF-8 `text`.
    unsafe { core::str::from_utf8_unchecked_mut(bytes) }
}

// ---------------------------------------------------------------------------
// 1. SizeClassAlloc: 9 Power-of-Two Bump+LIFO Slab Stacks (16 B ..= 4 KiB)
// ---------------------------------------------------------------------------

/// Policy handling oversized allocations (`size > 4096` or `align > 4096`) in [`SizeClassAlloc`].
///
/// Defaults to [`RefuseOversize`], which returns `Err(AllocError)` cleanly with zero silent
/// global-heap fallback. Callers that want oversized support opt in explicitly with
/// [`SliceOversize`] or [`RegionOversize`].
#[expect(
    unsafe_code,
    reason = "`OversizePolicy` returns raw memory blocks that `SizeClassAlloc` exposes through `Allocator`"
)]
pub unsafe trait OversizePolicy {
    /// Allocates an oversized block matching `layout`, or returns `Err(AllocError)`.
    fn allocate_oversize(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError>;

    /// Frees an oversized block previously returned by [`allocate_oversize`](Self::allocate_oversize).
    ///
    /// # Safety
    ///
    /// `ptr` must have been allocated by `self.allocate_oversize(layout)` and not yet freed or
    /// invalidated by [`reset_oversize`](Self::reset_oversize).
    unsafe fn deallocate_oversize(&self, ptr: NonNull<u8>, layout: Layout);

    /// Resets any bump/slab state in bulk when [`SizeClassAlloc::reset`] runs.
    fn reset_oversize(&mut self);
}

/// Default [`OversizePolicy`]: cleanly refuses allocations larger than `4 KiB` (or aligned above
/// `4 KiB`) with [`AllocError`]. Never falls back to a global heap.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefuseOversize;

// SAFETY: `allocate_oversize` always refuses with `Err(AllocError)`, so no block is ever handed
// out and `deallocate_oversize`/`reset_oversize` are sound no-ops.
#[expect(unsafe_code, reason = "implementing `unsafe trait OversizePolicy` for `RefuseOversize`")]
unsafe impl OversizePolicy for RefuseOversize {
    #[inline]
    fn allocate_oversize(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Err(AllocError)
    }

    #[inline]
    unsafe fn deallocate_oversize(&self, _ptr: NonNull<u8>, _layout: Layout) {}

    #[inline]
    fn reset_oversize(&mut self) {}
}

/// Explicit caller-supplied bump slab handling oversized (`> 4 KiB`) allocations for
/// [`SizeClassAlloc`] with zero syscalls and zero global heap.
pub struct SliceOversize<'s> {
    backing: Backing<'s>,
    cursor: Cell<usize>,
}

impl<'s> SliceOversize<'s> {
    /// Creates an oversize bump slab backed by `buf`.
    #[inline]
    #[must_use]
    pub fn from_slice(buf: &'s mut [MaybeUninit<u8>]) -> Self {
        Self { backing: Backing::from_uninit(buf), cursor: Cell::new(0) }
    }

    /// Creates an oversize bump slab backed by initialized byte slice `buf`.
    #[inline]
    #[must_use]
    pub fn from_bytes(buf: &'s mut [u8]) -> Self {
        Self { backing: Backing::from_bytes(buf), cursor: Cell::new(0) }
    }

    /// Bytes currently consumed in this oversize slab.
    #[inline]
    #[must_use]
    pub fn used(&self) -> usize {
        self.cursor.get()
    }

    /// Total capacity of this oversize slab in bytes.
    #[inline]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.backing.len()
    }
}

// SAFETY: hands out disjoint aligned sub-ranges of `self.backing`; `deallocate_oversize` only
// rewinds the newest block at the top cursor; `reset_oversize` requires `&mut self`.
#[expect(unsafe_code, reason = "implementing `unsafe trait OversizePolicy` over a bump slab")]
unsafe impl OversizePolicy for SliceOversize<'_> {
    fn allocate_oversize(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        let cur = self.cursor.get();
        let base_addr = self.backing.base().addr().get();
        let cur_addr = base_addr.checked_add(cur).ok_or(AllocError)?;
        let aligned_addr = cur_addr.checked_next_multiple_of(layout.align()).ok_or(AllocError)?;
        let start = cur.checked_add(aligned_addr - cur_addr).ok_or(AllocError)?;
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        if end > self.backing.len() {
            return Err(AllocError);
        }
        self.cursor.set(end);
        // SAFETY: `start <= end <= self.backing.len()`, within the live backing buffer.
        let ptr = unsafe { self.backing.base().add(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate_oversize(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let base_addr = self.backing.base().addr().get();
        let Some(start) = ptr.addr().get().checked_sub(base_addr) else {
            return;
        };
        if start.checked_add(layout.size()) == Some(self.cursor.get()) {
            self.cursor.set(start);
        }
    }

    fn reset_oversize(&mut self) {
        self.cursor.set(0);
    }
}

/// Owned virtual-memory bump slab handling oversized (`> 4 KiB`) allocations for
/// [`SizeClassAlloc`], backed by [`blaze_mem::Region`] (demand-committed, released on drop).
pub struct RegionOversize {
    region: Region,
    cursor: Cell<usize>,
}

impl RegionOversize {
    /// Reserves `bytes` of virtual address space for oversized allocations (0 physical pages
    /// committed until an oversized allocation occurs).
    pub fn reserve(bytes: usize, tag: Tag) -> Result<Self, AllocStackError> {
        if bytes == 0 {
            return Err(AllocStackError::ZeroCapacity);
        }
        let region = Region::reserve(bytes, tag)
            .map_err(|_| AllocStackError::ReserveFailed { requested: bytes })?;
        Ok(Self { region, cursor: Cell::new(0) })
    }

    /// Bytes currently consumed in this oversize region.
    #[inline]
    #[must_use]
    pub fn used(&self) -> usize {
        self.cursor.get()
    }

    /// Reserved virtual capacity in bytes.
    #[inline]
    #[must_use]
    pub fn reserved(&self) -> usize {
        self.region.reserved()
    }

    /// Currently committed physical bytes.
    #[inline]
    #[must_use]
    pub fn committed(&self) -> usize {
        self.region.committed()
    }
}

// SAFETY: hands out disjoint aligned sub-ranges of `self.region` after ensuring `region.ensure(end)`
// committed them; `deallocate_oversize` only rewinds the top block; `reset_oversize` requires `&mut self`.
#[expect(unsafe_code, reason = "implementing `unsafe trait OversizePolicy` over `blaze_mem::Region`")]
unsafe impl OversizePolicy for RegionOversize {
    fn allocate_oversize(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        let cur = self.cursor.get();
        let base_addr = self.region.base().addr().get();
        let cur_addr = base_addr.checked_add(cur).ok_or(AllocError)?;
        let aligned_addr = cur_addr.checked_next_multiple_of(layout.align()).ok_or(AllocError)?;
        let start = cur.checked_add(aligned_addr - cur_addr).ok_or(AllocError)?;
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        if end > self.region.reserved() {
            return Err(AllocError);
        }
        self.region.ensure(end).map_err(|_| AllocError)?;
        self.cursor.set(end);
        // SAFETY: `start <= end <= self.region.committed() <= self.region.reserved()`.
        let ptr = unsafe { self.region.base().add(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate_oversize(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let base_addr = self.region.base().addr().get();
        let Some(start) = ptr.addr().get().checked_sub(base_addr) else {
            return;
        };
        if start.checked_add(layout.size()) == Some(self.cursor.get()) {
            self.cursor.set(start);
        }
    }

    fn reset_oversize(&mut self) {
        self.cursor.set(0);
    }
}

/// Per-bin internal state inside [`SizeClassAlloc`].
struct SizeClassBin {
    /// Head byte offset of the intrusive LIFO free list (`FREE_NONE` when empty).
    free_head: Cell<usize>,
    /// Current bump cursor byte offset inside the bin's active contiguous slab.
    slab_cursor: Cell<usize>,
    /// Exclusive end byte offset of the bin's active contiguous slab.
    slab_end: Cell<usize>,
    /// Currently live allocations in this bin.
    live_count: Cell<usize>,
    /// Peak simultaneous live allocations in this bin.
    high_water_count: Cell<usize>,
    /// Number of slots currently queued on the LIFO free list.
    free_list_count: Cell<usize>,
    /// Total slots carved from the backing buffer for this bin since last reset.
    slab_slots_carved: Cell<usize>,
    /// Number of allocations satisfied directly from the intrusive LIFO free list.
    lifo_reuse_hits: Cell<u64>,
    /// Total successful allocations from this bin.
    total_allocs: Cell<u64>,
    /// Total frees returned to this bin.
    total_frees: Cell<u64>,
}

impl SizeClassBin {
    const fn new() -> Self {
        Self {
            free_head: Cell::new(FREE_NONE),
            slab_cursor: Cell::new(0),
            slab_end: Cell::new(0),
            live_count: Cell::new(0),
            high_water_count: Cell::new(0),
            free_list_count: Cell::new(0),
            slab_slots_carved: Cell::new(0),
            lifo_reuse_hits: Cell::new(0),
            total_allocs: Cell::new(0),
            total_frees: Cell::new(0),
        }
    }

    #[inline]
    fn reset_slab(&self) {
        self.free_head.set(FREE_NONE);
        self.slab_cursor.set(0);
        self.slab_end.set(0);
        self.live_count.set(0);
        self.free_list_count.set(0);
        self.slab_slots_carved.set(0);
    }

    #[inline]
    fn record_alloc(&self) {
        let live = self.live_count.get() + 1;
        self.live_count.set(live);
        if live > self.high_water_count.get() {
            self.high_water_count.set(live);
        }
        self.total_allocs.set(self.total_allocs.get() + 1);
    }
}

/// Snapshot of telemetry for a single size-class bin (`16 B ..= 4096 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeClassBinStats {
    /// Fixed slot size in bytes for this bin.
    pub class_bytes: usize,
    /// Number of currently live allocations in this bin.
    pub live_count: usize,
    /// High-water mark of simultaneous live allocations in this bin.
    pub high_water_count: usize,
    /// Number of freed slots currently sitting on the intrusive LIFO free list.
    pub free_list_count: usize,
    /// Number of slots carved from the backing buffer since construction or last [`SizeClassAlloc::reset`].
    pub slab_slots_carved: usize,
    /// Allocations served directly from the L1-hot intrusive LIFO free list.
    pub lifo_reuse_hits: u64,
    /// Total allocations served by this bin.
    pub total_allocs: u64,
    /// Total individual deallocations returned to this bin.
    pub total_frees: u64,
    /// External fragmentation percentage within this size class (always `0`).
    pub fragmentation_pct: u8,
}

/// Aggregate telemetry snapshot across all 9 bins of [`SizeClassAlloc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeClassStats {
    /// Per-bin statistics indexed by `0..SIZE_CLASS_COUNT` (`16 B ..= 4096 B`).
    pub bins: [SizeClassBinStats; SIZE_CLASS_COUNT],
    /// Total capacity of the backing buffer in bytes.
    pub backing_capacity: usize,
    /// Bytes currently carved from the backing buffer into per-bin slabs.
    pub backing_used: usize,
    /// Number of oversized (`> 4 KiB`) allocations delegated to the configured [`OversizePolicy`].
    pub oversize_allocs: u64,
    /// Number of oversized (`> 4 KiB`) allocations refused by the configured [`OversizePolicy`].
    pub oversize_refusals: u64,
    /// Total currently live small allocations across all 9 bins.
    pub total_live_count: usize,
    /// Total LIFO free-list reuse hits across all 9 bins.
    pub total_lifo_reuse_hits: u64,
    /// External fragmentation percentage across the 9 uniform size-class slabs (always `0`).
    pub fragmentation_pct: u8,
}

impl SizeClassStats {
    /// Returns statistics for bin `index` (`0..SIZE_CLASS_COUNT`).
    #[inline]
    #[must_use]
    pub fn bin(&self, index: usize) -> Option<&SizeClassBinStats> {
        self.bins.get(index)
    }

    /// Returns statistics for the bin serving `layout`, or `None` if oversized.
    #[inline]
    #[must_use]
    pub fn for_layout(&self, layout: Layout) -> Option<&SizeClassBinStats> {
        let idx = size_class_index(layout)?;
        self.bins.get(idx)
    }
}

/// Power-of-two multi-stack slab allocator with 9 size-class bins (`16 B ..= 4 KiB`).
///
/// Each bin pairs a contiguous bump slab carved from the backing storage with an intrusive
/// 1-instruction LIFO free-list stack (storing the next-free byte offset inside freed slots).
///
/// - **O(1) alloc:** pops from the bin's L1-hot LIFO free list if non-empty, else bumps the bin's
///   active slab, else carves a fresh aligned contiguous slab from the backing buffer.
/// - **O(1) free:** pushes the freed slot's byte offset directly onto its bin's LIFO head.
/// - **O(1) in-place resize:** `grow` / `shrink` within the same size class returns immediately
///   with zero copies.
/// - **O(1) bulk [`reset`](Self::reset):** rewinds all 9 bins and the backing cursor at once.
/// - **Zero silent heap fallback:** oversized requests (`> 4 KiB`) route strictly through `O: OversizePolicy`
///   (default [`RefuseOversize`]).
#[repr(C)]
pub struct SizeClassAlloc<'buf, O = RefuseOversize> {
    /// First field for [`Headed`]: allows zero-wrapper [`Alloc::of`].
    header: Header,
    backing: Backing<'buf>,
    backing_cursor: Cell<usize>,
    bins: [SizeClassBin; SIZE_CLASS_COUNT],
    oversize: O,
    oversize_allocs: Cell<u64>,
    oversize_refusals: Cell<u64>,
}

impl<'buf> SizeClassAlloc<'buf, RefuseOversize> {
    /// Creates a [`SizeClassAlloc`] backed by caller-provided uninitialized slice `buf` with
    /// [`RefuseOversize`] (clean `AllocError` for `> 4 KiB`).
    #[inline]
    #[must_use]
    pub fn from_slice(buf: &'buf mut [MaybeUninit<u8>]) -> Self {
        Self::from_slice_with_oversize(buf, RefuseOversize)
    }

    /// Creates a [`SizeClassAlloc`] backed by caller-provided byte slice `buf` with
    /// [`RefuseOversize`].
    #[inline]
    #[must_use]
    pub fn from_bytes(buf: &'buf mut [u8]) -> Self {
        Self::from_bytes_with_oversize(buf, RefuseOversize)
    }

    /// Creates a [`SizeClassAlloc`] backed by an owned OS virtual-memory [`Region`] of `bytes`
    /// with [`RefuseOversize`].
    pub fn with_region(bytes: usize, tag: Tag) -> Result<SizeClassAlloc<'static, RefuseOversize>, AllocStackError> {
        SizeClassAlloc::with_region_and_oversize(bytes, tag, RefuseOversize)
    }
}

impl<'buf, O: OversizePolicy> SizeClassAlloc<'buf, O> {
    /// Creates a [`SizeClassAlloc`] backed by `buf` with an explicit [`OversizePolicy`].
    #[inline]
    #[must_use]
    pub fn from_slice_with_oversize(buf: &'buf mut [MaybeUninit<u8>], oversize: O) -> Self {
        Self::from_backing(Backing::from_uninit(buf), oversize)
    }

    /// Creates a [`SizeClassAlloc`] backed by initialized slice `buf` with an explicit
    /// [`OversizePolicy`].
    #[inline]
    #[must_use]
    pub fn from_bytes_with_oversize(buf: &'buf mut [u8], oversize: O) -> Self {
        Self::from_backing(Backing::from_bytes(buf), oversize)
    }

    /// Creates a [`SizeClassAlloc`] backed by an owned OS [`Region`] of `bytes` and an explicit
    /// [`OversizePolicy`].
    pub fn with_region_and_oversize(
        bytes: usize,
        tag: Tag,
        oversize: O,
    ) -> Result<SizeClassAlloc<'static, O>, AllocStackError> {
        let backing = Backing::from_region(bytes, tag)?;
        Ok(SizeClassAlloc::from_backing(backing, oversize))
    }

    fn from_backing(backing: Backing<'buf>, oversize: O) -> Self {
        Self {
            header: Header::of::<Self>(),
            backing,
            backing_cursor: Cell::new(0),
            bins: core::array::from_fn(|_| SizeClassBin::new()),
            oversize,
            oversize_allocs: Cell::new(0),
            oversize_refusals: Cell::new(0),
        }
    }

    /// One-word erased [`Alloc`] handle borrowing `self`.
    #[inline]
    #[must_use]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// Shared reference to the configured [`OversizePolicy`].
    #[inline]
    #[must_use]
    pub fn oversize(&self) -> &O {
        &self.oversize
    }

    /// Rewinds all 9 size-class slab stacks, intrusive LIFO free lists, and the oversize policy
    /// in O(1). `&mut self` proves no live references point into any previously handed-out slot.
    ///
    /// Cumulative lifetime counters (`high_water_count`, `lifo_reuse_hits`, `total_allocs`,
    /// `total_frees`) are preserved across resets while live/slab counters rewind to `0`.
    #[inline]
    pub fn reset(&mut self) {
        self.backing_cursor.set(0);
        for bin in &self.bins {
            bin.reset_slab();
        }
        self.oversize.reset_oversize();
    }

    /// Returns a snapshot of per-bin and aggregate allocation statistics.
    #[must_use]
    pub fn stats(&self) -> SizeClassStats {
        let mut total_live_count = 0usize;
        let mut total_lifo_reuse_hits = 0u64;
        let bins = core::array::from_fn(|idx| {
            let bin = &self.bins[idx];
            let live_count = bin.live_count.get();
            let lifo_reuse_hits = bin.lifo_reuse_hits.get();
            total_live_count += live_count;
            total_lifo_reuse_hits += lifo_reuse_hits;
            SizeClassBinStats {
                class_bytes: SIZE_CLASS_BYTES[idx],
                live_count,
                high_water_count: bin.high_water_count.get(),
                free_list_count: bin.free_list_count.get(),
                slab_slots_carved: bin.slab_slots_carved.get(),
                lifo_reuse_hits,
                total_allocs: bin.total_allocs.get(),
                total_frees: bin.total_frees.get(),
                fragmentation_pct: 0,
            }
        });
        SizeClassStats {
            bins,
            backing_capacity: self.backing.len(),
            backing_used: self.backing_cursor.get(),
            oversize_allocs: self.oversize_allocs.get(),
            oversize_refusals: self.oversize_refusals.get(),
            total_live_count,
            total_lifo_reuse_hits,
            fragmentation_pct: 0,
        }
    }

    /// Allocates and initializes a single `Copy` value in its matching size class.
    #[inline]
    pub fn alloc_copy<T: Copy>(&self, value: T) -> Result<&mut T, AllocError> {
        let block = self.allocate(Layout::new::<T>())?;
        #[expect(unsafe_code, reason = "initializing freshly allocated `T` slot inside `SizeClassAlloc`")]
        // SAFETY: `block` is a fresh exclusive allocation aligned and sized for `T` borrowing `self`.
        let placed = unsafe { init_copy_in(block, value) };
        Ok(placed)
    }

    /// Allocates and copies `values` into a single size-class (or oversize) block.
    #[inline]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> Result<&mut [T], AllocError> {
        let layout = Layout::array::<T>(values.len()).map_err(|_| AllocError)?;
        let block = self.allocate(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated slice inside `SizeClassAlloc`")]
        // SAFETY: `block` is a fresh exclusive allocation aligned and sized for `values` borrowing `self`.
        let placed = unsafe { init_slice_copy_in(block, values) };
        Ok(placed)
    }

    /// Allocates and copies UTF-8 `text` into a single size-class (or oversize) block.
    #[inline]
    pub fn alloc_str(&self, text: &str) -> Result<&mut str, AllocError> {
        let layout = Layout::array::<u8>(text.len()).map_err(|_| AllocError)?;
        let block = self.allocate(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated UTF-8 string inside `SizeClassAlloc`")]
        // SAFETY: `block` is a fresh exclusive allocation sized for `text` borrowing `self`.
        let placed = unsafe { init_str_in(block, text) };
        Ok(placed)
    }

    /// Allocates from bin `bin_idx` (`0..SIZE_CLASS_COUNT`), trying LIFO free list -> active slab
    /// bump -> carving a new aligned contiguous slab from `self.backing`.
    fn alloc_from_bin(&self, bin_idx: usize, requested_size: usize) -> Result<NonNull<[u8]>, AllocError> {
        let bin = &self.bins[bin_idx];
        let slot_size = SIZE_CLASS_BYTES[bin_idx];

        // 1. Hot path: O(1) L1-cache-hot intrusive LIFO pop.
        let head = bin.free_head.get();
        if head != FREE_NONE {
            #[expect(unsafe_code, reason = "deriving slot pointer from validated intrusive LIFO head offset")]
            // SAFETY: `head` was validated to satisfy `head + slot_size <= backing.len()` and
            // alignment to `slot_size >= align_of::<usize>()` when pushed onto `free_head`.
            let slot_ptr = unsafe { self.backing.base().add(head) };
            #[expect(unsafe_code, reason = "reading intrusive LIFO next offset from freed slot")]
            // SAFETY: free slots store the next offset `usize` at offset 0 while on the free list.
            let next = unsafe { slot_ptr.cast::<usize>().read() };
            bin.free_head.set(next);
            bin.free_list_count.set(bin.free_list_count.get().saturating_sub(1));
            bin.lifo_reuse_hits.set(bin.lifo_reuse_hits.get() + 1);
            bin.record_alloc();
            return Ok(NonNull::slice_from_raw_parts(slot_ptr, requested_size));
        }

        // 2. Medium path: O(1) bump inside the bin's current contiguous slab.
        let slab_cur = bin.slab_cursor.get();
        let slab_end = bin.slab_end.get();
        if slab_cur < slab_end {
            bin.slab_cursor.set(slab_cur + slot_size);
            bin.record_alloc();
            #[expect(unsafe_code, reason = "deriving slot pointer inside active size-class slab")]
            // SAFETY: `slab_cur + slot_size <= slab_end <= backing.len()`, aligned to `slot_size`.
            let slot_ptr = unsafe { self.backing.base().add(slab_cur) };
            return Ok(NonNull::slice_from_raw_parts(slot_ptr, requested_size));
        }

        // 3. Slow path: carve a fresh aligned contiguous slab from the backing buffer.
        let cur = self.backing_cursor.get();
        let base_addr = self.backing.base().addr().get();
        let cur_addr = base_addr.checked_add(cur).ok_or(AllocError)?;
        let aligned_addr = cur_addr.checked_next_multiple_of(slot_size).ok_or(AllocError)?;
        let aligned_off = cur.checked_add(aligned_addr - cur_addr).ok_or(AllocError)?;
        let avail = self.backing.len().checked_sub(aligned_off).ok_or(AllocError)?;
        if avail < slot_size {
            return Err(AllocError);
        }
        let target_bytes = avail.min(DEFAULT_SLAB_BYTES);
        let slots = target_bytes / slot_size;
        let slab_bytes = slots * slot_size;
        let new_backing_end = aligned_off.checked_add(slab_bytes).ok_or(AllocError)?;

        self.backing_cursor.set(new_backing_end);
        bin.slab_cursor.set(aligned_off + slot_size);
        bin.slab_end.set(new_backing_end);
        bin.slab_slots_carved.set(bin.slab_slots_carved.get() + slots);
        bin.record_alloc();

        #[expect(unsafe_code, reason = "deriving first slot pointer from newly carved size-class slab")]
        // SAFETY: `aligned_off + slot_size <= new_backing_end <= backing.len()`, aligned to `slot_size`.
        let slot_ptr = unsafe { self.backing.base().add(aligned_off) };
        Ok(NonNull::slice_from_raw_parts(slot_ptr, requested_size))
    }

    /// Pushes `ptr` back onto bin `bin_idx`'s intrusive LIFO free list in O(1).
    ///
    /// # Safety
    ///
    /// `ptr` must be a live block previously allocated from bin `bin_idx` of `self` and not yet freed.
    #[expect(unsafe_code, reason = "writing intrusive LIFO link into freshly freed size-class slot")]
    unsafe fn free_to_bin(&self, bin_idx: usize, ptr: NonNull<u8>) {
        let bin = &self.bins[bin_idx];
        let slot_size = SIZE_CLASS_BYTES[bin_idx];
        let base_addr = self.backing.base().addr().get();
        let Some(offset) = ptr.addr().get().checked_sub(base_addr) else {
            return;
        };
        if !ptr.addr().get().is_multiple_of(slot_size) {
            return;
        }
        if offset.checked_add(slot_size).is_none_or(|end| end > self.backing.len()) {
            return;
        }
        // Re-derive pointer from `self.backing.base()` to preserve full mutable buffer provenance.
        // SAFETY: `offset + slot_size <= self.backing.len()` verified above.
        let slot_ptr = unsafe { self.backing.base().add(offset) };
        let prev_head = bin.free_head.get();
        // SAFETY: slot is now exclusively owned by the allocator, `slot_size >= size_of::<usize>()`,
        // and `base_addr + offset` is a multiple of `slot_size >= align_of::<usize>()`.
        unsafe { slot_ptr.cast::<usize>().write(prev_head) };
        bin.free_head.set(offset);
        bin.live_count.set(bin.live_count.get().saturating_sub(1));
        bin.free_list_count.set(bin.free_list_count.get() + 1);
        bin.total_frees.set(bin.total_frees.get() + 1);
    }
}

impl<O: OversizePolicy> fmt::Debug for SizeClassAlloc<'_, O> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let st = self.stats();
        f.debug_struct("SizeClassAlloc")
            .field("backing_capacity", &st.backing_capacity)
            .field("backing_used", &st.backing_used)
            .field("total_live_count", &st.total_live_count)
            .field("total_lifo_reuse_hits", &st.total_lifo_reuse_hits)
            .finish()
    }
}

// SAFETY: `SizeClassAlloc` is `#[repr(C)]` with `header: Header::of::<Self>()` as its first field,
// initialized in `from_backing` (the sole constructor) and never mutated afterward.
#[expect(unsafe_code, reason = "`SizeClassAlloc` carries its `Headed` vtable header as field 0")]
unsafe impl<O: OversizePolicy> Headed for SizeClassAlloc<'_, O> {}

impl<'a, O: OversizePolicy> Provide<'a, Alloc<'a>> for SizeClassAlloc<'_, O> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'a> {
        Alloc::of(self)
    }
}

// SAFETY: every returned block is disjoint from all other live blocks, aligned to at least
// `layout.align()`, and backed by live memory for the duration of `&self` (until deallocated or
// `reset(&mut self)`). Same-bin `grow`/`shrink` preserves contents in place; cross-bin `grow`/
// `shrink` copies the valid prefix and returns the old slot to its bin's LIFO free list.
#[expect(
    unsafe_code,
    reason = "implementing `core::alloc::Allocator` for `SizeClassAlloc` over its 9 slab stacks"
)]
unsafe impl<O: OversizePolicy> Allocator for SizeClassAlloc<'_, O> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        match size_class_index(layout) {
            Some(bin_idx) => self.alloc_from_bin(bin_idx, layout.size()),
            None => match self.oversize.allocate_oversize(layout) {
                Ok(block) => {
                    self.oversize_allocs.set(self.oversize_allocs.get() + 1);
                    Ok(block)
                }
                Err(err) => {
                    self.oversize_refusals.set(self.oversize_refusals.get() + 1);
                    Err(err)
                }
            },
        }
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let block = self.allocate(layout)?;
        if layout.size() > 0 {
            // SAFETY: `block` was just allocated for `layout.size()` bytes; reused LIFO slots
            // may contain previous link/user bytes so zeroing is required.
            unsafe { block.cast::<u8>().write_bytes(0, layout.size()) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        match size_class_index(layout) {
            Some(bin_idx) => {
                // SAFETY: caller guarantees `ptr` was allocated from `self` with `layout`.
                unsafe { self.free_to_bin(bin_idx, ptr) };
            }
            None => {
                // SAFETY: caller guarantees `ptr` was allocated from `self` with `layout`, which
                // routed to `self.oversize`.
                unsafe { self.oversize.deallocate_oversize(ptr, layout) };
            }
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.allocate(new_layout);
        }
        let old_bin = size_class_index(old_layout);
        let new_bin = size_class_index(new_layout);
        if let (Some(ob), Some(nb)) = (old_bin, new_bin)
            && ob == nb
        {
            // Zero-copy in-place resize: every slot in bin `ob` already holds
            // `SIZE_CLASS_BYTES[ob] >= new_layout.size()` bytes aligned to `>= new_layout.align()`.
            // Re-derive from `self.backing.base()` so provenance spans all `new_layout.size()` bytes.
            let base_addr = self.backing.base().addr().get();
            if let Some(offset) = ptr.addr().get().checked_sub(base_addr)
                && offset
                    .checked_add(SIZE_CLASS_BYTES[ob])
                    .is_some_and(|end| end <= self.backing.len())
            {
                // SAFETY: `offset + new_layout.size() <= offset + SIZE_CLASS_BYTES[ob] <= backing.len()`.
                let grown = unsafe { self.backing.base().add(offset) };
                return Ok(NonNull::slice_from_raw_parts(grown, new_layout.size()));
            }
            return Ok(NonNull::slice_from_raw_parts(ptr, new_layout.size()));
        }
        let fresh = self.allocate(new_layout)?;
        let copy_len = old_layout.size().min(new_layout.size());
        // SAFETY: `ptr` holds `old_layout.size()` live bytes and `fresh` is a disjoint allocation
        // of `new_layout.size() >= copy_len` bytes.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
        // SAFETY: `ptr` was live with `old_layout` and its bytes were copied to `fresh`.
        unsafe { self.deallocate(ptr, old_layout) };
        Ok(fresh)
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.allocate_zeroed(new_layout);
        }
        // SAFETY: caller's contract for `grow_zeroed` matches `grow`.
        let block = unsafe { self.grow(ptr, old_layout, new_layout) }?;
        let extra = new_layout.size().saturating_sub(old_layout.size());
        if extra > 0 {
            // SAFETY: `old_layout.size() <= new_layout.size() == block.len()`, inside the block.
            let tail = unsafe { block.cast::<u8>().add(old_layout.size()) };
            // SAFETY: `[old_layout.size(), new_layout.size())` is exclusively owned inside `block`.
            unsafe { tail.write_bytes(0, extra) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if new_layout.size() == 0 {
            // SAFETY: caller guarantees `ptr` is live with `old_layout`.
            unsafe { self.deallocate(ptr, old_layout) };
            return Ok(dangling_for(new_layout));
        }
        let old_bin = size_class_index(old_layout);
        let new_bin = size_class_index(new_layout);
        if let (Some(ob), Some(nb)) = (old_bin, new_bin)
            && ob == nb
        {
            return Ok(NonNull::slice_from_raw_parts(ptr, new_layout.size()));
        }
        let fresh = self.allocate(new_layout)?;
        let copy_len = new_layout.size().min(old_layout.size());
        // SAFETY: `ptr` holds at least `copy_len` live bytes and `fresh` is a disjoint block of
        // `new_layout.size() >= copy_len` bytes.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
        // SAFETY: `ptr` was live with `old_layout` and its prefix was copied to `fresh`.
        unsafe { self.deallocate(ptr, old_layout) };
        Ok(fresh)
    }
}

// ---------------------------------------------------------------------------
// 2. DualStackAlloc: Split Output-vs-Scratch Double-Ended Arena
// ---------------------------------------------------------------------------

/// Double-ended arena splitting one contiguous buffer into two opposing bump stacks:
///
/// - **Bottom (`output` stack):** bumps upward from offset `0` toward `scratch_cursor` for
///   long-lived surviving values ([`DualStackAlloc::output`] or `&DualStackAlloc` directly).
/// - **Top (`scratch` stack):** bumps downward from `capacity` toward `out_cursor` for ephemeral
///   intermediates ([`DualStackAlloc::with_scratch`], [`DualStackAlloc::scratch_mark`], or
///   [`DualStackAlloc::scratch`]).
///
/// Every allocation enforces `out_cursor <= scratch_cursor` before advancing either cursor,
/// refusing collisions with `Err(AllocError)` without overlapping or corrupting either side.
///
/// Rewinding a scratch scope ([`with_scratch`](Self::with_scratch) or [`ScratchMark`]) restores
/// `scratch_cursor` in 1 store while leaving every output allocation 100% intact with zero copies.
#[repr(C)]
#[blaze::bump_alloc]
pub struct DualStackAlloc<'buf> {
    /// First field for [`Headed`]: `Alloc::of(self)` / `Bump::of(self)` allocates on the output stack.
    header: Header,
    backing: Backing<'buf>,
    /// Next free byte offset for the bottom output stack (`0 <= out_cursor <= scratch_cursor`).
    out_cursor: Cell<usize>,
    /// Lowest allocated byte offset of the top scratch stack (`out_cursor <= scratch_cursor <= len`).
    scratch_cursor: Cell<usize>,
    /// Peak bytes ever occupied simultaneously on the bottom output stack.
    output_peak: Cell<usize>,
    /// Peak bytes ever occupied simultaneously on the top scratch stack.
    scratch_peak: Cell<usize>,
    /// Active nesting depth of scratch scopes (prevents an outer `DualScratch` handle from
    /// allocating underneath an active inner `with_scratch` scope).
    scratch_depth: Cell<u32>,
}

impl<'buf> DualStackAlloc<'buf> {
    /// Creates a [`DualStackAlloc`] over caller-provided uninitialized slice `buf`.
    #[inline]
    #[must_use]
    pub fn from_slice(buf: &'buf mut [MaybeUninit<u8>]) -> Self {
        Self::from_backing(Backing::from_uninit(buf))
    }

    /// Creates a [`DualStackAlloc`] over caller-provided byte slice `buf`.
    #[inline]
    #[must_use]
    pub fn from_bytes(buf: &'buf mut [u8]) -> Self {
        Self::from_backing(Backing::from_bytes(buf))
    }

    /// Creates a [`DualStackAlloc`] over an owned OS virtual-memory [`Region`] of `bytes`.
    pub fn with_region(bytes: usize, tag: Tag) -> Result<DualStackAlloc<'static>, AllocStackError> {
        let backing = Backing::from_region(bytes, tag)?;
        Ok(DualStackAlloc::from_backing(backing))
    }

    fn from_backing(backing: Backing<'buf>) -> Self {
        let len = backing.len();
        Self {
            header: Header::of::<Self>(),
            backing,
            out_cursor: Cell::new(0),
            scratch_cursor: Cell::new(len),
            output_peak: Cell::new(0),
            scratch_peak: Cell::new(0),
            scratch_depth: Cell::new(0),
        }
    }

    /// Total byte capacity of the shared buffer.
    #[inline]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.backing.len()
    }

    /// Bytes currently used on the bottom output stack.
    #[inline]
    #[must_use]
    pub fn output_used(&self) -> usize {
        self.out_cursor.get()
    }

    /// Peak bytes ever used on the bottom output stack.
    #[inline]
    #[must_use]
    pub fn output_peak(&self) -> usize {
        self.output_peak.get()
    }

    /// Bytes currently used on the top scratch stack.
    #[inline]
    #[must_use]
    pub fn scratch_used(&self) -> usize {
        self.backing.len() - self.scratch_cursor.get()
    }

    /// Peak bytes ever used simultaneously on the top scratch stack.
    #[inline]
    #[must_use]
    pub fn scratch_peak(&self) -> usize {
        self.scratch_peak.get()
    }

    /// Free gap in bytes remaining between the output and scratch cursors.
    #[inline]
    #[must_use]
    pub fn remaining(&self) -> usize {
        self.scratch_cursor.get() - self.out_cursor.get()
    }

    /// Returns a `Copy` handle for the bottom **output** stack (bumps upward from base).
    #[inline]
    #[must_use]
    pub fn output(&self) -> DualOutput<'_, 'buf> {
        DualOutput { alloc: self }
    }

    /// Returns a handle for the top **scratch** stack (bumps downward from top) at the current
    /// scratch scope depth. Prefer [`with_scratch`](Self::with_scratch) or
    /// [`scratch_mark`](Self::scratch_mark) for automatic scoped 1-instruction rewind.
    #[inline]
    #[must_use]
    pub fn scratch(&self) -> DualScratch<'_, 'buf> {
        DualScratch::new(self, self.scratch_depth.get(), self.backing.len())
    }

    /// One-word erased [`Alloc`] handle for the bottom output stack.
    #[inline]
    #[must_use]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// One-word [`Bump`] handle for the bottom output stack.
    #[inline]
    #[must_use]
    pub fn bump(&self) -> Bump<'_> {
        Bump::of(self)
    }

    /// Branded [`FrameArena`] handle for the bottom output stack (`FrameVec`, `FrameString`, ...).
    #[inline]
    #[must_use]
    pub fn arena(&self) -> FrameArena<'_> {
        FrameArena::of_frame(self)
    }

    /// Runs `f` with a scoped [`DualScratch`] handle borrowing the top downward stack and rewinds
    /// the scratch cursor back to its entry position in 1 store upon exit (normal return or unwind).
    ///
    /// Because this takes `&self`, references and handles allocated on [`output`](Self::output)
    /// remain live and 100% intact across any number of sequential or nested `with_scratch` calls.
    /// Higher-ranked lifetime `'s` statically prevents any reference allocated from `scratch` from
    /// escaping the closure, and scope-depth tracking prevents an outer `DualScratch` handle from
    /// allocating below an active inner scope.
    #[inline]
    pub fn with_scratch<R>(&self, f: impl for<'s> FnOnce(&'s DualScratch<'s, 'buf>) -> R) -> R {
        let saved_top = self.scratch_cursor.get();
        let saved_depth = self.scratch_depth.get();
        let next_depth = saved_depth.saturating_add(1);
        self.scratch_depth.set(next_depth);

        struct ScratchDropGuard<'g, 'b> {
            alloc: &'g DualStackAlloc<'b>,
            saved_top: usize,
            saved_depth: u32,
        }

        impl Drop for ScratchDropGuard<'_, '_> {
            #[inline]
            fn drop(&mut self) {
                self.alloc.scratch_cursor.set(self.saved_top);
                self.alloc.scratch_depth.set(self.saved_depth);
            }
        }

        let _guard = ScratchDropGuard { alloc: self, saved_top, saved_depth };
        let scratch = DualScratch::new(self, next_depth, saved_top);
        f(&scratch)
    }

    /// Creates an RAII [`ScratchMark`] guard that rewinds the top scratch stack in 1 store on
    /// drop while keeping all bottom output allocations intact.
    ///
    /// Taking `&mut self` guarantees strict LIFO drop ordering at compile time (nested marks are
    /// opened via [`ScratchMark::nested_mark`]).
    #[inline]
    #[must_use]
    pub fn scratch_mark(&mut self) -> ScratchMark<'_, 'buf> {
        let saved_top = self.scratch_cursor.get();
        let saved_depth = self.scratch_depth.get();
        let next_depth = saved_depth.saturating_add(1);
        self.scratch_depth.set(next_depth);
        ScratchMark { alloc: self, saved_top, saved_depth }
    }

    /// Rewinds ONLY the top scratch stack back to empty while keeping all bottom output data live.
    #[inline]
    pub fn reset_scratch(&mut self) {
        self.scratch_cursor.set(self.backing.len());
        self.scratch_depth.set(0);
    }

    /// Rewinds both the bottom output stack and the top scratch stack to empty in O(1).
    #[inline]
    pub fn reset(&mut self) {
        self.out_cursor.set(0);
        self.scratch_cursor.set(self.backing.len());
        self.scratch_depth.set(0);
    }

    /// Allocates upward on the bottom output stack with strict collision checking.
    fn alloc_output_raw(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        let out = self.out_cursor.get();
        let base_addr = self.backing.base().addr().get();
        let cur_addr = base_addr.checked_add(out).ok_or(AllocError)?;
        let aligned_addr = cur_addr.checked_next_multiple_of(layout.align()).ok_or(AllocError)?;
        let start = out.checked_add(aligned_addr - cur_addr).ok_or(AllocError)?;
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        if end > self.scratch_cursor.get() {
            return Err(AllocError);
        }
        self.out_cursor.set(end);
        if end > self.output_peak.get() {
            self.output_peak.set(end);
        }
        #[expect(unsafe_code, reason = "deriving aligned output-stack block pointer within live buffer")]
        // SAFETY: `start <= end <= self.scratch_cursor <= self.backing.len()`, inside the live
        // backing buffer and disjoint from all existing output and scratch blocks.
        let ptr = unsafe { self.backing.base().add(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    /// Allocates downward on the top scratch stack with strict collision and scope-depth checking.
    fn alloc_scratch_raw(
        &self,
        scope_depth: u32,
        layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if scope_depth == SCRATCH_DEPTH_OVERFLOW || scope_depth != self.scratch_depth.get() {
            return Err(AllocError);
        }
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        let top = self.scratch_cursor.get();
        let base_addr = self.backing.base().addr().get();
        let top_addr = base_addr.checked_add(top).ok_or(AllocError)?;
        let raw_addr = top_addr.checked_sub(layout.size()).ok_or(AllocError)?;
        let align_mask = layout.align() - 1;
        let aligned_addr = raw_addr & !align_mask;
        let start = aligned_addr.checked_sub(base_addr).ok_or(AllocError)?;
        if start < self.out_cursor.get() {
            return Err(AllocError);
        }
        self.scratch_cursor.set(start);
        let used = self.backing.len() - start;
        if used > self.scratch_peak.get() {
            self.scratch_peak.set(used);
        }
        #[expect(unsafe_code, reason = "deriving aligned scratch-stack block pointer within live buffer")]
        // SAFETY: `out_cursor <= start` and `start + layout.size() <= top <= backing.len()`,
        // aligned to `layout.align()` and disjoint from all existing output and scratch blocks.
        let ptr = unsafe { self.backing.base().add(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    #[inline]
    fn checked_output_offset(&self, ptr: NonNull<u8>) -> Option<usize> {
        let off = ptr.addr().get().checked_sub(self.backing.base().addr().get())?;
        if off <= self.out_cursor.get() { Some(off) } else { None }
    }

    #[inline]
    fn checked_scratch_offset(&self, ptr: NonNull<u8>) -> Option<usize> {
        let off = ptr.addr().get().checked_sub(self.backing.base().addr().get())?;
        if off >= self.scratch_cursor.get() && off <= self.backing.len() {
            Some(off)
        } else {
            None
        }
    }
}

impl fmt::Debug for DualStackAlloc<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DualStackAlloc")
            .field("capacity", &self.capacity())
            .field("output_used", &self.output_used())
            .field("scratch_used", &self.scratch_used())
            .field("remaining", &self.remaining())
            .finish()
    }
}

// SAFETY: `DualStackAlloc` is `#[repr(C)]` with `header: Header::of::<Self>()` as field 0,
// initialized once in `from_backing` and never mutated afterward.
#[expect(unsafe_code, reason = "`DualStackAlloc` carries its `Headed` vtable header as field 0")]
unsafe impl Headed for DualStackAlloc<'_> {}

// SAFETY: allocations through `&DualStackAlloc` bump strictly on the bottom output stack, which
// never rewinds or reuses handed-out blocks until `&mut self` (`reset`) or drop.
#[expect(unsafe_code, reason = "`DualStackAlloc`'s output stack satisfies `BumpAlloc` bulk-reclaim contract")]
unsafe impl BumpAlloc for DualStackAlloc<'_> {}

impl<'a> Provide<'a, Alloc<'a>> for DualStackAlloc<'_> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'a> {
        Alloc::of(self)
    }
}

impl<'a> Provide<'a, Bump<'a>> for DualStackAlloc<'_> {
    #[inline(always)]
    fn provide(&'a self) -> Bump<'a> {
        Bump::of(self)
    }
}

impl<'a> Provide<'a, FrameArena<'a>> for DualStackAlloc<'_> {
    #[inline(always)]
    fn provide(&'a self) -> FrameArena<'a> {
        FrameArena::of_frame(self)
    }
}

// SAFETY: allocates disjoint aligned blocks on the bottom upward output stack guarded against
// collision with `scratch_cursor`. `deallocate`/`grow`/`shrink` operate in place only on the
// newest output block and never touch scratch memory.
#[expect(
    unsafe_code,
    reason = "implementing `core::alloc::Allocator` for `DualStackAlloc`'s bottom output stack"
)]
unsafe impl Allocator for DualStackAlloc<'_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.alloc_output_raw(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let block = self.alloc_output_raw(layout)?;
        if layout.size() > 0 {
            // SAFETY: `block` was just allocated for `layout.size()` exclusive bytes.
            unsafe { block.cast::<u8>().write_bytes(0, layout.size()) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        if let Some(start) = self.checked_output_offset(ptr)
            && start.checked_add(layout.size()) == Some(self.out_cursor.get())
        {
            self.out_cursor.set(start);
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.alloc_output_raw(new_layout);
        }
        if let Some(start) = self.checked_output_offset(ptr)
            && start.checked_add(old_layout.size()) == Some(self.out_cursor.get())
            && ptr.addr().get().is_multiple_of(new_layout.align())
        {
            let end = start.checked_add(new_layout.size()).ok_or(AllocError)?;
            if end > self.scratch_cursor.get() {
                return Err(AllocError);
            }
            self.out_cursor.set(end);
            if end > self.output_peak.get() {
                self.output_peak.set(end);
            }
            // SAFETY: `start <= end <= scratch_cursor <= backing.len()`, preserving full
            // backing provenance over the extended block.
            let grown = unsafe { self.backing.base().add(start) };
            return Ok(NonNull::slice_from_raw_parts(grown, new_layout.size()));
        }
        let fresh = self.alloc_output_raw(new_layout)?;
        let copy_len = old_layout.size().min(new_layout.size());
        // SAFETY: `ptr` holds `old_layout.size()` live bytes and `fresh` is a disjoint fresh block.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
        Ok(fresh)
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.allocate_zeroed(new_layout);
        }
        // SAFETY: caller's contract for `grow_zeroed` matches `grow`.
        let block = unsafe { self.grow(ptr, old_layout, new_layout) }?;
        let extra = new_layout.size().saturating_sub(old_layout.size());
        if extra > 0 {
            // SAFETY: `old_layout.size() <= new_layout.size() == block.len()`.
            let tail = unsafe { block.cast::<u8>().add(old_layout.size()) };
            // SAFETY: `[old_layout.size(), new_layout.size())` is exclusively owned inside `block`.
            unsafe { tail.write_bytes(0, extra) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if new_layout.size() == 0 {
            // SAFETY: caller guarantees `ptr` is live with `old_layout`.
            unsafe { self.deallocate(ptr, old_layout) };
            return Ok(dangling_for(new_layout));
        }
        if !ptr.addr().get().is_multiple_of(new_layout.align()) {
            let fresh = self.alloc_output_raw(new_layout)?;
            let copy_len = new_layout.size().min(old_layout.size());
            // SAFETY: `ptr` holds at least `copy_len` bytes and `fresh` is a disjoint block.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
            return Ok(fresh);
        }
        if let Some(start) = self.checked_output_offset(ptr)
            && start.checked_add(old_layout.size()) == Some(self.out_cursor.get())
        {
            self.out_cursor.set(start + new_layout.size());
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new_layout.size()))
    }
}

/// `Copy` handle to the bottom **output** stack of a [`DualStackAlloc`] (grows upward from base).
///
/// Survives across [`DualStackAlloc::with_scratch`] scopes with zero copying.
#[blaze::bump_alloc]
#[derive(Clone, Copy)]
pub struct DualOutput<'a, 'buf> {
    alloc: &'a DualStackAlloc<'buf>,
}

impl<'a, 'buf> DualOutput<'a, 'buf> {
    /// One-word erased [`Alloc`] handle borrowing the underlying [`DualStackAlloc`] for `'a`.
    #[inline]
    #[must_use]
    pub fn alloc(self) -> Alloc<'a> {
        Alloc::of(self.alloc)
    }

    /// One-word [`Bump`] handle borrowing the underlying [`DualStackAlloc`] for `'a`.
    #[inline]
    #[must_use]
    pub fn bump(self) -> Bump<'a> {
        Bump::of(self.alloc)
    }

    /// Branded [`FrameArena`] handle borrowing the underlying [`DualStackAlloc`] for `'a`.
    #[inline]
    #[must_use]
    pub fn arena(self) -> FrameArena<'a> {
        FrameArena::of_frame(self.alloc)
    }

    /// Bytes currently allocated on the output stack.
    #[inline]
    #[must_use]
    pub fn used(self) -> usize {
        self.alloc.output_used()
    }

    /// Places `value` on the bottom output stack, returning a `&'a mut T` that survives scratch rewinds.
    #[inline]
    pub fn alloc_copy<T: Copy>(self, value: T) -> Result<&'a mut T, AllocError> {
        let block = self.alloc.alloc_output_raw(Layout::new::<T>())?;
        #[expect(unsafe_code, reason = "initializing freshly allocated `T` on the output stack")]
        // SAFETY: `block` lives in `self.alloc`'s output stack for the entire `'a` borrow.
        let placed = unsafe { init_copy_in(block, value) };
        Ok(placed)
    }

    /// Copies `values` onto the bottom output stack, returning a `&'a mut [T]` that survives scratch rewinds.
    #[inline]
    pub fn alloc_slice_copy<T: Copy>(self, values: &[T]) -> Result<&'a mut [T], AllocError> {
        let layout = Layout::array::<T>(values.len()).map_err(|_| AllocError)?;
        let block = self.alloc.alloc_output_raw(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated slice on the output stack")]
        // SAFETY: `block` lives in `self.alloc`'s output stack for the entire `'a` borrow.
        let placed = unsafe { init_slice_copy_in(block, values) };
        Ok(placed)
    }

    /// Copies `text` onto the bottom output stack, returning a `&'a mut str` that survives scratch rewinds.
    #[inline]
    pub fn alloc_str(self, text: &str) -> Result<&'a mut str, AllocError> {
        let layout = Layout::array::<u8>(text.len()).map_err(|_| AllocError)?;
        let block = self.alloc.alloc_output_raw(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated UTF-8 string on the output stack")]
        // SAFETY: `block` lives in `self.alloc`'s output stack for the entire `'a` borrow.
        let placed = unsafe { init_str_in(block, text) };
        Ok(placed)
    }
}

impl fmt::Debug for DualOutput<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DualOutput")
            .field("used", &self.alloc.output_used())
            .field("remaining", &self.alloc.remaining())
            .finish()
    }
}

impl<'p, 'a, 'buf> Provide<'p, Alloc<'a>> for DualOutput<'a, 'buf> {
    #[inline(always)]
    fn provide(&'p self) -> Alloc<'a> {
        Alloc::of(self.alloc)
    }
}

impl<'p, 'a, 'buf> Provide<'p, Bump<'a>> for DualOutput<'a, 'buf> {
    #[inline(always)]
    fn provide(&'p self) -> Bump<'a> {
        Bump::of(self.alloc)
    }
}

impl<'p, 'a, 'buf> Provide<'p, FrameArena<'a>> for DualOutput<'a, 'buf> {
    #[inline(always)]
    fn provide(&'p self) -> FrameArena<'a> {
        FrameArena::of_frame(self.alloc)
    }
}

// SAFETY: forwards directly to `self.alloc`'s bottom output stack, preserving all `Allocator` invariants.
#[expect(unsafe_code, reason = "forwarding `core::alloc::Allocator` to `DualStackAlloc`'s output stack")]
unsafe impl Allocator for DualOutput<'_, '_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.alloc.allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.alloc.allocate_zeroed(layout)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: caller's contract forwarded to the same `DualStackAlloc` output stack.
        unsafe { self.alloc.deallocate(ptr, layout) };
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract forwarded to the same `DualStackAlloc` output stack.
        unsafe { self.alloc.grow(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract forwarded to the same `DualStackAlloc` output stack.
        unsafe { self.alloc.grow_zeroed(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract forwarded to the same `DualStackAlloc` output stack.
        unsafe { self.alloc.shrink(ptr, old_layout, new_layout) }
    }
}

// SAFETY: all copies of `DualOutput` refer to the exact same `DualStackAlloc` output stack.
#[expect(unsafe_code, reason = "all `DualOutput` copies share one `DualStackAlloc` output stack")]
unsafe impl AllocatorClone for DualOutput<'_, '_> {}

// SAFETY: output stack allocations stay live for `'a` until `&mut DualStackAlloc` reset or drop.
#[expect(unsafe_code, reason = "`DualOutput` delegates to `DualStackAlloc`'s bulk-reclaimed output stack")]
unsafe impl BumpAlloc for DualOutput<'_, '_> {}

/// Handle to the top **scratch** stack of a [`DualStackAlloc`] (grows downward from top).
///
/// Scoped inside [`DualStackAlloc::with_scratch`] or [`ScratchMark`]: every byte allocated through
/// it is reclaimed in 1 store when the enclosing scope exits.
#[repr(C)]
#[blaze::bump_alloc]
pub struct DualScratch<'s, 'buf> {
    /// First field for [`Headed`]: allows zero-wrapper [`Alloc::of`] / [`Bump::of`].
    header: Header,
    alloc: &'s DualStackAlloc<'buf>,
    scope_depth: u32,
    scope_ceiling: usize,
}

impl<'s, 'buf> DualScratch<'s, 'buf> {
    #[inline]
    fn new(alloc: &'s DualStackAlloc<'buf>, scope_depth: u32, scope_ceiling: usize) -> Self {
        Self { header: Header::of::<Self>(), alloc, scope_depth, scope_ceiling }
    }

    /// One-word erased [`Alloc`] handle borrowing this scratch scope.
    #[inline]
    #[must_use]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// One-word [`Bump`] handle borrowing this scratch scope.
    #[inline]
    #[must_use]
    pub fn bump(&self) -> Bump<'_> {
        Bump::of(self)
    }

    /// Branded [`FrameArena`] handle borrowing this scratch scope (`FrameVec`, `FrameString`, ...).
    #[inline]
    #[must_use]
    pub fn arena(&self) -> FrameArena<'_> {
        FrameArena::of_frame(self)
    }

    /// Bytes currently used on the top scratch stack.
    #[inline]
    #[must_use]
    pub fn used(&self) -> usize {
        self.alloc.scratch_used()
    }

    /// Free gap remaining between the output and scratch cursors.
    #[inline]
    #[must_use]
    pub fn remaining(&self) -> usize {
        self.alloc.remaining()
    }

    /// Places `value` on the top downward scratch stack.
    #[inline]
    pub fn alloc_copy<T: Copy>(&self, value: T) -> Result<&'s mut T, AllocError> {
        let block = self.alloc.alloc_scratch_raw(self.scope_depth, Layout::new::<T>())?;
        #[expect(unsafe_code, reason = "initializing freshly allocated `T` on the scratch stack")]
        // SAFETY: `block` lives on the scratch stack for the entire `'s` scope lifetime.
        let placed = unsafe { init_copy_in(block, value) };
        Ok(placed)
    }

    /// Copies `values` onto the top downward scratch stack.
    #[inline]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> Result<&'s mut [T], AllocError> {
        let layout = Layout::array::<T>(values.len()).map_err(|_| AllocError)?;
        let block = self.alloc.alloc_scratch_raw(self.scope_depth, layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated slice on the scratch stack")]
        // SAFETY: `block` lives on the scratch stack for the entire `'s` scope lifetime.
        let placed = unsafe { init_slice_copy_in(block, values) };
        Ok(placed)
    }

    /// Copies `text` onto the top downward scratch stack.
    #[inline]
    pub fn alloc_str(&self, text: &str) -> Result<&'s mut str, AllocError> {
        let layout = Layout::array::<u8>(text.len()).map_err(|_| AllocError)?;
        let block = self.alloc.alloc_scratch_raw(self.scope_depth, layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated UTF-8 string on the scratch stack")]
        // SAFETY: `block` lives on the scratch stack for the entire `'s` scope lifetime.
        let placed = unsafe { init_str_in(block, text) };
        Ok(placed)
    }
}

impl fmt::Debug for DualScratch<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DualScratch")
            .field("used", &self.alloc.scratch_used())
            .field("remaining", &self.alloc.remaining())
            .field("scope_depth", &self.scope_depth)
            .finish()
    }
}

// SAFETY: `DualScratch` is `#[repr(C)]` with `header: Header::of::<Self>()` as field 0,
// initialized once in `DualScratch::new` and never mutated afterward.
#[expect(unsafe_code, reason = "`DualScratch` carries its `Headed` vtable header as field 0")]
unsafe impl Headed for DualScratch<'_, '_> {}

// SAFETY: allocations made through `&DualScratch` at `scope_depth` cannot be rewound until the
// scope owning this `DualScratch` ends (nested scopes only rewind back to their own deeper mark
// and block outer `DualScratch` handles via `scope_depth`).
#[expect(unsafe_code, reason = "`DualScratch` satisfies `BumpAlloc` scoped bulk-reclaim contract")]
unsafe impl BumpAlloc for DualScratch<'_, '_> {}

impl<'a> Provide<'a, Alloc<'a>> for DualScratch<'_, '_> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'a> {
        Alloc::of(self)
    }
}

impl<'a> Provide<'a, Bump<'a>> for DualScratch<'_, '_> {
    #[inline(always)]
    fn provide(&'a self) -> Bump<'a> {
        Bump::of(self)
    }
}

impl<'a> Provide<'a, FrameArena<'a>> for DualScratch<'_, '_> {
    #[inline(always)]
    fn provide(&'a self) -> FrameArena<'a> {
        FrameArena::of_frame(self)
    }
}

// SAFETY: allocates disjoint aligned blocks downward from `scratch_cursor` while enforcing
// `start >= out_cursor` and active `scope_depth`; never overlaps output or outer scratch blocks.
#[expect(
    unsafe_code,
    reason = "implementing `core::alloc::Allocator` for `DualStackAlloc`'s top downward scratch stack"
)]
unsafe impl Allocator for DualScratch<'_, '_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.alloc.alloc_scratch_raw(self.scope_depth, layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let block = self.alloc.alloc_scratch_raw(self.scope_depth, layout)?;
        if layout.size() > 0 {
            // SAFETY: `block` was just allocated for `layout.size()` exclusive bytes.
            unsafe { block.cast::<u8>().write_bytes(0, layout.size()) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0
            || self.scope_depth == SCRATCH_DEPTH_OVERFLOW
            || self.scope_depth != self.alloc.scratch_depth.get()
        {
            return;
        }
        if let Some(start) = self.alloc.checked_scratch_offset(ptr)
            && start == self.alloc.scratch_cursor.get()
            && let Some(end) = start.checked_add(layout.size())
            && end <= self.scope_ceiling
        {
            self.alloc.scratch_cursor.set(end);
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.alloc.alloc_scratch_raw(self.scope_depth, new_layout);
        }
        let fresh = self.alloc.alloc_scratch_raw(self.scope_depth, new_layout)?;
        let copy_len = old_layout.size().min(new_layout.size());
        // SAFETY: `ptr` holds `old_layout.size()` live bytes and `fresh` is a disjoint fresh block.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
        Ok(fresh)
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.allocate_zeroed(new_layout);
        }
        // SAFETY: caller's contract for `grow_zeroed` matches `grow`.
        let block = unsafe { self.grow(ptr, old_layout, new_layout) }?;
        let extra = new_layout.size().saturating_sub(old_layout.size());
        if extra > 0 {
            // SAFETY: `old_layout.size() <= new_layout.size() == block.len()`.
            let tail = unsafe { block.cast::<u8>().add(old_layout.size()) };
            // SAFETY: `[old_layout.size(), new_layout.size())` is exclusively owned inside `block`.
            unsafe { tail.write_bytes(0, extra) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if new_layout.size() == 0 {
            // SAFETY: caller guarantees `ptr` is live with `old_layout`.
            unsafe { self.deallocate(ptr, old_layout) };
            return Ok(dangling_for(new_layout));
        }
        if !ptr.addr().get().is_multiple_of(new_layout.align()) {
            let fresh = self.alloc.alloc_scratch_raw(self.scope_depth, new_layout)?;
            let copy_len = new_layout.size().min(old_layout.size());
            // SAFETY: `ptr` holds at least `copy_len` bytes and `fresh` is a disjoint fresh block.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
            return Ok(fresh);
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new_layout.size()))
    }
}

/// RAII scope guard for [`DualStackAlloc`]'s top scratch stack.
///
/// Dropping `ScratchMark` rewinds `scratch_cursor` back to its saved position in 1 store while
/// leaving every allocation on the bottom output stack completely intact.
pub struct ScratchMark<'m, 'buf> {
    alloc: &'m mut DualStackAlloc<'buf>,
    saved_top: usize,
    saved_depth: u32,
}

impl<'buf> ScratchMark<'_, 'buf> {
    /// Returns a handle to the bottom output stack while this scratch mark is active.
    #[inline]
    #[must_use]
    pub fn output(&self) -> DualOutput<'_, 'buf> {
        self.alloc.output()
    }

    /// Returns a handle to the top scratch stack scoped to this mark.
    #[inline]
    #[must_use]
    pub fn scratch(&self) -> DualScratch<'_, 'buf> {
        DualScratch::new(self.alloc, self.alloc.scratch_depth.get(), self.saved_top)
    }

    /// Opens a nested RAII [`ScratchMark`] strictly inside this mark (compile-time LIFO order).
    #[inline]
    #[must_use]
    pub fn nested_mark(&mut self) -> ScratchMark<'_, 'buf> {
        self.alloc.scratch_mark()
    }

    /// Opens a nested [`DualStackAlloc::with_scratch`] closure scope inside this mark.
    #[inline]
    pub fn with_scratch<R>(&self, f: impl for<'s> FnOnce(&'s DualScratch<'s, 'buf>) -> R) -> R {
        self.alloc.with_scratch(f)
    }

    /// Bytes currently used on the bottom output stack.
    #[inline]
    #[must_use]
    pub fn output_used(&self) -> usize {
        self.alloc.output_used()
    }

    /// Bytes currently used on the top scratch stack.
    #[inline]
    #[must_use]
    pub fn scratch_used(&self) -> usize {
        self.alloc.scratch_used()
    }

    /// Free bytes remaining between the output and scratch cursors.
    #[inline]
    #[must_use]
    pub fn remaining(&self) -> usize {
        self.alloc.remaining()
    }
}

impl Drop for ScratchMark<'_, '_> {
    #[inline]
    fn drop(&mut self) {
        self.alloc.scratch_cursor.set(self.saved_top);
        self.alloc.scratch_depth.set(self.saved_depth);
    }
}

impl fmt::Debug for ScratchMark<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ScratchMark")
            .field("saved_top", &self.saved_top)
            .field("scratch_used", &self.alloc.scratch_used())
            .field("output_used", &self.alloc.output_used())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 3. VirtualStackAlloc: VA-Reserved Contiguous Growable Stack
// ---------------------------------------------------------------------------

/// Virtual-memory page reservation and demand-commit driver backing [`VirtualStackAlloc`].
///
/// # Safety
///
/// Implementations must uphold the contiguous virtual-address invariants:
/// 1. [`base`](Self::base) never moves for the entire lifetime of `self`.
/// 2. [`page_size`](Self::page_size) is a constant non-zero power of two.
/// 3. After [`commit_to`](Self::commit_to)`(needed)` returns `Ok(())`,
///    `committed_bytes() >= needed` and `[base, base + committed_bytes())` is readable, writable,
///    and exclusively owned by `self`.
/// 4. [`decommit_after`](Self::decommit_after)`(keep)` leaves `[base, base + keep)` completely
///    intact and updates `committed_bytes()` to a value in `keep..=reserved_bytes()`.
#[expect(
    unsafe_code,
    reason = "`VirtualPageDriver` supplies raw contiguous memory backing `VirtualStackAlloc`"
)]
pub unsafe trait VirtualPageDriver {
    /// Constant base pointer of the contiguous virtual address reservation.
    fn base(&self) -> NonNull<u8>;
    /// Total reserved virtual address range in bytes.
    fn reserved_bytes(&self) -> usize;
    /// Page granularity in bytes (non-zero power of two).
    fn page_size(&self) -> usize;
    /// Bytes from `base()` currently backed by committed pages (`<= reserved_bytes()`).
    fn committed_bytes(&self) -> usize;
    /// Ensures at least `[base, base + needed_bytes)` is committed and readable/writable.
    fn commit_to(&self, needed_bytes: usize) -> Result<(), VirtualMemError>;
    /// Returns unused physical pages strictly past `keep_bytes` to the OS/driver.
    /// Returns the number of bytes actually decommitted.
    fn decommit_after(&mut self, keep_bytes: usize) -> Result<usize, VirtualMemError>;
}

/// Production OS virtual-memory driver backed by [`blaze_mem::Region`] (which invokes `blaze-sys`
/// `mmap`/`mprotect`/`madvise`/`munmap` on Unix and `VirtualAlloc`/`VirtualFree` on Windows).
///
/// Reserves contiguous virtual address space with zero physical RAM committed up front, commits
/// pages lazily on demand without moving `base()`, and releases unused tail pages via
/// [`decommit_after`](VirtualPageDriver::decommit_after).
pub struct OsVirtualDriver {
    region: Region,
    page_size: usize,
}

impl OsVirtualDriver {
    /// Reserves `bytes` of contiguous virtual address space tagged with `tag`, committing zero
    /// physical pages upfront.
    pub fn reserve(bytes: usize, tag: Tag) -> Result<Self, VirtualMemError> {
        if bytes == 0 {
            return Err(VirtualMemError::InvalidReserveSize { requested: 0 });
        }
        let region = Region::reserve(bytes, tag)
            .map_err(|_| VirtualMemError::ReserveFailed { requested: bytes })?;
        let page_size = crate::mem::page_size();
        Ok(Self { region, page_size })
    }

    /// Shared reference to the underlying [`blaze_mem::Region`].
    #[inline]
    #[must_use]
    pub fn region(&self) -> &Region {
        &self.region
    }
}

impl fmt::Debug for OsVirtualDriver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OsVirtualDriver")
            .field("reserved_bytes", &self.region.reserved())
            .field("committed_bytes", &self.region.committed())
            .field("page_size", &self.page_size)
            .finish()
    }
}

// SAFETY: `blaze_mem::Region` reserves a fixed contiguous virtual range whose `base()` never
// moves; `ensure(needed)` commits at least `[base, base + needed)` readable/writable; and
// `decommit_after(keep)` preserves `[base, base + keep)` while releasing tail pages.
#[expect(
    unsafe_code,
    reason = "implementing `unsafe trait VirtualPageDriver` over `blaze_mem::Region`"
)]
unsafe impl VirtualPageDriver for OsVirtualDriver {
    #[inline]
    fn base(&self) -> NonNull<u8> {
        self.region.base()
    }

    #[inline]
    fn reserved_bytes(&self) -> usize {
        self.region.reserved()
    }

    #[inline]
    fn page_size(&self) -> usize {
        self.page_size
    }

    #[inline]
    fn committed_bytes(&self) -> usize {
        self.region.committed()
    }

    #[inline]
    fn commit_to(&self, needed_bytes: usize) -> Result<(), VirtualMemError> {
        if needed_bytes > self.region.reserved() {
            return Err(VirtualMemError::ReservationExhausted {
                reserved: self.region.reserved(),
                wanted: needed_bytes,
            });
        }
        self.region.ensure(needed_bytes).map_err(|_| VirtualMemError::CommitFailed {
            committed: self.region.committed(),
            wanted: needed_bytes,
        })
    }

    #[inline]
    fn decommit_after(&mut self, keep_bytes: usize) -> Result<usize, VirtualMemError> {
        let before = self.region.committed();
        self.region
            .decommit_after(keep_bytes)
            .map_err(|_| VirtualMemError::DecommitFailed { keep: keep_bytes, committed: before })?;
        let after = self.region.committed();
        Ok(before.saturating_sub(after))
    }
}

/// Configuration for [`SimVirtualDriver`] (avoids adjacent same-type parameters).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimVirtualConfig {
    /// Simulated page granularity in bytes (must be a non-zero power of two).
    pub page_size: usize,
    /// Optional physical-commit ceiling in bytes (`None` allows committing the full buffer).
    pub commit_limit: Option<usize>,
}

impl SimVirtualConfig {
    /// Creates a [`SimVirtualConfig`] with the given power-of-two `page_size` and no extra
    /// physical commit cap below the buffer length.
    #[inline]
    #[must_use]
    pub const fn new(page_size: usize) -> Self {
        Self { page_size, commit_limit: None }
    }

    /// Sets an explicit simulated physical-RAM commit ceiling in bytes for OOM boundary testing.
    #[inline]
    #[must_use]
    pub const fn with_commit_limit(mut self, commit_limit: usize) -> Self {
        self.commit_limit = Some(commit_limit);
        self
    }
}

/// Deterministic simulated [`VirtualPageDriver`] over a caller-borrowed byte buffer.
///
/// Tracks exact demand-commit page counts, commit/decommit call counts, and optional physical-RAM
/// commit ceilings with zero syscalls and zero global heap — ideal for unit tests and DST.
pub struct SimVirtualDriver<'buf> {
    base: NonNull<u8>,
    reserved_bytes: usize,
    page_size: usize,
    commit_limit_bytes: usize,
    committed_bytes: Cell<usize>,
    commit_calls: Cell<u64>,
    decommit_calls: Cell<u64>,
    decommitted_bytes_total: Cell<u64>,
    _marker: PhantomData<&'buf mut [MaybeUninit<u8>]>,
}

impl<'buf> SimVirtualDriver<'buf> {
    /// Creates a [`SimVirtualDriver`] over uninitialized slice `buf` using `config`.
    ///
    /// The usable reserved capacity is `buf.len()` rounded down to a multiple of `config.page_size`.
    pub fn from_slice(
        buf: &'buf mut [MaybeUninit<u8>],
        config: SimVirtualConfig,
    ) -> Result<Self, VirtualMemError> {
        let len = buf.len();
        let base = NonNull::from(buf).cast::<u8>();
        Self::init(base, len, config)
    }

    /// Creates a [`SimVirtualDriver`] over initialized byte slice `buf` using `config`.
    pub fn from_bytes(
        buf: &'buf mut [u8],
        config: SimVirtualConfig,
    ) -> Result<Self, VirtualMemError> {
        let len = buf.len();
        let base = NonNull::from(buf).cast::<u8>();
        Self::init(base, len, config)
    }

    fn init(
        base: NonNull<u8>,
        raw_len: usize,
        config: SimVirtualConfig,
    ) -> Result<Self, VirtualMemError> {
        let page_size = config.page_size;
        if page_size == 0 || !page_size.is_power_of_two() {
            return Err(VirtualMemError::InvalidPageSize { page_size });
        }
        let reserved_bytes = (raw_len / page_size) * page_size;
        if reserved_bytes == 0 {
            return Err(VirtualMemError::InvalidReserveSize { requested: raw_len });
        }
        let commit_limit_bytes = match config.commit_limit {
            Some(limit) => limit.min(reserved_bytes),
            None => reserved_bytes,
        };
        Ok(Self {
            base,
            reserved_bytes,
            page_size,
            commit_limit_bytes,
            committed_bytes: Cell::new(0),
            commit_calls: Cell::new(0),
            decommit_calls: Cell::new(0),
            decommitted_bytes_total: Cell::new(0),
            _marker: PhantomData,
        })
    }

    /// Number of demand-commit page-growth transitions performed so far.
    #[inline]
    #[must_use]
    pub fn commit_calls(&self) -> u64 {
        self.commit_calls.get()
    }

    /// Number of `decommit_after` operations that actually released at least one page.
    #[inline]
    #[must_use]
    pub fn decommit_calls(&self) -> u64 {
        self.decommit_calls.get()
    }

    /// Cumulative bytes released across all `decommit_after` calls.
    #[inline]
    #[must_use]
    pub fn decommitted_bytes_total(&self) -> u64 {
        self.decommitted_bytes_total.get()
    }

    /// Configured physical-RAM commit ceiling in bytes.
    #[inline]
    #[must_use]
    pub fn commit_limit_bytes(&self) -> usize {
        self.commit_limit_bytes
    }
}

impl fmt::Debug for SimVirtualDriver<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SimVirtualDriver")
            .field("reserved_bytes", &self.reserved_bytes)
            .field("committed_bytes", &self.committed_bytes.get())
            .field("page_size", &self.page_size)
            .field("commit_limit_bytes", &self.commit_limit_bytes)
            .field("commit_calls", &self.commit_calls.get())
            .field("decommit_calls", &self.decommit_calls.get())
            .finish()
    }
}

// SAFETY: `self.base` points to the start of the exclusively borrowed `'buf` slice of at least
// `self.reserved_bytes` bytes and never moves; `commit_to` advances `committed_bytes` in exact
// `page_size` increments up to `commit_limit_bytes <= reserved_bytes`; `decommit_after` only
// zeroes and releases bytes strictly after `keep_aligned >= keep_bytes`.
#[expect(
    unsafe_code,
    reason = "implementing `unsafe trait VirtualPageDriver` for deterministic `SimVirtualDriver`"
)]
unsafe impl VirtualPageDriver for SimVirtualDriver<'_> {
    #[inline]
    fn base(&self) -> NonNull<u8> {
        self.base
    }

    #[inline]
    fn reserved_bytes(&self) -> usize {
        self.reserved_bytes
    }

    #[inline]
    fn page_size(&self) -> usize {
        self.page_size
    }

    #[inline]
    fn committed_bytes(&self) -> usize {
        self.committed_bytes.get()
    }

    #[inline]
    fn commit_to(&self, needed_bytes: usize) -> Result<(), VirtualMemError> {
        if needed_bytes > self.reserved_bytes {
            return Err(VirtualMemError::ReservationExhausted {
                reserved: self.reserved_bytes,
                wanted: needed_bytes,
            });
        }
        let current = self.committed_bytes.get();
        if needed_bytes <= current {
            return Ok(());
        }
        let target = needed_bytes
            .checked_next_multiple_of(self.page_size)
            .ok_or(VirtualMemError::ReservationExhausted {
                reserved: self.reserved_bytes,
                wanted: needed_bytes,
            })?;
        if target > self.reserved_bytes {
            return Err(VirtualMemError::ReservationExhausted {
                reserved: self.reserved_bytes,
                wanted: target,
            });
        }
        if target > self.commit_limit_bytes {
            return Err(VirtualMemError::CommitFailed { committed: current, wanted: target });
        }
        self.committed_bytes.set(target);
        self.commit_calls.set(self.commit_calls.get() + 1);
        Ok(())
    }

    #[inline]
    fn decommit_after(&mut self, keep_bytes: usize) -> Result<usize, VirtualMemError> {
        let keep_aligned = keep_bytes
            .checked_next_multiple_of(self.page_size)
            .unwrap_or(self.reserved_bytes)
            .min(self.reserved_bytes);
        let before = self.committed_bytes.get();
        if keep_aligned >= before {
            return Ok(0);
        }
        let freed = before - keep_aligned;
        // Zero the released tail to mirror OS zero-on-recommit semantics (`MADV_DONTNEED` /
        // `MEM_DECOMMIT`) and catch any stale-data reliance in tests.
        // SAFETY: `keep_aligned < before <= self.reserved_bytes`, exclusively owned via `&mut self`.
        let tail = unsafe { self.base.add(keep_aligned) };
        // SAFETY: `[keep_aligned, before)` is exclusively owned and `freed == before - keep_aligned`.
        unsafe { tail.write_bytes(0, freed) };
        self.committed_bytes.set(keep_aligned);
        self.decommit_calls.set(self.decommit_calls.get() + 1);
        let freed_u64 = u64::try_from(freed).unwrap_or(u64::MAX);
        self.decommitted_bytes_total.set(self.decommitted_bytes_total.get().saturating_add(freed_u64));
        Ok(freed)
    }
}

/// Saved cursor mark returned by [`VirtualStackAlloc::mark`] for [`VirtualStackAlloc::rewind`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualMark {
    offset: usize,
}

impl VirtualMark {
    /// Byte offset from the reservation base where this mark was taken.
    #[inline]
    #[must_use]
    pub const fn offset(self) -> usize {
        self.offset
    }
}

/// Contiguous VA-reserved growable bump stack with zero `realloc` copies and stable pointers.
///
/// Reserves a large virtual address range upfront (0 physical RAM pages committed), commits pages
/// linearly on demand through `D: VirtualPageDriver`, grows top allocations strictly in place
/// without moving pointers, and returns unused tail pages to the OS/driver via
/// [`decommit_tail`](Self::decommit_tail).
#[repr(C)]
#[blaze::bump_alloc]
pub struct VirtualStackAlloc<D: VirtualPageDriver = OsVirtualDriver> {
    /// First field for [`Headed`]: allows zero-wrapper [`Alloc::of`] / [`Bump::of`].
    header: Header,
    driver: D,
    cursor: Cell<usize>,
    peak_used: Cell<usize>,
}

impl VirtualStackAlloc<OsVirtualDriver> {
    /// Reserves `bytes` of contiguous OS virtual address space (e.g. `64 MiB`..`4 GiB`) with
    /// zero physical pages committed up front.
    pub fn reserve(bytes: usize, tag: Tag) -> Result<Self, VirtualMemError> {
        let driver = OsVirtualDriver::reserve(bytes, tag)?;
        Ok(Self::with_driver(driver))
    }
}

impl<D: VirtualPageDriver> VirtualStackAlloc<D> {
    /// Constructs a [`VirtualStackAlloc`] over any [`VirtualPageDriver`] (`OsVirtualDriver` or
    /// [`SimVirtualDriver`]).
    #[inline]
    #[must_use]
    pub fn with_driver(driver: D) -> Self {
        Self {
            header: Header::of::<Self>(),
            driver,
            cursor: Cell::new(0),
            peak_used: Cell::new(0),
        }
    }

    /// Total reserved virtual address capacity in bytes.
    #[inline]
    #[must_use]
    pub fn reserve_cap(&self) -> usize {
        self.driver.reserved_bytes()
    }

    /// Bytes currently backed by committed physical pages.
    #[inline]
    #[must_use]
    pub fn committed_bytes(&self) -> usize {
        self.driver.committed_bytes()
    }

    /// Number of currently committed pages (`committed_bytes() / page_size()`).
    #[inline]
    #[must_use]
    pub fn committed_pages(&self) -> usize {
        self.driver.committed_bytes() / self.driver.page_size()
    }

    /// Page granularity reported by the driver in bytes.
    #[inline]
    #[must_use]
    pub fn page_size(&self) -> usize {
        self.driver.page_size()
    }

    /// Bytes currently handed out from the base of the stack.
    #[inline]
    #[must_use]
    pub fn used_bytes(&self) -> usize {
        self.cursor.get()
    }

    /// Peak bytes ever used simultaneously on this stack.
    #[inline]
    #[must_use]
    pub fn peak_used_bytes(&self) -> usize {
        self.peak_used.get()
    }

    /// Remaining virtual address capacity in bytes (`reserve_cap() - used_bytes()`).
    #[inline]
    #[must_use]
    pub fn remaining_bytes(&self) -> usize {
        self.driver.reserved_bytes().saturating_sub(self.cursor.get())
    }

    /// Shared reference to the underlying [`VirtualPageDriver`].
    #[inline]
    #[must_use]
    pub fn driver(&self) -> &D {
        &self.driver
    }

    /// Captures the current stack cursor for a later [`rewind`](Self::rewind).
    #[inline]
    #[must_use]
    pub fn mark(&self) -> VirtualMark {
        VirtualMark { offset: self.cursor.get() }
    }

    /// Rewinds the stack cursor back to `mark`.
    ///
    /// Taking `&mut self` statically guarantees no live references point past `mark`. Already
    /// committed pages stay warm until [`decommit_tail`](Self::decommit_tail) is called.
    #[inline]
    pub fn rewind(&mut self, mark: VirtualMark) -> Result<(), VirtualMemError> {
        let used = self.cursor.get();
        if mark.offset > used {
            return Err(VirtualMemError::InvalidMark { mark: mark.offset, used });
        }
        self.cursor.set(mark.offset);
        Ok(())
    }

    /// Rewinds the stack cursor back to `0` while keeping committed pages warm for reuse.
    #[inline]
    pub fn reset(&mut self) {
        self.cursor.set(0);
    }

    /// Returns unused committed physical pages strictly past [`used_bytes`](Self::used_bytes) back
    /// to the OS/driver, leaving `[0, used_bytes())` 100% intact. Returns bytes decommitted.
    #[inline]
    pub fn decommit_tail(&mut self) -> Result<usize, VirtualMemError> {
        self.driver.decommit_after(self.cursor.get())
    }

    /// One-word erased [`Alloc`] handle borrowing `self`.
    #[inline]
    #[must_use]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// One-word [`Bump`] handle borrowing `self`.
    #[inline]
    #[must_use]
    pub fn bump(&self) -> Bump<'_> {
        Bump::of(self)
    }

    /// Branded [`FrameArena`] handle borrowing `self` (`FrameVec`, `FrameString`, ...).
    #[inline]
    #[must_use]
    pub fn arena(&self) -> FrameArena<'_> {
        FrameArena::of_frame(self)
    }

    /// Places `value` on this virtual stack; its address never moves for the lifetime of `&self`.
    #[inline]
    pub fn alloc_copy<T: Copy>(&self, value: T) -> Result<&mut T, AllocError> {
        let block = self.alloc_raw(Layout::new::<T>())?;
        #[expect(unsafe_code, reason = "initializing freshly allocated `T` on `VirtualStackAlloc`")]
        // SAFETY: `block` lives at a stable virtual address for the lifetime of `&self`.
        let placed = unsafe { init_copy_in(block, value) };
        Ok(placed)
    }

    /// Copies `values` onto this virtual stack; its address never moves for the lifetime of `&self`.
    #[inline]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> Result<&mut [T], AllocError> {
        let layout = Layout::array::<T>(values.len()).map_err(|_| AllocError)?;
        let block = self.alloc_raw(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated slice on `VirtualStackAlloc`")]
        // SAFETY: `block` lives at a stable virtual address for the lifetime of `&self`.
        let placed = unsafe { init_slice_copy_in(block, values) };
        Ok(placed)
    }

    /// Copies `text` onto this virtual stack; its address never moves for the lifetime of `&self`.
    #[inline]
    pub fn alloc_str(&self, text: &str) -> Result<&mut str, AllocError> {
        let layout = Layout::array::<u8>(text.len()).map_err(|_| AllocError)?;
        let block = self.alloc_raw(layout)?;
        #[expect(unsafe_code, reason = "initializing freshly allocated UTF-8 string on `VirtualStackAlloc`")]
        // SAFETY: `block` lives at a stable virtual address for the lifetime of `&self`.
        let placed = unsafe { init_str_in(block, text) };
        Ok(placed)
    }

    fn alloc_raw(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(dangling_for(layout));
        }
        let cur = self.cursor.get();
        let base_addr = self.driver.base().addr().get();
        let cur_addr = base_addr.checked_add(cur).ok_or(AllocError)?;
        let aligned_addr = cur_addr.checked_next_multiple_of(layout.align()).ok_or(AllocError)?;
        let start = cur.checked_add(aligned_addr - cur_addr).ok_or(AllocError)?;
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        self.driver.commit_to(end).map_err(|_| AllocError)?;
        if end > self.driver.committed_bytes() {
            return Err(AllocError);
        }
        self.cursor.set(end);
        if end > self.peak_used.get() {
            self.peak_used.set(end);
        }
        #[expect(unsafe_code, reason = "deriving committed block pointer inside `VirtualStackAlloc`")]
        // SAFETY: `start <= end <= driver.committed_bytes() <= driver.reserved_bytes()`.
        let ptr = unsafe { self.driver.base().add(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    #[inline]
    fn checked_offset(&self, ptr: NonNull<u8>) -> Option<usize> {
        let off = ptr.addr().get().checked_sub(self.driver.base().addr().get())?;
        if off <= self.cursor.get() { Some(off) } else { None }
    }
}

impl<D: VirtualPageDriver> fmt::Debug for VirtualStackAlloc<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VirtualStackAlloc")
            .field("reserve_cap", &self.reserve_cap())
            .field("committed_bytes", &self.committed_bytes())
            .field("used_bytes", &self.used_bytes())
            .field("peak_used_bytes", &self.peak_used_bytes())
            .finish()
    }
}

// SAFETY: `VirtualStackAlloc` is `#[repr(C)]` with `header: Header::of::<Self>()` as field 0,
// initialized once in `with_driver` and never mutated afterward.
#[expect(unsafe_code, reason = "`VirtualStackAlloc` carries its `Headed` vtable header as field 0")]
unsafe impl<D: VirtualPageDriver> Headed for VirtualStackAlloc<D> {}

// SAFETY: allocations through `&VirtualStackAlloc` stay live at fixed virtual addresses for the
// entire borrow until `&mut self` (`rewind`, `reset`, `decommit_tail`) or drop.
#[expect(unsafe_code, reason = "`VirtualStackAlloc` satisfies `BumpAlloc` bulk-reclaim contract")]
unsafe impl<D: VirtualPageDriver> BumpAlloc for VirtualStackAlloc<D> {}

impl<'a, D: VirtualPageDriver> Provide<'a, Alloc<'a>> for VirtualStackAlloc<D> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'a> {
        Alloc::of(self)
    }
}

impl<'a, D: VirtualPageDriver> Provide<'a, Bump<'a>> for VirtualStackAlloc<D> {
    #[inline(always)]
    fn provide(&'a self) -> Bump<'a> {
        Bump::of(self)
    }
}

impl<'a, D: VirtualPageDriver> Provide<'a, FrameArena<'a>> for VirtualStackAlloc<D> {
    #[inline(always)]
    fn provide(&'a self) -> FrameArena<'a> {
        FrameArena::of_frame(self)
    }
}

// SAFETY: allocates contiguous aligned blocks from `driver.base()` after committing pages via
// `driver.commit_to(end)`. Top-block `grow`/`grow_zeroed` extends in place by committing more
// contiguous pages with zero copying and identical pointer address.
#[expect(
    unsafe_code,
    reason = "implementing `core::alloc::Allocator` for `VirtualStackAlloc` over `VirtualPageDriver`"
)]
unsafe impl<D: VirtualPageDriver> Allocator for VirtualStackAlloc<D> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.alloc_raw(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let block = self.alloc_raw(layout)?;
        if layout.size() > 0 {
            // SAFETY: `block` was just committed and allocated for `layout.size()` bytes; memory
            // reused after `rewind` without `decommit_tail` may hold prior bytes.
            unsafe { block.cast::<u8>().write_bytes(0, layout.size()) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        if let Some(start) = self.checked_offset(ptr)
            && start.checked_add(layout.size()) == Some(self.cursor.get())
        {
            self.cursor.set(start);
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.alloc_raw(new_layout);
        }
        if let Some(start) = self.checked_offset(ptr)
            && start.checked_add(old_layout.size()) == Some(self.cursor.get())
            && ptr.addr().get().is_multiple_of(new_layout.align())
        {
            let end = start.checked_add(new_layout.size()).ok_or(AllocError)?;
            self.driver.commit_to(end).map_err(|_| AllocError)?;
            if end > self.driver.committed_bytes() {
                return Err(AllocError);
            }
            self.cursor.set(end);
            if end > self.peak_used.get() {
                self.peak_used.set(end);
            }
            // Re-derive from `driver.base()` so provenance spans `[start, end)`.
            // SAFETY: `start <= end <= driver.committed_bytes() <= driver.reserved_bytes()`.
            let grown = unsafe { self.driver.base().add(start) };
            return Ok(NonNull::slice_from_raw_parts(grown, new_layout.size()));
        }
        let fresh = self.alloc_raw(new_layout)?;
        let copy_len = old_layout.size().min(new_layout.size());
        // SAFETY: `ptr` holds `old_layout.size()` live bytes and `fresh` is a disjoint fresh block.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
        Ok(fresh)
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old_layout.size() == 0 {
            return self.allocate_zeroed(new_layout);
        }
        // SAFETY: caller's contract for `grow_zeroed` matches `grow`.
        let block = unsafe { self.grow(ptr, old_layout, new_layout) }?;
        let extra = new_layout.size().saturating_sub(old_layout.size());
        if extra > 0 {
            // SAFETY: `old_layout.size() <= new_layout.size() == block.len()`.
            let tail = unsafe { block.cast::<u8>().add(old_layout.size()) };
            // SAFETY: `[old_layout.size(), new_layout.size())` is exclusively owned inside `block`.
            unsafe { tail.write_bytes(0, extra) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if new_layout.size() == 0 {
            // SAFETY: caller guarantees `ptr` is live with `old_layout`.
            unsafe { self.deallocate(ptr, old_layout) };
            return Ok(dangling_for(new_layout));
        }
        if !ptr.addr().get().is_multiple_of(new_layout.align()) {
            let fresh = self.alloc_raw(new_layout)?;
            let copy_len = new_layout.size().min(old_layout.size());
            // SAFETY: `ptr` holds at least `copy_len` bytes and `fresh` is a disjoint fresh block.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), fresh.cast::<u8>().as_ptr(), copy_len) };
            return Ok(fresh);
        }
        if let Some(start) = self.checked_offset(ptr)
            && start.checked_add(old_layout.size()) == Some(self.cursor.get())
        {
            self.cursor.set(start + new_layout.size());
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new_layout.size()))
    }
}

// ---------------------------------------------------------------------------
// Unit & causal tests (Rule 23 + Rule 43)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::alloc::{Allocator, Layout};
    use core::{mem::MaybeUninit, ptr::NonNull};

    use blaze_mem::Tag;
    use blaze_own::{FrameVec, Vec as OwnVec, with_alloc};

    use super::{
        DualStackAlloc, MAX_SIZE_CLASS, SIZE_CLASS_BYTES, SIZE_CLASS_COUNT, SimVirtualConfig,
        SimVirtualDriver, SizeClassAlloc, SliceOversize, VirtualMemError, VirtualStackAlloc,
        size_class_index,
    };

    #[repr(align(4096))]
    struct AlignedBuf<const N: usize>([MaybeUninit<u8>; N]);

    impl<const N: usize> AlignedBuf<N> {
        const fn uninit() -> Self {
            Self([MaybeUninit::uninit(); N])
        }

        fn as_mut_slice(&mut self) -> &mut [MaybeUninit<u8>] {
            &mut self.0
        }
    }

    #[test]
    fn size_class_index_covers_all_nine_bins_and_alignment() {
        for (expected_idx, &class_bytes) in SIZE_CLASS_BYTES.iter().enumerate() {
            let exact = Layout::from_size_align(class_bytes, 1).expect("valid layout");
            assert_eq!(size_class_index(exact), Some(expected_idx));
            let aligned = Layout::from_size_align(1, class_bytes).expect("valid aligned layout");
            assert_eq!(size_class_index(aligned), Some(expected_idx));
        }
        let tiny = Layout::from_size_align(1, 1).expect("valid tiny layout");
        assert_eq!(size_class_index(tiny), Some(0));
        let over_size = Layout::from_size_align(MAX_SIZE_CLASS + 1, 8).expect("valid oversize");
        assert_eq!(size_class_index(over_size), None);
        let over_align = Layout::from_size_align(16, MAX_SIZE_CLASS * 2).expect("valid overalign");
        assert_eq!(size_class_index(over_align), None);
    }

    #[test]
    fn size_class_alloc_10k_mixed_churn_lifo_reuse_and_zero_slab_growth() {
        // 128 KiB aligned backing: ample room for initial slabs across all 9 bins.
        let mut storage = AlignedBuf::<{ 128 * 1024 }>::uninit();
        let mut alloc = SizeClassAlloc::from_slice(storage.as_mut_slice());

        // Maintain a live window of 2 slots per bin across all 9 bins (18 live slots total).
        let mut live: [[Option<(NonNull<u8>, Layout, u8)>; 2]; SIZE_CLASS_COUNT] =
            [[None; 2]; SIZE_CLASS_COUNT];

        // Warmup: allocate and free 2 slots in every bin so each bin has carved its slab.
        for (bin_idx, (&class_bytes, row)) in SIZE_CLASS_BYTES.iter().zip(live.iter_mut()).enumerate() {
            let req_size = if class_bytes > 16 { class_bytes - 3 } else { 12 };
            let layout = Layout::from_size_align(req_size, 8).expect("valid layout");
            for (slot, entry) in row.iter_mut().enumerate() {
                let block = alloc.allocate(layout).expect("warmup alloc succeeds");
                assert!(block.cast::<u8>().addr().get().is_multiple_of(class_bytes));
                let tag = u8::try_from((bin_idx * 17 + slot) % 251).expect("fits u8");
                #[expect(unsafe_code, reason = "writing sentinel pattern into freshly allocated test block")]
                // SAFETY: `block` was just allocated for `req_size` exclusive bytes.
                unsafe {
                    block.cast::<u8>().write_bytes(tag, req_size);
                }
                *entry = Some((block.cast::<u8>(), layout, tag));
            }
        }
        // Free one slot per bin so every bin's LIFO free list is primed before steady-state churn.
        for row in &mut live {
            if let Some((ptr, layout, _)) = row[0].take() {
                #[expect(unsafe_code, reason = "freeing test block back to SizeClassAlloc")]
                // SAFETY: `ptr` was allocated from `alloc` with `layout`.
                unsafe {
                    alloc.deallocate(ptr, layout);
                }
            }
        }

        let backing_after_warmup = alloc.stats().backing_used;
        assert!(backing_after_warmup > 0, "warmup must carve slabs from backing");

        // Steady-state churn: 10,000 mixed-size alloc/free operations across all 9 bins.
        for iter in 0usize..10_000 {
            let bin_idx = iter % SIZE_CLASS_COUNT;
            let class_bytes = SIZE_CLASS_BYTES[bin_idx];
            let req_size = if class_bytes > 16 { class_bytes - (iter % 7) } else { 1 + (iter % 16) };
            let layout = Layout::from_size_align(req_size, 1).expect("valid layout");

            // Pop from LIFO free list into empty slot `slot_idx`.
            let slot_idx = if live[bin_idx][0].is_none() { 0 } else { 1 };
            let other_idx = 1 - slot_idx;

            let block = alloc.allocate(layout).expect("steady-state alloc must succeed via LIFO");
            assert!(block.cast::<u8>().addr().get().is_multiple_of(class_bytes));
            let tag = u8::try_from((iter % 251) + 1).expect("fits u8");
            #[expect(unsafe_code, reason = "filling test allocation with deterministic tag byte")]
            // SAFETY: `block` is exclusively allocated for `req_size` bytes.
            unsafe {
                block.cast::<u8>().write_bytes(tag, req_size);
            }
            live[bin_idx][slot_idx] = Some((block.cast::<u8>(), layout, tag));

            // Verify the surviving neighbor slot in the same bin is untouched, then free it.
            if let Some((old_ptr, old_layout, old_tag)) = live[bin_idx][other_idx].take() {
                #[expect(unsafe_code, reason = "reading test bytes to verify zero aliasing corruption")]
                // SAFETY: `old_ptr` is still live for `old_layout.size()` bytes.
                let first_byte = unsafe { old_ptr.read() };
                assert_eq!(first_byte, old_tag, "neighbor slot corrupted in bin {bin_idx}");
                #[expect(unsafe_code, reason = "returning neighbor slot to SizeClassAlloc LIFO stack")]
                // SAFETY: `old_ptr` was allocated from `alloc` with `old_layout`.
                unsafe {
                    alloc.deallocate(old_ptr, old_layout);
                }
            }
        }

        // Free remaining live slots.
        for row in &mut live {
            for entry in row.iter_mut() {
                if let Some((ptr, layout, _)) = entry.take() {
                    #[expect(unsafe_code, reason = "draining remaining live test allocations")]
                    // SAFETY: `ptr` was allocated from `alloc` with `layout`.
                    unsafe {
                        alloc.deallocate(ptr, layout);
                    }
                }
            }
        }

        let stats = alloc.stats();
        assert_eq!(stats.total_live_count, 0, "all slots freed");
        assert_eq!(
            stats.backing_used, backing_after_warmup,
            "steady-state 10k churn must cause zero slab growth"
        );
        assert!(
            stats.total_lifo_reuse_hits >= 10_000,
            "expected >= 10,000 LIFO reuse hits, got {}",
            stats.total_lifo_reuse_hits
        );
        assert_eq!(stats.fragmentation_pct, 0);
        for bin in &stats.bins {
            assert!(bin.lifo_reuse_hits > 0, "bin {}B had zero LIFO hits", bin.class_bytes);
            assert_eq!(bin.live_count, 0);
            assert!(bin.high_water_count >= 2);
            assert_eq!(bin.fragmentation_pct, 0);
        }

        // O(1) bulk reset rewinds all 9 bins and backing cursor back to 0.
        alloc.reset();
        let after_reset = alloc.stats();
        assert_eq!(after_reset.backing_used, 0);
        assert_eq!(after_reset.total_live_count, 0);
        for bin in &after_reset.bins {
            assert_eq!(bin.free_list_count, 0);
            assert_eq!(bin.slab_slots_carved, 0);
        }
        // Allocation works cleanly again right after reset, including through erased `Alloc`.
        let sum = with_alloc(&alloc, |a| {
            let mut v = OwnVec::<u64, _>::new_in(a);
            for i in 0u64..16 {
                v.try_push(i).expect("push fits in reset SizeClassAlloc");
            }
            v.iter().copied().sum::<u64>()
        });
        assert_eq!(sum, 120);
    }

    #[test]
    fn size_class_oversize_refusal_and_slice_delegation() {
        let mut small_buf = AlignedBuf::<{ 16 * 1024 }>::uninit();
        let alloc = SizeClassAlloc::from_slice(small_buf.as_mut_slice());
        let big_layout = Layout::from_size_align(8192, 16).expect("valid big layout");
        assert!(alloc.allocate(big_layout).is_err(), "RefuseOversize must refuse > 4 KiB");
        assert_eq!(alloc.stats().oversize_refusals, 1);

        // Same-bin grow/shrink is zero-copy in place.
        let l20 = Layout::from_size_align(20, 4).expect("valid");
        let l32 = Layout::from_size_align(32, 8).expect("valid");
        let p = alloc.allocate(l20).expect("alloc 20B").cast::<u8>();
        #[expect(unsafe_code, reason = "testing in-place same-bin grow on SizeClassAlloc")]
        // SAFETY: `p` is live with `l20`, growing within the 32B bin.
        let grown = unsafe { alloc.grow(p, l20, l32) }.expect("same-bin grow");
        assert_eq!(grown.cast::<u8>().addr(), p.addr(), "same-bin grow must stay in place");
        #[expect(unsafe_code, reason = "freeing grown same-bin test block")]
        // SAFETY: `grown` is live with `l32`.
        unsafe {
            alloc.deallocate(grown.cast::<u8>(), l32);
        }

        // Explicit `SliceOversize` handles > 4 KiB without touching any global heap.
        let mut main_buf = AlignedBuf::<{ 16 * 1024 }>::uninit();
        let mut over_buf = AlignedBuf::<{ 32 * 1024 }>::uninit();
        let mut with_over = SizeClassAlloc::from_slice_with_oversize(
            main_buf.as_mut_slice(),
            SliceOversize::from_slice(over_buf.as_mut_slice()),
        );
        let big = with_over.allocate(big_layout).expect("SliceOversize handles 8 KiB");
        assert_eq!(big.len(), 8192);
        assert_eq!(with_over.stats().oversize_allocs, 1);
        assert!(with_over.oversize().used() >= 8192);
        with_over.reset();
        assert_eq!(with_over.oversize().used(), 0);
    }

    #[test]
    fn dual_stack_1000_nested_scratch_loops_preserve_output_and_guard_collision() {
        let mut storage = AlignedBuf::<{ 64 * 1024 }>::uninit();
        let mut dual = DualStackAlloc::from_slice(storage.as_mut_slice());

        // Allocate surviving output anchor before scratch loops.
        let header_slice = dual
            .output()
            .alloc_slice_copy(&[0xDEu8, 0xAD, 0xBE, 0xEF, 0xCA, 0xFE])
            .expect("output header");

        let mut surviving_records = OwnVec::<&mut [u32], _>::new_in(dual.output());
        let mut first_iter_peak = 0usize;

        for iter in 0u32..1_000 {
            let out = dual.output();
            let checksum = dual.with_scratch(|outer_scratch| {
                let outer_buf = outer_scratch
                    .alloc_slice_copy(&[iter, iter + 1, iter + 2, iter + 3])
                    .expect("outer scratch alloc");

                let inner_sum = dual.with_scratch(|inner_scratch| {
                    // Outer scratch handle MUST be refused while inner scope is active!
                    assert!(
                        outer_scratch.alloc_copy(99u64).is_err(),
                        "outer scratch must be blocked while inner scope is active"
                    );
                    let tmp = inner_scratch
                        .alloc_slice_copy(&[1u32; 64])
                        .expect("inner scratch alloc");
                    tmp.iter().copied().sum::<u32>()
                });

                // After inner scope exits, outer scratch is active again and its bytes are intact!
                assert_eq!(outer_buf, &[iter, iter + 1, iter + 2, iter + 3]);
                let extra = outer_scratch.alloc_copy(inner_sum).expect("outer scratch resumes");
                outer_buf.iter().copied().sum::<u32>() + *extra
            });

            // Scratch stack MUST be completely empty right after `with_scratch` returns!
            assert_eq!(dual.scratch_used(), 0, "scratch leaked on iteration {iter}");
            if iter == 0 {
                first_iter_peak = dual.scratch_peak();
                assert!(first_iter_peak > 0, "scratch must have been used");
            } else {
                assert_eq!(
                    dual.scratch_peak(),
                    first_iter_peak,
                    "scratch peak grew across iteration {iter}"
                );
            }

            // Persist every 25th iteration's result onto the bottom output stack.
            if iter.is_multiple_of(25) {
                let rec = out
                    .alloc_slice_copy(&[iter, checksum])
                    .expect("output record survives scratch");
                surviving_records.try_push(rec).expect("push record ptr");
            }
        }

        // Verify ALL surviving output data is byte-for-byte intact after 1,000 scratch cycles!
        assert_eq!(header_slice, &[0xDEu8, 0xAD, 0xBE, 0xEF, 0xCA, 0xFE]);
        assert_eq!(surviving_records.len(), 40);
        for (idx, rec) in surviving_records.iter().enumerate() {
            let iter = u32::try_from(idx * 25).expect("fits u32");
            let expected_sum = iter + (iter + 1) + (iter + 2) + (iter + 3) + 64;
            assert_eq!(rec[0], iter);
            assert_eq!(rec[1], expected_sum);
        }
        drop(surviving_records);

        // Verify explicit RAII `ScratchMark` + nested mark rewinds scratch in 1 store while
        // keeping output allocations intact.
        let output_before_mark = dual.output_used();
        {
            let mut mark = dual.scratch_mark();
            let _o = mark.output().alloc_copy(0x1234_5678u32).expect("output inside mark");
            let _s = mark.scratch().alloc_slice_copy(&[7u8; 512]).expect("scratch inside mark");
            assert!(mark.scratch_used() >= 512);
            let outer_used = mark.scratch_used();
            {
                let nested = mark.nested_mark();
                let _ns = nested
                    .scratch()
                    .alloc_slice_copy(&[9u8; 256])
                    .expect("nested scratch");
                assert!(nested.scratch_used() >= outer_used + 256);
            }
            assert_eq!(mark.scratch_used(), outer_used, "nested mark rewound cleanly");
        }
        assert_eq!(dual.scratch_used(), 0, "outer ScratchMark rewound cleanly");
        assert!(dual.output_used() > output_before_mark, "output survived ScratchMark");

        // Verify collision boundary (`out_cursor` vs `scratch_cursor`): clean Err, zero overlap!
        let mut small = AlignedBuf::<256>::uninit();
        let tight = DualStackAlloc::from_slice(small.as_mut_slice());
        let out_block = tight
            .output()
            .alloc_slice_copy(&[0xAAu8; 160])
            .expect("160B output fits in 256B");
        tight.with_scratch(|scratch| {
            let scratch_block = scratch
                .alloc_slice_copy(&[0x55u8; 80])
                .expect("80B scratch fits in remaining 96B");
            // Only 16 bytes remain between output (160) and scratch (176): 17B MUST fail cleanly!
            assert_eq!(tight.remaining(), 16);
            assert!(
                tight.output().alloc_slice_copy(&[0u8; 17]).is_err(),
                "output past scratch cursor must fail cleanly"
            );
            assert!(
                scratch.alloc_slice_copy(&[0u8; 17]).is_err(),
                "scratch past output cursor must fail cleanly"
            );
            // Exact 16-byte fit succeeds with zero overlap!
            let exact = tight.output().alloc_slice_copy(&[0x33u8; 16]).expect("exact 16B fits");
            assert_eq!(tight.remaining(), 0);
            assert!(tight.output().alloc_copy(1u8).is_err());
            assert!(scratch.alloc_copy(1u8).is_err());
            assert!(out_block.iter().all(|&b| b == 0xAA));
            assert!(exact.iter().all(|&b| b == 0x33));
            assert!(scratch_block.iter().all(|&b| b == 0x55));
        });
        assert_eq!(tight.scratch_used(), 0);
        assert_eq!(tight.remaining(), 80);
    }

    #[test]
    fn virtual_stack_pointer_stability_100x_demand_commit_decommit_and_oom() {
        // 32 KiB simulated VA reservation, 256 B pages, 8 KiB physical commit ceiling initially.
        let mut sim_mem = AlignedBuf::<{ 32 * 1024 }>::uninit();
        let cfg = SimVirtualConfig::new(256).with_commit_limit(8 * 1024);
        let driver = SimVirtualDriver::from_slice(sim_mem.as_mut_slice(), cfg).expect("valid sim");
        let mut vstack = VirtualStackAlloc::with_driver(driver);

        // 0 physical pages committed immediately after reserve!
        assert_eq!(vstack.reserve_cap(), 32 * 1024);
        assert_eq!(vstack.committed_bytes(), 0);
        assert_eq!(vstack.committed_pages(), 0);
        assert_eq!(vstack.used_bytes(), 0);

        // Allocate a 16-byte prefix block and record its exact virtual pointer address.
        let l16 = Layout::from_size_align(16, 16).expect("valid");
        let mut block = vstack.allocate(l16).expect("initial 16B alloc");
        let ptr_before = block.cast::<u8>().addr();
        assert_eq!(vstack.committed_pages(), 1, "first 16B commits exactly 1 page");
        assert_eq!(vstack.driver().commit_calls(), 1);

        // Write deterministic pattern into the initial 16 bytes.
        #[expect(unsafe_code, reason = "writing initial test bytes before 100x in-place growth")]
        // SAFETY: `block` is live and committed for 16 bytes.
        unsafe {
            block.cast::<u8>().write_bytes(0x7Au8, 16);
        }

        // Grow the same block > 100x (16 B -> 2048 B = 128x!) across 8 page commits!
        let mut cur_layout = l16;
        for target_size in [32usize, 64, 128, 256, 512, 1024, 1600, 2048] {
            let next_layout = Layout::from_size_align(target_size, 16).expect("valid");
            #[expect(unsafe_code, reason = "testing zero-copy in-place grow_zeroed across page commits")]
            // SAFETY: `block` is the live top block with `cur_layout`.
            let grown = unsafe { vstack.grow_zeroed(block.cast::<u8>(), cur_layout, next_layout) }
                .expect("in-place virtual growth succeeds");
            assert_eq!(
                grown.cast::<u8>().addr(),
                ptr_before,
                "virtual stack MUST NEVER move pointer on growth to {target_size}B"
            );
            block = grown;
            cur_layout = next_layout;
        }
        assert_eq!(vstack.committed_pages(), 8, "2048B / 256B = exactly 8 pages committed");
        assert_eq!(
            vstack.driver().commit_calls(),
            5,
            "demand-commit must fire strictly on page-boundary crossings (16->256, 512, 1024, 1600->1792, 2048)"
        );

        // Verify original 16 bytes are intact and grown zeroed tail is all zeros.
        #[expect(unsafe_code, reason = "verifying intact prefix and zeroed grown tail bytes")]
        // SAFETY: `block` is committed and live for 2048 bytes.
        let slice = unsafe { core::slice::from_raw_parts(block.cast::<u8>().as_ptr(), 2048) };
        assert!(slice[..16].iter().all(|&b| b == 0x7A));
        assert!(slice[16..].iter().all(|&b| b == 0));

        // Take a mark after 2048 B (8 pages), allocate 4 KiB more (16 more pages -> 24 pages total),
        // then rewind + decommit_tail and verify pages drop back to 8!
        let mark = vstack.mark();
        assert_eq!(mark.offset(), 2048);
        let burst = vstack.alloc_slice_copy(&[0xBCu8; 4096]).expect("4 KiB burst fits in 8 KiB cap");
        assert_eq!(burst.len(), 4096);
        assert_eq!(vstack.committed_pages(), 24);

        // Push past the 8 KiB simulated physical commit limit -> clean OOM refusal!
        let used_before_oom = vstack.used_bytes();
        assert!(
            vstack.alloc_slice_copy(&[0u8; 4096]).is_err(),
            "alloc past physical commit_limit must fail cleanly with AllocError"
        );
        assert_eq!(vstack.used_bytes(), used_before_oom, "failed alloc must not advance cursor");

        // Rewind to `mark` (2048 B) and decommit the 4 KiB tail back to the driver!
        vstack.rewind(mark).expect("valid mark");
        assert_eq!(vstack.used_bytes(), 2048);
        assert_eq!(
            vstack.rewind(super::VirtualMark { offset: 4096 }),
            Err(VirtualMemError::InvalidMark { mark: 4096, used: 2048 }),
            "mark past current cursor must be refused"
        );

        let decommitted = vstack.decommit_tail().expect("decommit_tail succeeds");
        assert_eq!(decommitted, 4096);
        assert_eq!(vstack.committed_pages(), 8, "committed pages dropped back to mark");
        assert_eq!(vstack.driver().decommit_calls(), 1);
        assert_eq!(vstack.driver().decommitted_bytes_total(), 4096);

        // Prefix `[0, 2048)` survived `rewind` + `decommit_tail` completely intact!
        #[expect(unsafe_code, reason = "verifying prefix survived rewind and decommit_tail")]
        // SAFETY: `[0, 2048)` remains committed and live after `decommit_tail`.
        let survived = unsafe { core::slice::from_raw_parts(vstack.driver().base().as_ptr(), 2048) };
        assert!(survived[..16].iter().all(|&b| b == 0x7A));
        assert!(survived[16..].iter().all(|&b| b == 0));

        // Verify VA reservation exhaustion boundary with no separate physical cap.
        let mut tiny_va = AlignedBuf::<1024>::uninit();
        let tiny_driver =
            SimVirtualDriver::from_slice(tiny_va.as_mut_slice(), SimVirtualConfig::new(256))
                .expect("valid tiny sim");
        let tiny_stack = VirtualStackAlloc::with_driver(tiny_driver);
        assert!(tiny_stack.alloc_slice_copy(&[1u8; 1024]).is_ok());
        assert!(
            tiny_stack.alloc_copy(2u8).is_err(),
            "VA reservation boundary must refuse cleanly"
        );
        assert_eq!(tiny_stack.used_bytes(), 1024);
    }

    #[test]
    fn virtual_stack_os_driver_smoke_and_branded_frame_vec() {
        let mut vstack =
            VirtualStackAlloc::reserve(1 << 20, Tag::Other).expect("1 MiB OS VA reserve");
        assert!(vstack.reserve_cap() >= (1 << 20));
        assert_eq!(vstack.committed_bytes(), 0, "fresh OS reservation commits 0 pages");

        // Branded `FrameVec` works directly over `VirtualStackAlloc::arena()`.
        {
            let arena = vstack.arena();
            let mut items = FrameVec::<u64>::new();
            for i in 0u64..128 {
                items.push(&arena, i * 3);
            }
            assert_eq!(items.len(), 128);
            assert_eq!(items[127], 381);
        }
        assert!(vstack.committed_bytes() > 0, "allocating commits OS pages on demand");

        vstack.reset();
        let freed = vstack.decommit_tail().expect("OS decommit_tail succeeds");
        assert!(freed > 0, "decommit_tail must return committed pages to OS");
        assert_eq!(vstack.committed_bytes(), 0);
    }
}
