//! Hardware-floor branded unmanaged vectors: [`FrameVec`] (bump/frame arena) and
//! [`UnmanagedVec`] (linear heap-backed vector for [`DropWith`]).
//!
//! Both containers store **no allocator** and parameterize their length/capacity width by the
//! sealed [`LenIdx`] trait (`I = u32` default, `u16` for [`SmallFrameVec`]/[`SmallUnmanagedVec`],
//! `usize` for [`LargeFrameVec`]/[`LargeUnmanagedVec`]):
//!
//! | alias | `I` | size (64-bit) | `Option<Self>` | max elements |
//! |---|---|---|---|---|
//! | [`FrameVec`] / [`UnmanagedVec`] | `u32` | **16 B** (align 8) | **16 B** | `u32::MAX` |
//! | [`SmallFrameVec`] / [`SmallUnmanagedVec`] | `u16` | **12 B** (align 4) | **12 B** | `u16::MAX` |
//! | [`LargeFrameVec`] / [`LargeUnmanagedVec`] | `usize` | **24 B** (align 8) | **24 B** | `isize::MAX / size_of::<T>()` |
//!
//! Overflow past `I::MAX` is always refused explicitly with [`AllocFailure::CapacityOverflow`],
//! never silently truncated.

use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    iter::FusedIterator,
    marker::PhantomData,
    mem::{DropGuard, ManuallyDrop, MaybeUninit, size_of},
    ops::{Bound, Deref, DerefMut, Index, IndexMut, RangeBounds},
    ptr::{self, NonNull},
    slice::{self, SliceIndex},
};

use crate::{
    brand::{Brand, BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    spec::CloneSlice,
    vec::Refused,
};

mod private {
    pub trait Sealed {}
}

/// 4-byte-aligned non-null pointer used by `I = u16` ([`SmallFrameVec`], [`SmallUnmanagedVec`]).
///
/// Storing `NonNull<T>` at 4-byte alignment eliminates the 4 bytes of tail padding after two
/// `u16` fields, keeping `SmallFrameVec<'id, T>` at **12 bytes** so `(u32, SmallFrameVec<'id, T>)`
/// packs into **16 bytes** total while preserving pointer provenance and the `NonNull` niche.
#[repr(C, packed(4))]
pub struct Align4NonNull<T>(NonNull<T>);

impl<T> Copy for Align4NonNull<T> {}
impl<T> Clone for Align4NonNull<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> private::Sealed for NonNull<T> {}
impl<T> private::Sealed for Align4NonNull<T> {}

/// Sealed pointer storage paired with a [`LenIdx`].
pub trait PtrRepr<T>: Copy + private::Sealed {
    /// Dangling aligned non-null pointer for empty / ZST buffers.
    const DANGLING: Self;

    fn from_non_null(ptr: NonNull<T>) -> Self;
    fn into_non_null(self) -> NonNull<T>;
}

impl<T> PtrRepr<T> for NonNull<T> {
    const DANGLING: Self = NonNull::dangling();

    #[inline(always)]
    fn from_non_null(ptr: NonNull<T>) -> Self {
        ptr
    }

    #[inline(always)]
    fn into_non_null(self) -> NonNull<T> {
        self
    }
}

impl<T> PtrRepr<T> for Align4NonNull<T> {
    const DANGLING: Self = Align4NonNull(NonNull::dangling());

    #[inline(always)]
    fn from_non_null(ptr: NonNull<T>) -> Self {
        Align4NonNull(ptr)
    }

    #[inline(always)]
    fn into_non_null(self) -> NonNull<T> {
        self.0
    }
}

/// Sealed length/capacity index width for [`FrameVec`] and [`UnmanagedVec`].
///
/// Implemented for [`u16`], [`u32`] (default), and [`usize`].
pub trait LenIdx: Copy + Eq + Ord + private::Sealed {
    /// Pointer representation matched to this index width's alignment.
    type Ptr<T>: PtrRepr<T>;
    /// Zero (`0`).
    const ZERO: Self;
    /// Maximum representable element count.
    const MAX: Self;
    /// Maximum representable element count as `usize`.
    const MAX_USIZE: usize;

    fn to_usize(self) -> usize;
    fn from_usize(value: usize) -> Option<Self>;
}

impl private::Sealed for u16 {}
impl LenIdx for u16 {
    type Ptr<T> = Align4NonNull<T>;
    const ZERO: Self = 0;
    const MAX: Self = u16::MAX;
    const MAX_USIZE: usize = u16::MAX as usize;

    #[inline(always)]
    fn to_usize(self) -> usize {
        self as usize
    }

    #[inline(always)]
    fn from_usize(value: usize) -> Option<Self> {
        u16::try_from(value).ok()
    }
}

impl private::Sealed for u32 {}
impl LenIdx for u32 {
    type Ptr<T> = NonNull<T>;
    const ZERO: Self = 0;
    const MAX: Self = u32::MAX;
    const MAX_USIZE: usize = u32::MAX as usize;

    #[inline(always)]
    fn to_usize(self) -> usize {
        self as usize
    }

    #[inline(always)]
    fn from_usize(value: usize) -> Option<Self> {
        u32::try_from(value).ok()
    }
}

impl private::Sealed for usize {}
impl LenIdx for usize {
    type Ptr<T> = NonNull<T>;
    const ZERO: Self = 0;
    const MAX: Self = usize::MAX;
    const MAX_USIZE: usize = usize::MAX;

    #[inline(always)]
    fn to_usize(self) -> usize {
        self
    }

    #[inline(always)]
    fn from_usize(value: usize) -> Option<Self> {
        Some(value)
    }
}

#[inline(always)]
const fn is_zst<T>() -> bool {
    size_of::<T>() == 0
}

/// Minimum non-zero initial capacity (matches [`RawBuf`](crate::RawBuf) / `std`).
#[inline(always)]
const fn min_non_zero_cap<T>() -> usize {
    if size_of::<T>() == 1 {
        8
    } else if size_of::<T>() <= 1024 {
        4
    } else {
        1
    }
}

/// Shared raw storage (`ptr`, `len`, `cap`) for [`FrameVec`] and [`UnmanagedVec`].
///
/// Has **no `Drop` impl** so [`UnmanagedVec`] stays purely `#[blaze::linear]` with zero drop glue,
/// while `_owns: PhantomData<T>` declares ownership of `T` for dropck on [`FrameVec`].
///
/// # Invariants
///
/// - For zero-sized `T`: `cap == I::MAX`, `ptr` is dangling and aligned, and nothing is ever
///   allocated. Evidence: [`tests::frame_vec_zst_and_small_index_overflow`].
/// - For non-ZST `T` with `cap == 0`: `len == 0`, `ptr` is dangling and aligned, and nothing is
///   allocated. Evidence: [`tests::layout_sizes_and_niches`].
/// - Otherwise `ptr` points to a block allocated by the matching branded allocator/arena for
///   `Layout::array::<T>(cap.to_usize())`, `len <= cap`, and slots `0..len` hold initialized `T`s.
///   Evidence: [`tests::unmanaged_vec_every_failure_preserves_contents_and_zero_leaks`].
pub(crate) struct RawParts<T, I: LenIdx> {
    pub(crate) ptr: I::Ptr<T>,
    pub(crate) len: I,
    pub(crate) cap: I,
    pub(crate) _owns: PhantomData<T>,
}

impl<T, I: LenIdx> RawParts<T, I> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            ptr: I::Ptr::<T>::DANGLING,
            len: I::ZERO,
            cap: if is_zst::<T>() { I::MAX } else { I::ZERO },
            _owns: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn ptr_non_null(&self) -> NonNull<T> {
        self.ptr.into_non_null()
    }

    #[inline(always)]
    pub(crate) fn as_ptr(&self) -> *const T {
        self.ptr_non_null().as_ptr()
    }

    #[inline(always)]
    pub(crate) fn as_mut_ptr(&mut self) -> *mut T {
        self.ptr_non_null().as_ptr()
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.len.to_usize()
    }

    #[inline(always)]
    pub(crate) fn capacity(&self) -> usize {
        self.cap.to_usize()
    }

    #[inline(always)]
    pub(crate) fn needs_to_grow(&self, additional: usize) -> bool {
        additional > self.capacity().wrapping_sub(self.len())
    }

    /// Layout of the currently allocated block, if any.
    #[inline]
    pub(crate) fn current_layout(&self) -> Option<Layout> {
        let cap = self.capacity();
        if is_zst::<T>() || cap == 0 {
            return None;
        }
        // SAFETY: `cap` elements of `T` were allocated by this type, so `Layout::array::<T>(cap)`
        // already succeeded without overflow.
        Some(unsafe { Layout::array::<T>(cap).unwrap_unchecked() })
    }

    /// Computes `(new_cap, new_layout)` for amortized (`exact == false`) or exact growth.
    pub(crate) fn plan_grow(&self, additional: usize, exact: bool) -> Result<(I, Layout), AllocFailure> {
        let len = self.len();
        let overflow = AllocFailure::CapacityOverflow { what: type_name::<T>(), len, additional };
        let Some(required) = len.checked_add(additional) else {
            return Err(overflow);
        };
        if required > I::MAX_USIZE {
            return Err(overflow);
        }
        // ZSTs have `cap == I::MAX`; reaching `plan_grow` means `required > I::MAX_USIZE`, already
        // returned above.
        debug_assert!(!is_zst::<T>() && required > self.capacity());

        let target = if exact {
            required
        } else {
            let doubled = self.capacity().saturating_mul(2).min(I::MAX_USIZE);
            required.max(doubled).max(min_non_zero_cap::<T>()).min(I::MAX_USIZE)
        };
        let layout = match Layout::array::<T>(target) {
            Ok(layout) => layout,
            Err(_) if !exact && target > required => {
                // Doubling exceeded `isize::MAX` bytes; fall back to `required` before refusing.
                let Ok(layout) = Layout::array::<T>(required) else {
                    return Err(overflow);
                };
                let target_idx = I::from_usize(required).ok_or(overflow)?;
                return Ok((target_idx, layout));
            }
            Err(_) => return Err(overflow),
        };
        let target_idx = I::from_usize(target).ok_or(overflow)?;
        Ok((target_idx, layout))
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[T] {
        // SAFETY: slots `0..self.len()` hold initialized `T` values (invariant), and `self.ptr` is
        // non-null and properly aligned for `T` even when empty or ZST.
        unsafe { slice::from_raw_parts(self.as_ptr(), self.len()) }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: as `as_slice`, with exclusive `&mut self` access.
        unsafe { slice::from_raw_parts_mut(self.as_mut_ptr(), self.len()) }
    }

    /// Writes `value` into the next slot assuming `self.len() < self.capacity()`.
    ///
    /// # Safety
    ///
    /// `self.len() < self.capacity()`, so `self.len() + 1` fits in `I` and slot `self.len()` is
    /// within the allocated block (or `T` is zero-sized).
    #[inline]
    pub(crate) unsafe fn push_unchecked(&mut self, value: T) {
        let len = self.len();
        debug_assert!(len < self.capacity());
        // SAFETY: caller guarantees `len < capacity`, so `ptr.add(len)` is valid for writes.
        unsafe { self.as_mut_ptr().add(len).write(value) };
        // SAFETY: `len < capacity <= I::MAX_USIZE`, so `len + 1 <= I::MAX_USIZE`.
        self.len = unsafe { I::from_usize(len + 1).unwrap_unchecked() };
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        let len = self.len();
        if len == 0 {
            return None;
        }
        let new_len = len - 1;
        // SAFETY: `new_len < len <= I::MAX_USIZE`, so `new_len` fits in `I`.
        self.len = unsafe { I::from_usize(new_len).unwrap_unchecked() };
        // SAFETY: slot `new_len` held an initialized `T` and is now outside `0..self.len`.
        Some(unsafe { self.as_ptr().add(new_len).read() })
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        let cur = self.len();
        if len >= cur {
            return;
        }
        // SAFETY: `len < cur <= I::MAX_USIZE`, so `len` fits in `I`.
        self.len = unsafe { I::from_usize(len).unwrap_unchecked() };
        let drop_count = cur - len;
        if core::mem::needs_drop::<T>() {
            // SAFETY: slots `len..cur` hold initialized `T` values; updating `self.len` first
            // ensures an unwinding destructor cannot observe or double-drop them.
            unsafe {
                let tail = self.as_mut_ptr().add(len);
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(tail, drop_count));
            }
        }
    }

    #[inline]
    pub(crate) fn remove_swap(&mut self, index: usize) -> T {
        let len = self.len();
        assert!(index < len, "remove_swap index (is {index}) should be < len (is {len})");
        let last = len - 1;
        let ptr = self.as_mut_ptr();
        // SAFETY: `index < len`, so `ptr.add(index)` holds an initialized `T`.
        let value = unsafe { ptr.add(index).read() };
        if index != last {
            // SAFETY: `index != last` and both are `< len`, so slots are distinct and valid;
            // `ptr.add(last)` moves bitwise into the vacated `index` slot.
            unsafe { ptr::copy_nonoverlapping(ptr.add(last), ptr.add(index), 1) };
        }
        // SAFETY: `last < len <= I::MAX_USIZE`, so `last` fits in `I`.
        self.len = unsafe { I::from_usize(last).unwrap_unchecked() };
        value
    }

    #[track_caller]
    #[inline]
    pub(crate) fn remove_shift(&mut self, index: usize) -> T {
        let len = self.len();
        assert!(index < len, "removal index (is {index}) should be < len (is {len})");
        let base = self.as_mut_ptr();
        // SAFETY: `index < len`, so the slot holds an initialized value read once; slots
        // `index + 1..len` shift one left (overlapping copy) and `len` decrements by one.
        unsafe {
            let at = base.add(index);
            let value = at.read();
            ptr::copy(at.add(1), at, len - index - 1);
            self.len = I::from_usize(len - 1).unwrap_unchecked();
            value
        }
    }

    /// Grows the backing block in `alloc` to accommodate at least `additional` more elements.
    ///
    /// # Safety
    ///
    /// If `self.current_layout()` is `Some(old)`, `self.ptr` must be a live block allocated by
    /// `alloc` with `old`.
    #[cold]
    #[inline(never)]
    pub(crate) unsafe fn try_grow_in<A: Allocator>(
        &mut self,
        alloc: &A,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        let (new_cap, new_layout) = self.plan_grow(additional, exact)?;
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout: new_layout };
        let block = match self.current_layout() {
            None => alloc.allocate(new_layout),
            Some(old) => {
                // SAFETY: caller guarantees `ptr` is a live block allocated by `alloc` with `old`,
                // and `new_layout` has strictly larger size with identical alignment.
                unsafe { alloc.grow(self.ptr_non_null().cast(), old, new_layout) }
            }
        }
        .map_err(|_| refused)?;
        self.ptr = I::Ptr::<T>::from_non_null(block.cast());
        self.cap = new_cap;
        Ok(())
    }

    /// Drops initialized elements in place without deallocating the backing block (for O(1)
    /// bulk-reclaimed bump arenas). Compiles to 0 instructions when `!needs_drop::<T>()`.
    #[inline]
    pub(crate) fn drop_elements_only(mut self) {
        let ptr = self.ptr_non_null();
        let len = self.len();
        self.len = I::ZERO;
        self.cap = if is_zst::<T>() { I::MAX } else { I::ZERO };
        self.ptr = I::Ptr::<T>::DANGLING;
        if len > 0 && core::mem::needs_drop::<T>() {
            // SAFETY: slots `0..len` hold initialized `T` values owned by `self`.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr.as_ptr(), len)) };
        }
    }

    /// Drops all initialized elements and frees the backing block in `alloc`, even if an element's
    /// destructor unwinds.
    ///
    /// # Safety
    ///
    /// If `self.current_layout()` is `Some(layout)`, `self.ptr` must be a live block allocated by
    /// `alloc` with `layout`, freed at most once.
    pub(crate) unsafe fn free_in<A: Allocator>(mut self, alloc: &A) {
        let ptr = self.ptr_non_null();
        let len = self.len();
        let layout = self.current_layout();
        self.len = I::ZERO;
        self.cap = if is_zst::<T>() { I::MAX } else { I::ZERO };
        self.ptr = I::Ptr::<T>::DANGLING;

        // Free the backing block via DropGuard so a panic in an element's `Drop` never leaks it.
        let _dealloc = DropGuard::new(layout, |layout| {
            if let Some(layout) = layout {
                // SAFETY: caller guarantees `ptr` was allocated by `alloc` with `layout`, and
                // `self` is consumed so this block is freed at most once.
                unsafe { alloc.deallocate(ptr.cast(), layout) };
            }
        });

        if len > 0 && core::mem::needs_drop::<T>() {
            // SAFETY: slots `0..len` hold initialized `T` values owned by `self`.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr.as_ptr(), len)) };
        }
    }

    /// Appends clones of `other`, assuming `other.len() <= self.capacity() - self.len()`.
    ///
    /// # Safety
    ///
    /// The caller has already ensured `self.capacity() - self.len() >= other.len()`, and
    /// `other` does not overlap the slots past `self.len()` (it may be the vector's own live
    /// slots: `extend_from_within`).
    pub(crate) unsafe fn extend_from_slice_unchecked(&mut self, other: &[T])
    where
        T: Clone,
    {
        if other.is_empty() {
            return;
        }
        let mut count = self.len();
        let dst = self.as_mut_ptr();
        let len_slot = &mut self.len;
        // Commit however many clones landed even if `T::clone` panics mid-slice.
        let mut guard = DropGuard::new(&mut count, |c| {
            // SAFETY: `*c <= initial_len + other.len() <= capacity <= I::MAX_USIZE`.
            *len_slot = unsafe { I::from_usize(*c).unwrap_unchecked() };
        });
        // SAFETY: caller reserved at least `other.len()` slots past `count`, and `other` does
        // not overlap them (the caller's contract; `&mut self` borrows the parts, not the block).
        unsafe { T::clone_to(other, dst, &mut guard) };
    }

    /// Appends `more` copies of `value` (`more - 1` clones, then `value` itself), committing the
    /// length of what landed even if a clone panics. `more == 0` drops `value`.
    ///
    /// # Safety
    ///
    /// `self.capacity() - self.len() >= more`, so slots `self.len()..self.len() + more` are
    /// within the allocated block (or `T` is zero-sized) and `self.len() + more <= I::MAX_USIZE`.
    pub(crate) unsafe fn extend_elem_unchecked(&mut self, value: T, more: usize)
    where
        T: Clone,
    {
        if more == 0 {
            return;
        }
        let start = self.len();
        let mut written = start;
        let dst = self.as_mut_ptr();
        let len_slot = &mut self.len;
        let mut guard = DropGuard::new(&mut written, |w| {
            // SAFETY: `*w <= start + more <= capacity <= I::MAX_USIZE`.
            *len_slot = unsafe { I::from_usize(*w).unwrap_unchecked() };
        });
        for _ in 0..(more - 1) {
            let cloned = value.clone();
            // SAFETY: `*guard < start + more - 1 < capacity`, so slot `*guard` is within the
            // allocation and holds no value.
            unsafe { dst.add(**guard).write(cloned) };
            **guard += 1;
        }
        // Move the original `value` into the final slot without an extra clone.
        // SAFETY: `*guard == start + more - 1 < capacity`.
        unsafe { dst.add(**guard).write(value) };
        **guard += 1;
    }
}

/// Branded unmanaged bump-arena vector (`16` bytes default, `12` bytes for `I = u16`, `24` bytes
/// for `I = usize`).
///
/// Allocates from a [`BrandedBump<'id, A>`] arena whose backing storage is reclaimed in O(1) on
/// reset or drop. Growth allocates a fresh slice and copies elements without deallocating the old
/// bump slice. Dropping a `FrameVec` runs element destructors only (elided for non-`Drop` types)
/// and performs **zero `deallocate` calls**.
///
/// The width `I` is named by the three aliases, which are how code writes the type:
/// [`FrameVec`] (`u32`), [`SmallFrameVec`] (`u16`) and [`LargeFrameVec`] (`usize`);
/// `FrameVecIdx` itself is for code generic over the width. The width is NOT a defaulted
/// parameter: a default does not drive inference in a value path, so `FrameVec::new()` on a
/// struct with `I = u32` left `I` unknown wherever the binding's type was not written. Through
/// an alias the path fixes it (`FrameVec::new()` is `FrameVecIdx::<'_, _, u32>::new()`), and
/// the constructors stay one generic impl.
pub struct FrameVecIdx<'id, T, I: LenIdx> {
    raw: RawParts<T, I>,
    _brand: PhantomData<Brand<'id>>,
}

/// 16-byte bump-arena vector (`u32` len/cap, up to `u32::MAX` elements): the default width.
pub type FrameVec<'id, T> = FrameVecIdx<'id, T, u32>;

/// 12-byte (align 4) bump-arena vector (`u16` len/cap, up to `65,535` elements).
///
/// Packs with a `u32` tag into **16 bytes total**: `size_of::<(u32, SmallFrameVec<'_, T>)>() == 16`.
pub type SmallFrameVec<'id, T> = FrameVecIdx<'id, T, u16>;

/// 24-byte bump-arena vector (`usize` len/cap) for rare > 4 GiB buffers.
pub type LargeFrameVec<'id, T> = FrameVecIdx<'id, T, usize>;

// SAFETY: `FrameVec` uniquely owns its initialized `T` elements (`T: Send`) and holds no allocator
// reference; its `Drop` only drops `T` elements.
unsafe impl<T: Send, I: LenIdx> Send for FrameVecIdx<'_, T, I> {}
// SAFETY: a shared `&FrameVec` exposes only `&[T]` (`T: Sync`).
unsafe impl<T: Sync, I: LenIdx> Sync for FrameVecIdx<'_, T, I> {}

impl<'id, T, I: LenIdx> FrameVecIdx<'id, T, I> {
    /// Creates an empty `FrameVec` with zero allocations (needs no arena handle).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawParts::new(), _brand: PhantomData }
    }

    /// Creates an empty `FrameVec` with room for at least `capacity` elements in `arena`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'id, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        let mut vec = Self::new();
        vec.try_reserve_exact(arena, capacity)?;
        Ok(vec)
    }

    /// Creates an empty `FrameVec` with room for at least `capacity` elements; panics with
    /// [`AllocFailure`], naming the arena, on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'id, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(arena, capacity) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Creates a `FrameVec` containing `n` clones of `value` in `arena`.
    pub fn try_from_elem_in<A: Allocator>(
        arena: &BrandedBump<'id, A>,
        value: T,
        n: usize,
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let mut vec = Self::try_with_capacity_in(arena, n)?;
        // SAFETY: `vec` is empty and has capacity >= `n`.
        unsafe { vec.raw.extend_elem_unchecked(value, n) };
        Ok(vec)
    }

    /// Creates a `FrameVec` containing `n` clones of `value` in `arena`; panics with
    /// [`AllocFailure`], naming the arena, on overflow or OOM.
    #[track_caller]
    pub fn from_elem_in<A: Allocator>(
        arena: &BrandedBump<'id, A>,
        value: T,
        n: usize,
    ) -> Self
    where
        T: Clone,
    {
        match Self::try_from_elem_in(arena, value, n) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    /// Length in the native index width `I`.
    #[inline]
    pub fn len_idx(&self) -> I {
        self.raw.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.raw.len == I::ZERO
    }

    /// Capacity in elements (`I::MAX` for zero-sized `T`).
    #[inline]
    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    /// Capacity in the native index width `I`.
    #[inline]
    pub fn cap_idx(&self) -> I {
        self.raw.cap
    }

    #[inline]
    pub fn as_ptr(&self) -> *const T {
        self.raw.as_ptr()
    }

    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T {
        self.raw.as_mut_ptr()
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.raw.as_slice()
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.raw.as_mut_slice()
    }

    /// Reserves room for at least `additional` more elements in `arena` (amortized doubling).
    ///
    /// Bump-arena growth allocates a new larger slice, copies existing elements, and updates
    /// `ptr`/`cap` without calling `deallocate` on the old slice.
    #[inline]
    pub fn try_reserve<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(arena, additional, false)
    }

    /// [`FrameVec::try_reserve`], panicking with [`AllocFailure`], naming the arena, on overflow
    /// or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// Reserves room for at least `additional` more elements without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(arena, additional, true)
    }

    /// [`FrameVec::try_reserve_exact`], panicking with [`AllocFailure`], naming the arena, on
    /// overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
    ) {
        if let Err(failure) = self.try_reserve_exact(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    #[cold]
    #[inline(never)]
    fn try_grow_cold<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        let (new_cap, new_layout) = self.raw.plan_grow(additional, exact)?;
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout: new_layout };
        // The newest block of the arena grows where it lies: the bytes stay, nothing is copied
        // and no old block is left behind (`Arena`'s point 1).
        if let Some(old) = self.raw.current_layout() {
            // SAFETY: `ptr` is this vector's block of `old` (`current_layout` is `Some` only for
            // a sized `T` with `cap > 0`, so `old.size() > 0`), from an arena live for `'id`
            // (the brand), owned by `&mut self`; `new_layout` is `Layout::array::<T>` too, so the
            // same alignment, and of more elements, so no smaller.
            let grown = unsafe { arena.try_extend_top(self.raw.ptr_non_null().cast(), old, new_layout) };
            if let Some(block) = grown.map_err(|_| refused)? {
                // The first `old.size()` bytes are the old block's (`try_extend_top`), so slots
                // `0..len` still hold the values; the arena's pointer is the one used from here.
                self.raw.ptr = I::Ptr::<T>::from_non_null(block.cast());
                self.raw.cap = new_cap;
                return Ok(());
            }
        }
        // Allocate a fresh slice from the bump arena; never call `deallocate` on the old slice.
        let block = arena.inner().allocate(new_layout).map_err(|_| refused)?;
        let new_ptr: NonNull<T> = block.cast();
        let len = self.raw.len();
        if len > 0 {
            // SAFETY: `self.raw.as_ptr()` holds `len` initialized `T`s; `new_ptr` is a freshly
            // allocated non-overlapping block with room for `new_cap >= len` elements.
            unsafe { ptr::copy_nonoverlapping(self.raw.as_ptr(), new_ptr.as_ptr(), len) };
        }
        self.raw.ptr = I::Ptr::<T>::from_non_null(new_ptr);
        self.raw.cap = new_cap;
        Ok(())
    }

    /// Appends `value`, returning `Err(Refused { value, why })` if growing fails.
    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        value: T,
    ) -> Result<(), Refused<T>> {
        if self.raw.len == self.raw.cap {
            if let Err(why) = self.try_grow_cold(arena, 1, false) {
                return Err(Refused { value, why });
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap` now holds.
        unsafe { self.raw.push_unchecked(value) };
        Ok(())
    }

    /// Appends `value`; panics with [`AllocFailure`], naming the arena, on overflow or OOM.
    #[blaze::cost(amortized O(1))]
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, value: T) {
        if self.raw.len == self.raw.cap {
            if let Err(failure) = self.try_grow_cold(arena, 1, false) {
                fail_in(failure, arena.inner());
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap` now holds.
        unsafe { self.raw.push_unchecked(value) };
    }

    /// Appends clones of `other` into `self`.
    pub fn try_extend_from_slice<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        other: &[T],
    ) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        self.try_reserve(arena, other.len())?;
        // SAFETY: `try_reserve` ensured room for at least `other.len()` additional elements.
        unsafe { self.raw.extend_from_slice_unchecked(other) };
        Ok(())
    }

    /// Appends clones of `other` into `self`; panics with [`AllocFailure`], naming the arena, on
    /// overflow or OOM.
    #[track_caller]
    pub fn extend_from_slice<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        other: &[T],
    ) where
        T: Clone,
    {
        if let Err(failure) = self.try_extend_from_slice(arena, other) {
            fail_in(failure, arena.inner());
        }
    }

    /// Removes and returns the last element, or `None` if empty.
    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.raw.pop()
    }

    /// Drops all elements, resetting `len` to 0 while retaining arena capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.raw.truncate(0);
    }

    /// Shortens the vector to `len`, dropping excess elements in place.
    #[inline]
    pub fn truncate(&mut self, len: usize) {
        self.raw.truncate(len);
    }

    /// Removes the element at `index` in O(1) by swapping in the last element.
    #[inline]
    #[track_caller]
    pub fn remove_swap(&mut self, index: usize) -> T {
        self.raw.remove_swap(index)
    }
}

impl<'id, T, I: LenIdx> Default for FrameVecIdx<'id, T, I> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// SAFETY (`may_dangle` on `T` only): `Drop` drops only the owned `T` elements (which
// `RawParts::_owns: PhantomData<T>` reports to dropck) and reads nothing a `T` borrows. NOT on
// `'id`: the elements sit in the arena borrowed for `'id`, and dropping them reads that memory,
// so `'id` must be live at the drop (else a vector declared before its frame would drop its
// elements out of freed blocks: `Arena`'s point 4).
unsafe impl<'id, #[may_dangle] T, I: LenIdx> Drop for FrameVecIdx<'id, T, I> {
    #[inline]
    fn drop(&mut self) {
        let len = self.raw.len();
        if len > 0 && core::mem::needs_drop::<T>() {
            self.raw.len = I::ZERO;
            // SAFETY: slots `0..len` hold initialized `T` values; zeroing `self.raw.len` first
            // prevents double-drop on unwind. Zero `deallocate` call: the bump arena reclaims the
            // backing slice wholesale.
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(self.raw.as_mut_ptr(), len));
            }
        }
    }
}

impl<T, I: LenIdx> Deref for FrameVecIdx<'_, T, I> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> DerefMut for FrameVecIdx<'_, T, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> AsRef<[T]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> AsMut<[T]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> Borrow<[T]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> BorrowMut<[T]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> Index<Idx> for FrameVecIdx<'_, T, I> {
    type Output = Idx::Output;

    #[inline]
    fn index(&self, index: Idx) -> &Self::Output {
        Index::index(self.as_slice(), index)
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> IndexMut<Idx> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn index_mut(&mut self, index: Idx) -> &mut Self::Output {
        IndexMut::index_mut(self.as_mut_slice(), index)
    }
}

impl<'a, T, I: LenIdx> IntoIterator for &'a FrameVecIdx<'_, T, I> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<'a, T, I: LenIdx> IntoIterator for &'a mut FrameVecIdx<'_, T, I> {
    type Item = &'a mut T;
    type IntoIter = slice::IterMut<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl<T: fmt::Debug, I: LenIdx> fmt::Debug for FrameVecIdx<'_, T, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq<U>, U, I: LenIdx, J: LenIdx> PartialEq<FrameVecIdx<'_, U, J>>
    for FrameVecIdx<'_, T, I>
{
    #[inline]
    fn eq(&self, other: &FrameVecIdx<'_, U, J>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<[U]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<&[U]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn eq(&self, other: &&[U]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq<U>, U, I: LenIdx, const N: usize> PartialEq<[U; N]> for FrameVecIdx<'_, T, I> {
    #[inline]
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq, I: LenIdx> Eq for FrameVecIdx<'_, T, I> {}

impl<T: PartialOrd, I: LenIdx> PartialOrd for FrameVecIdx<'_, T, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        PartialOrd::partial_cmp(self.as_slice(), other.as_slice())
    }
}

impl<T: Ord, I: LenIdx> Ord for FrameVecIdx<'_, T, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        Ord::cmp(self.as_slice(), other.as_slice())
    }
}

impl<T: Hash, I: LenIdx> Hash for FrameVecIdx<'_, T, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// Branded, linear, heap-backed unmanaged vector (`16` bytes default, `12` bytes for `I = u16`,
/// `24` bytes for `I = usize`).
///
/// Stores **no allocator** and has **no `Drop` impl**: it must be explicitly consumed via
/// [`UnmanagedVec::free`] or [`DropWith::drop_with`] with the matching `&BrandedAlloc<'id, A>`.
/// Under blaze's linear-type checker (`docs/plan/design/drop-with.md`), teardown is inserted
/// automatically whenever a single live `&BrandedAlloc<'id, A>` binding is in scope.
///
/// The width `I` is named by the aliases, as [`FrameVecIdx`]'s: [`UnmanagedVec`] (`u32`),
/// [`SmallUnmanagedVec`] (`u16`), [`LargeUnmanagedVec`] (`usize`).
#[blaze::linear]
pub struct UnmanagedVecIdx<'id, T, I: LenIdx> {
    raw: RawParts<T, I>,
    _brand: PhantomData<Brand<'id>>,
}

/// 16-byte linear unmanaged vector (`u32` len/cap): the default width.
pub type UnmanagedVec<'id, T> = UnmanagedVecIdx<'id, T, u32>;

/// 12-byte (align 4) linear unmanaged vector (`u16` len/cap, up to `65,535` elements).
///
/// Packs with a `u32` tag into **16 bytes total**:
/// `size_of::<(u32, SmallUnmanagedVec<'_, T>)>() == 16`.
pub type SmallUnmanagedVec<'id, T> = UnmanagedVecIdx<'id, T, u16>;

/// 24-byte linear unmanaged vector (`usize` len/cap) for rare > 4 GiB buffers.
pub type LargeUnmanagedVec<'id, T> = UnmanagedVecIdx<'id, T, usize>;

// SAFETY: `UnmanagedVec` uniquely owns its initialized `T` elements (`T: Send`) and backing
// buffer; any subsequent allocation or free still requires `&BrandedAlloc<'id, A>` for `'id`.
unsafe impl<T: Send, I: LenIdx> Send for UnmanagedVecIdx<'_, T, I> {}
// SAFETY: a shared `&UnmanagedVec` exposes only `&[T]` (`T: Sync`).
unsafe impl<T: Sync, I: LenIdx> Sync for UnmanagedVecIdx<'_, T, I> {}

impl<'id, T, I: LenIdx> UnmanagedVecIdx<'id, T, I> {
    /// Creates an empty `UnmanagedVec` with zero allocations (needs no allocator handle).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawParts::new(), _brand: PhantomData }
    }

    /// Creates an empty `UnmanagedVec` with room for at least `capacity` elements in `alloc`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        let mut vec = Self::new();
        match vec.try_reserve_exact(alloc, capacity) {
            Ok(()) => Ok(vec),
            Err(failure) => {
                // The vector is linear: ended through its one end (`free`, which frees nothing
                // of an empty one) before the refusal is returned.
                vec.free(alloc);
                Err(failure)
            }
        }
    }

    /// Creates an empty `UnmanagedVec` with room for at least `capacity` elements; panics with
    /// [`AllocFailure`], naming the allocator, on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(alloc, capacity) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Unwraps the non-linear backing `RawParts` so internal constructors can guard partial writes
    /// with `core::mem::DropGuard` without passing a `#[blaze::linear]` value to a generic
    /// function lacking `#[blaze::linear]`.
    #[inline]
    #[blaze::consumes]
    fn into_raw(self) -> RawParts<T, I> {
        self.raw
    }

    /// Creates an `UnmanagedVec` containing `n` clones of `value` in `alloc`.
    pub fn try_from_elem_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        value: T,
        n: usize,
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let raw = Self::try_with_capacity_in(alloc, n)?.into_raw();
        // `RawParts` is non-linear: free the partial buffer if `T::clone` unwinds without passing
        // the linear `UnmanagedVec` through generic `core::mem::DropGuard`.
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc.alloc()` via `try_with_capacity_in`.
            unsafe { raw.free_in(alloc.alloc()) };
        });
        // SAFETY: `guard` is empty and has capacity >= `n`.
        unsafe { guard.extend_elem_unchecked(value, n) };
        Ok(Self { raw: DropGuard::dismiss(guard), _brand: PhantomData })
    }

    /// Creates an `UnmanagedVec` containing `n` clones of `value` in `alloc`; panics with
    /// [`AllocFailure`], naming the allocator, on overflow or OOM.
    #[track_caller]
    pub fn from_elem_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        value: T,
        n: usize,
    ) -> Self
    where
        T: Clone,
    {
        match Self::try_from_elem_in(alloc, value, n) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Creates an `UnmanagedVec` containing clones of `slice` in `alloc`.
    pub fn try_from_slice_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        slice: &[T],
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let raw = Self::try_with_capacity_in(alloc, slice.len())?.into_raw();
        // `RawParts` is non-linear: free the partial buffer if `T::clone` unwinds without passing
        // the linear `UnmanagedVec` through generic `core::mem::DropGuard`.
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc.alloc()` via `try_with_capacity_in`.
            unsafe { raw.free_in(alloc.alloc()) };
        });
        // SAFETY: `try_with_capacity_in` ensured room for at least `slice.len()` elements.
        unsafe { guard.extend_from_slice_unchecked(slice) };
        Ok(Self { raw: DropGuard::dismiss(guard), _brand: PhantomData })
    }

    /// Creates an `UnmanagedVec` containing clones of `slice` in `alloc`; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn from_slice_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, slice: &[T]) -> Self
    where
        T: Clone,
    {
        match Self::try_from_slice_in(alloc, slice) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Clones `self` into a fresh `UnmanagedVec` backed by `alloc`.
    #[inline]
    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        Self::try_from_slice_in(alloc, self.as_slice())
    }

    /// Clones `self` into a fresh `UnmanagedVec` backed by `alloc`; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self
    where
        T: Clone,
    {
        Self::from_slice_in(alloc, self.as_slice())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    /// Length in the native index width `I`.
    #[inline]
    pub fn len_idx(&self) -> I {
        self.raw.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.raw.len == I::ZERO
    }

    /// Capacity in elements (`I::MAX` for zero-sized `T`).
    #[inline]
    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    /// Capacity in the native index width `I`.
    #[inline]
    pub fn cap_idx(&self) -> I {
        self.raw.cap
    }

    #[inline]
    pub fn as_ptr(&self) -> *const T {
        self.raw.as_ptr()
    }

    #[inline]
    pub fn as_mut_ptr(#[blaze::consumes] &mut self) -> *mut T {
        self.raw.as_mut_ptr()
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.raw.as_slice()
    }

    #[inline]
    pub fn as_mut_slice(#[blaze::consumes] &mut self) -> &mut [T] {
        self.raw.as_mut_slice()
    }

    /// Mutable reference to the first element, or `None` if empty (preserves linear elements).
    #[inline]
    pub fn first_mut(#[blaze::consumes] &mut self) -> Option<&mut T> {
        self.raw.as_mut_slice().first_mut()
    }

    /// Mutable reference to the last element, or `None` if empty (preserves linear elements).
    #[inline]
    pub fn last_mut(#[blaze::consumes] &mut self) -> Option<&mut T> {
        self.raw.as_mut_slice().last_mut()
    }

    /// Mutable reference to an element or subslice (preserves linear elements).
    #[inline]
    pub fn get_mut<S: SliceIndex<[T]>>(
        #[blaze::consumes] &mut self,
        index: S,
    ) -> Option<&mut S::Output> {
        self.raw.as_mut_slice().get_mut(index)
    }

    /// Reverses the order of elements in place without dropping any element.
    #[inline]
    pub fn reverse(#[blaze::consumes] &mut self) {
        self.raw.as_mut_slice().reverse();
    }

    /// Reserves room for at least `additional` more elements in `alloc` (amortized doubling).
    #[inline]
    pub fn try_reserve<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(alloc, additional, false)
    }

    /// [`UnmanagedVec::try_reserve`], panicking with [`AllocFailure`], naming the allocator, on
    /// overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
    ) {
        if let Err(failure) = self.try_reserve(alloc, additional) {
            fail_in(failure, alloc.alloc());
        }
    }

    /// Reserves room for at least `additional` more elements without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(alloc, additional, true)
    }

    /// [`UnmanagedVec::try_reserve_exact`], panicking with [`AllocFailure`], naming the
    /// allocator, on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
    ) {
        if let Err(failure) = self.try_reserve_exact(alloc, additional) {
            fail_in(failure, alloc.alloc());
        }
    }

    #[cold]
    #[inline(never)]
    fn try_grow_cold<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        // SAFETY: `ptr` is a live block allocated by `alloc.alloc()` (guaranteed by `'id`
        // invariance and `RawParts` invariant).
        unsafe { self.raw.try_grow_in(alloc.alloc(), additional, exact) }
    }

    /// Shrinks capacity down to `max(min_capacity, self.len())`; frees the block if `0`.
    pub fn try_shrink_to<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        min_capacity: usize,
    ) -> Result<(), AllocFailure> {
        let Some(old) = self.raw.current_layout() else {
            return Ok(());
        };
        let target = min_capacity.max(self.raw.len());
        if target >= self.raw.capacity() {
            return Ok(());
        }
        if target == 0 {
            // SAFETY: `ptr` is a live block allocated by `alloc.alloc()` with `old`; immediately
            // replaced with dangling pointer and zero capacity.
            unsafe { alloc.alloc().deallocate(self.raw.ptr_non_null().cast(), old) };
            self.raw.ptr = I::Ptr::<T>::DANGLING;
            self.raw.cap = I::ZERO;
            return Ok(());
        }
        // SAFETY: `target < self.raw.capacity()`, whose array layout already succeeded.
        let new_layout = unsafe { Layout::array::<T>(target).unwrap_unchecked() };
        // SAFETY: `ptr` is a live block of `old` from `alloc.alloc()`, and `new_layout` is smaller
        // with identical alignment.
        let block = unsafe { alloc.alloc().shrink(self.raw.ptr_non_null().cast(), old, new_layout) }
            .map_err(|_| AllocFailure::Refused { what: type_name::<T>(), layout: new_layout })?;
        self.raw.ptr = I::Ptr::<T>::from_non_null(block.cast());
        // SAFETY: `target < self.raw.capacity() <= I::MAX_USIZE`.
        self.raw.cap = unsafe { I::from_usize(target).unwrap_unchecked() };
        Ok(())
    }

    /// [`UnmanagedVec::try_shrink_to`], panicking with [`AllocFailure`], naming the allocator, on
    /// refusal.
    #[track_caller]
    pub fn shrink_to<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        min_capacity: usize,
    ) {
        if let Err(failure) = self.try_shrink_to(alloc, min_capacity) {
            fail_in(failure, alloc.alloc());
        }
    }

    /// Shrinks capacity as close to `self.len()` as possible.
    #[inline]
    pub fn try_shrink_to_fit<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.try_shrink_to(alloc, 0)
    }

    /// [`UnmanagedVec::try_shrink_to_fit`], panicking with [`AllocFailure`] on refusal.
    #[inline]
    #[track_caller]
    pub fn shrink_to_fit<A: Allocator>(#[blaze::consumes] &mut self, alloc: &BrandedAlloc<'id, A>) {
        self.shrink_to(alloc, 0);
    }

    /// Appends `value`, returning `Err(Refused { value, why })` if growing fails.
    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        #[blaze::consumes] value: T,
    ) -> Result<(), Refused<T>> {
        if self.raw.len == self.raw.cap {
            if let Err(why) = self.try_grow_cold(alloc, 1, false) {
                return Err(Refused { value, why });
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap` now holds.
        unsafe { self.raw.push_unchecked(value) };
        Ok(())
    }

    /// Appends `value`; panics with [`AllocFailure`], naming the allocator, on overflow or OOM.
    #[blaze::cost(amortized O(1))]
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        #[blaze::consumes] value: T,
    ) {
        if self.raw.len == self.raw.cap {
            if let Err(failure) = self.try_grow_cold(alloc, 1, false) {
                fail_in(failure, alloc.alloc());
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap` now holds.
        unsafe { self.raw.push_unchecked(value) };
    }

    /// Appends clones of `other` into `self`.
    pub fn try_extend_from_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        other: &[T],
    ) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        self.try_reserve(alloc, other.len())?;
        // SAFETY: `try_reserve` ensured room for at least `other.len()` additional elements.
        unsafe { self.raw.extend_from_slice_unchecked(other) };
        Ok(())
    }

    /// Appends clones of `other` into `self`; panics with [`AllocFailure`], naming the
    /// allocator, on overflow or OOM.
    #[track_caller]
    pub fn extend_from_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        other: &[T],
    ) where
        T: Clone,
    {
        if let Err(failure) = self.try_extend_from_slice(alloc, other) {
            fail_in(failure, alloc.alloc());
        }
    }

    /// Resizes the vector in-place so that `len` equals `new_len`.
    ///
    /// If `new_len` is greater than `self.len()`, clones of `value` are appended; otherwise
    /// excess elements are truncated and dropped. On allocation failure, `self` is unchanged.
    pub fn try_resize<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_len: usize,
        value: T,
    ) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        let cur = self.raw.len();
        if new_len <= cur {
            self.raw.truncate(new_len);
            return Ok(());
        }
        let more = new_len - cur;
        self.try_reserve(alloc, more)?;
        // SAFETY: `try_reserve(alloc, more)` ensured `capacity - len >= more`.
        unsafe { self.raw.extend_elem_unchecked(value, more) };
        Ok(())
    }

    /// [`UnmanagedVec::try_resize`], panicking with [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn resize<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, new_len: usize, value: T)
    where
        T: Clone,
    {
        if let Err(failure) = self.try_resize(alloc, new_len, value) {
            fail_in(failure, alloc.alloc());
        }
    }

    /// Extends the vector with all elements yielded by `iter`.
    ///
    /// Reserves `iter.size_hint().0` elements upfront. If an allocation fails mid-iteration,
    /// elements pushed before the failure remain validly stored in `self` and the error is
    /// returned.
    pub fn try_extend_from_iter<A: Allocator, It: IntoIterator<Item = T>>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        iter: It,
    ) -> Result<(), AllocFailure> {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        if lower > 0 {
            self.try_reserve(alloc, lower)?;
        }
        for item in iter {
            if let Err(refused) = self.try_push(alloc, item) {
                return Err(refused.why);
            }
        }
        Ok(())
    }

    /// [`UnmanagedVec::try_extend_from_iter`], panicking with [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn extend_from_iter<A: Allocator, It: IntoIterator<Item = T>>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        iter: It,
    ) {
        if let Err(failure) = self.try_extend_from_iter(alloc, iter) {
            fail_in(failure, alloc.alloc());
        }
    }

    /// Removes and returns the last element, or `None` if empty.
    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(#[blaze::consumes] &mut self) -> Option<T> {
        self.raw.pop()
    }

    /// Drops all elements, resetting `len` to 0 while keeping the allocated buffer.
    #[inline]
    pub fn clear(&mut self) {
        self.raw.truncate(0);
    }

    /// Shortens the vector to `len`, dropping excess elements in place.
    #[inline]
    pub fn truncate(&mut self, len: usize) {
        self.raw.truncate(len);
    }

    /// Removes the element at `index` in O(1) by swapping in the last element.
    #[inline]
    #[track_caller]
    pub fn remove_swap(#[blaze::consumes] &mut self, index: usize) -> T {
        self.raw.remove_swap(index)
    }

    /// Removes and returns the element at `index`, shifting all subsequent elements left (`O(n)`).
    ///
    /// # Panics
    ///
    /// Panics when `index >= self.len()`.
    #[inline]
    #[track_caller]
    pub fn remove_shift(#[blaze::consumes] &mut self, index: usize) -> T {
        self.raw.remove_shift(index)
    }

    /// Tears down every element via `f(elem, alloc)` in reverse order while keeping the backing
    /// buffer allocated for reuse (for nested branded/linear elements).
    ///
    /// Panic-safe: if `f` unwinds on one element, all remaining unconsumed elements are still
    /// passed to `f` and `self` ends empty (`len == 0`).
    pub fn clear_elements_with<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        f: impl FnMut(T, &BrandedAlloc<'id, A>),
    ) {
        let ptr = self.raw.as_mut_ptr();
        let len = self.raw.len();
        self.raw.len = I::ZERO;
        let mut guard = DropGuard::new((len, f), |(mut remaining, mut f)| {
            while remaining > 0 {
                remaining -= 1;
                // SAFETY: slots `0..remaining` hold initialized `T`s not yet moved out.
                let elem = unsafe { ptr.add(remaining).read() };
                f(elem, alloc);
            }
        });
        while guard.0 > 0 {
            guard.0 -= 1;
            // SAFETY: `guard.0` was decremented from an initialized index `< len`.
            let elem = unsafe { ptr.add(guard.0).read() };
            (guard.1)(elem, alloc);
        }
        DropGuard::dismiss(guard);
    }

    /// Consumes the vector, dropping all initialized elements and freeing its backing block in
    /// `alloc` (even if an element's destructor unwinds).
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        // SAFETY: `self.raw`'s block, if any, was allocated by `alloc.alloc()` (guaranteed by
        // `'id` invariance and `RawParts` invariant), and `self` is consumed so it is freed once.
        unsafe { self.raw.free_in(alloc.alloc()) };
    }

    /// Consumes the vector, tearing down every nested linear/unmanaged element `T` via
    /// [`DropWith::drop_with`] in reverse order and then freeing the outer backing block in
    /// `alloc`.
    ///
    /// Panic-safe: if an element's `drop_with` unwinds, all remaining unconsumed elements are
    /// still torn down via `drop_with` and the outer backing block is still deallocated in
    /// `alloc`.
    #[blaze::consumes]
    pub fn free_elements_with<'a, A: Allocator>(mut self, alloc: &'a BrandedAlloc<'id, A>)
    where
        T: DropWith<&'a BrandedAlloc<'id, A>>,
    {
        let ptr = self.raw.ptr_non_null();
        let len = self.raw.len();
        let layout = self.raw.current_layout();
        self.raw.len = I::ZERO;
        self.raw.cap = if is_zst::<T>() { I::MAX } else { I::ZERO };
        self.raw.ptr = I::Ptr::<T>::DANGLING;

        // Outer guard: always deallocate the backing block after element teardown finishes or
        // unwinds.
        let _dealloc = DropGuard::new(layout, |layout| {
            if let Some(layout) = layout {
                // SAFETY: `ptr` was allocated by `alloc.alloc()` with `layout` (guaranteed by
                // `'id` invariance and `RawParts` invariant), and `self` is consumed so this block
                // is freed at most once.
                unsafe { alloc.alloc().deallocate(ptr.cast(), layout) };
            }
        });

        // Inner guard: tracks the remaining unconsumed prefix `0..*rem`. If one element's
        // `drop_with` unwinds, the guard tears down all earlier elements before `_dealloc` runs.
        let mut rem = DropGuard::new(len, |mut remaining| {
            while remaining > 0 {
                remaining -= 1;
                // SAFETY: slots `0..remaining` have not been consumed yet; decrementing first
                // guarantees each element is read out and dropped at most once.
                let elem = unsafe { ptr.as_ptr().add(remaining).read() };
                elem.drop_with(alloc);
            }
        });

        while *rem > 0 {
            *rem -= 1;
            // SAFETY: `*rem` was decremented from an initialized index `< len`, so slot `*rem`
            // holds an owned `T` and will never be read again (here or in the unwind guard).
            let elem = unsafe { ptr.as_ptr().add(*rem).read() };
            elem.drop_with(alloc);
        }
        DropGuard::dismiss(rem);
    }
}

impl<'id, T, I: LenIdx> FrameVecIdx<'id, MaybeUninit<T>, I> {
    /// Sets `len` to `new_len` without initializing slots.
    ///
    /// # Safety
    ///
    /// `new_len <= self.capacity()`.
    #[inline]
    pub(crate) unsafe fn set_len_uninit(&mut self, new_len: usize) {
        debug_assert!(new_len <= self.capacity());
        // SAFETY: `new_len <= capacity <= I::MAX_USIZE`.
        self.raw.len = unsafe { I::from_usize(new_len).unwrap_unchecked() };
    }

    /// Reinterprets a fully initialized `FrameVecIdx<'id, MaybeUninit<T>, I>` as
    /// `FrameVecIdx<'id, T, I>` in O(1) with zero copies.
    ///
    /// # Safety
    ///
    /// Every element in `0..self.len()` must be initialized.
    #[inline]
    pub(crate) unsafe fn assume_init(self) -> FrameVecIdx<'id, T, I> {
        let this = ManuallyDrop::new(self);
        let ptr = I::Ptr::<T>::from_non_null(this.raw.ptr_non_null().cast::<T>());
        FrameVecIdx {
            raw: RawParts { ptr, len: this.raw.len, cap: this.raw.cap, _owns: PhantomData },
            _brand: PhantomData,
        }
    }
}

impl<'id, T, I: LenIdx> UnmanagedVecIdx<'id, MaybeUninit<T>, I> {
    /// Sets `len` to `new_len` without initializing slots.
    ///
    /// # Safety
    ///
    /// `new_len <= self.capacity()`.
    #[inline]
    pub(crate) unsafe fn set_len_uninit(#[blaze::consumes] &mut self, new_len: usize) {
        debug_assert!(new_len <= self.capacity());
        // SAFETY: `new_len <= capacity <= I::MAX_USIZE`.
        self.raw.len = unsafe { I::from_usize(new_len).unwrap_unchecked() };
    }

    /// Reinterprets a fully initialized `UnmanagedVecIdx<'id, MaybeUninit<T>, I>` as
    /// `UnmanagedVecIdx<'id, T, I>` in O(1) with zero copies.
    ///
    /// # Safety
    ///
    /// Every element in `0..self.len()` must be initialized.
    #[inline]
    #[blaze::consumes]
    pub(crate) unsafe fn assume_init(self) -> UnmanagedVecIdx<'id, T, I> {
        let ptr = I::Ptr::<T>::from_non_null(self.raw.ptr_non_null().cast::<T>());
        UnmanagedVecIdx {
            raw: RawParts { ptr, len: self.raw.len, cap: self.raw.cap, _owns: PhantomData },
            _brand: PhantomData,
        }
    }
}

impl<'a, 'id, T, I: LenIdx, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedVecIdx<'id, T, I>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<T, I: LenIdx> Deref for UnmanagedVecIdx<'_, T, I> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> DerefMut for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> AsRef<[T]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> AsMut<[T]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> Borrow<[T]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> BorrowMut<[T]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> Index<Idx> for UnmanagedVecIdx<'_, T, I> {
    type Output = Idx::Output;

    #[inline]
    fn index(&self, index: Idx) -> &Self::Output {
        Index::index(self.as_slice(), index)
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> IndexMut<Idx> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn index_mut(&mut self, index: Idx) -> &mut Self::Output {
        IndexMut::index_mut(self.as_mut_slice(), index)
    }
}

impl<'a, T, I: LenIdx> IntoIterator for &'a UnmanagedVecIdx<'_, T, I> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<'a, T, I: LenIdx> IntoIterator for &'a mut UnmanagedVecIdx<'_, T, I> {
    type Item = &'a mut T;
    type IntoIter = slice::IterMut<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl<T: fmt::Debug, I: LenIdx> fmt::Debug for UnmanagedVecIdx<'_, T, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq<U>, U, I: LenIdx, J: LenIdx> PartialEq<UnmanagedVecIdx<'_, U, J>>
    for UnmanagedVecIdx<'_, T, I>
{
    #[inline]
    fn eq(&self, other: &UnmanagedVecIdx<'_, U, J>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<[U]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<&[U]> for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn eq(&self, other: &&[U]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq<U>, U, I: LenIdx, const N: usize> PartialEq<[U; N]>
    for UnmanagedVecIdx<'_, T, I>
{
    #[inline]
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq, I: LenIdx> Eq for UnmanagedVecIdx<'_, T, I> {}

impl<T: PartialOrd, I: LenIdx> PartialOrd for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        PartialOrd::partial_cmp(self.as_slice(), other.as_slice())
    }
}

impl<T: Ord, I: LenIdx> Ord for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        Ord::cmp(self.as_slice(), other.as_slice())
    }
}

impl<T: Hash, I: LenIdx> Hash for UnmanagedVecIdx<'_, T, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// The rest of `Vec`'s surface, arena-lived (`UNMANAGED-RULES.md` section 2): what moving the
/// tree's `AVec`s over needs. A method that may grow takes the arena first after `self`
/// (`v.insert_shift(&arena, i, x)`, `v.extend(&arena, iter)`); its `try_` twin returns the refusal
/// and leaves the vector as it was (with every element pushed before the refusal, for
/// `try_extend`). The methods that only move, drop or read (`remove_shift`, `retain`, `dedup`,
/// `drain`, `into_slice`) take no arena. A panic out of a caller's closure or an element's
/// drop leaves the vector whole: every slot is counted once, never dropped twice (the guards
/// below, `DropGuard`s as in `RawParts`).
impl<'id, T, I: LenIdx> FrameVecIdx<'id, T, I> {
    /// Inserts `value` at `index`, shifting the rest right; a refused growth gives the value
    /// back with why, the vector unchanged.
    ///
    /// # Panics
    ///
    /// When `index > len`.
    #[track_caller]
    pub fn try_insert_shift<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        index: usize,
        value: T,
    ) -> Result<(), Refused<T>> {
        let len = self.len();
        assert!(index <= len, "insertion index (is {index}) should be <= len (is {len})");
        if self.raw.len == self.raw.cap
            && let Err(why) = self.try_grow_cold(arena, 1, false)
        {
            return Err(Refused { value, why });
        }
        let base = self.raw.as_mut_ptr();
        // SAFETY: `len < cap` now, so slots `index..=len` are in the block; the tail moves one
        // right (an overlapping copy), then `value` is written into the slot it left.
        unsafe {
            let at = base.add(index);
            ptr::copy(at, at.add(1), len - index);
            at.write(value);
        }
        // SAFETY: `len < cap <= I::MAX_USIZE`, so `len + 1` fits in `I`.
        self.raw.len = unsafe { I::from_usize(len + 1).unwrap_unchecked() };
        Ok(())
    }

    /// [`FrameVec::try_insert_shift`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn insert_shift<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, index: usize, value: T) {
        if let Err(refused) = self.try_insert_shift(arena, index, value) {
            fail_in(refused.why, arena.inner());
        }
    }

    /// Removes and returns the element at `index`, shifting the rest left.
    ///
    /// # Panics
    ///
    /// When `index >= len`.
    #[track_caller]
    pub fn remove_shift(&mut self, index: usize) -> T {
        #[cfg(test)]
        if crate::plant::on(crate::plant::Plant::FrameRemoveSwaps) {
            return self.raw.remove_swap(index);
        }
        self.raw.remove_shift(index)
    }

    /// Keeps the elements `keep` accepts, in order, dropping the rest.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.retain_mut(|value| keep(value));
    }

    /// [`FrameVec::retain`], `keep` given each element to change.
    pub fn retain_mut(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        let original = self.len();
        if original == 0 {
            return;
        }
        let base = self.raw.as_mut_ptr();
        // Counted empty while it runs: a `keep` or a drop that panics leaves the guard to close
        // the gap and count what is kept, never a slot dropped twice or a hole counted.
        self.raw.len = I::ZERO;
        let mut walk =
            DropGuard::new(Retain { len: &mut self.raw.len, processed: 0, deleted: 0, original }, |walk| {
                walk.close(base);
            });
        while walk.processed < original {
            // SAFETY: `processed < original`: the slot holds a value not yet looked at, lent
            // alone (the guard holds only the length).
            let cur: *mut T = unsafe { base.add(walk.processed) };
            // SAFETY: as above.
            if !keep(unsafe { &mut *cur }) {
                walk.processed += 1;
                walk.deleted += 1;
                // SAFETY: counted processed and deleted first, so a panic in this drop leaves
                // it to no one: dropped once.
                unsafe { ptr::drop_in_place(cur) };
                continue;
            }
            if walk.deleted > 0 {
                // SAFETY: slot `processed - deleted` is a hole (moved down or dropped); the kept
                // value moves there and its own slot becomes the next hole.
                unsafe { ptr::copy_nonoverlapping(cur, base.add(walk.processed - walk.deleted), 1) };
            }
            walk.processed += 1;
        }
    }

    /// Removes consecutive equal elements, keeping the first of each run.
    pub fn dedup(&mut self)
    where
        T: PartialEq,
    {
        self.dedup_by(|a, b| a == b);
    }

    /// Removes consecutive elements of equal `key`, keeping the first of each run.
    pub fn dedup_by_key<K: PartialEq>(&mut self, mut key: impl FnMut(&mut T) -> K) {
        self.dedup_by(|a, b| key(a) == key(b));
    }

    /// Removes each element `same(it, the last kept)` accepts, keeping the first of each run.
    pub fn dedup_by(&mut self, mut same: impl FnMut(&mut T, &mut T) -> bool) {
        let original = self.len();
        if original <= 1 {
            return;
        }
        let base = self.raw.as_mut_ptr();
        // As `retain_mut`: counted empty while it runs, the guard closes the gap.
        self.raw.len = I::ZERO;
        let mut gap = DropGuard::new(Dedup { len: &mut self.raw.len, read: 1, write: 1, original }, |gap| {
            gap.close(base);
        });
        while gap.read < original {
            // SAFETY: `read < original` holds a value not yet looked at; `write - 1 < read` is
            // the last kept value: two distinct live slots, lent alone.
            let (cur, kept): (*mut T, *mut T) = unsafe { (base.add(gap.read), base.add(gap.write - 1)) };
            // SAFETY: as above.
            if same(unsafe { &mut *cur }, unsafe { &mut *kept }) {
                gap.read += 1;
                // SAFETY: counted read first, so a panic in this drop never drops it again.
                unsafe { ptr::drop_in_place(cur) };
            } else {
                if gap.write != gap.read {
                    // SAFETY: `write < read`: slot `write` is a hole; the value moves there and
                    // its own slot becomes one.
                    unsafe { ptr::copy_nonoverlapping(cur, base.add(gap.write), 1) };
                }
                gap.write += 1;
                gap.read += 1;
            }
        }
    }

    /// Appends every item of `items`; a refused growth is returned, the vector holding what
    /// it held and every item pushed before (the item that did not fit and the rest of the
    /// iterator are dropped).
    pub fn try_extend<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        items: impl IntoIterator<Item = T>,
    ) -> Result<(), AllocFailure> {
        let mut items = items.into_iter();
        self.try_reserve(arena, items.size_hint().0)?;
        while let Some(value) = items.next() {
            if self.raw.len == self.raw.cap {
                let more = items.size_hint().0.saturating_add(1);
                self.try_grow_cold(arena, more, false)?;
            }
            // SAFETY: `len < cap` now holds.
            unsafe { self.raw.push_unchecked(value) };
        }
        Ok(())
    }

    /// [`FrameVec::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, items: impl IntoIterator<Item = T>) {
        if let Err(failure) = self.try_extend(arena, items) {
            fail_in(failure, arena.inner());
        }
    }

    /// A vector of `items` in `arena`.
    pub fn try_from_iter_in<A: Allocator>(
        arena: &BrandedBump<'id, A>,
        items: impl IntoIterator<Item = T>,
    ) -> Result<Self, AllocFailure> {
        let mut vec = Self::new();
        vec.try_extend(arena, items)?;
        Ok(vec)
    }

    /// [`FrameVec::try_from_iter_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn from_iter_in<A: Allocator>(arena: &BrandedBump<'id, A>, items: impl IntoIterator<Item = T>) -> Self {
        match Self::try_from_iter_in(arena, items) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// A vector of clones of `items`, its capacity exactly `items.len()`: the form of
    /// `items.to_vec_in(alloc)` and `Vec::from_slice_in`.
    pub fn try_from_slice_in<A: Allocator>(arena: &BrandedBump<'id, A>, items: &[T]) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let mut vec = Self::try_with_capacity_in(arena, items.len())?;
        vec.try_extend_from_slice(arena, items)?;
        Ok(vec)
    }

    /// [`FrameVec::try_from_slice_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn from_slice_in<A: Allocator>(arena: &BrandedBump<'id, A>, items: &[T]) -> Self
    where
        T: Clone,
    {
        match Self::try_from_slice_in(arena, items) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Takes the elements of `range` out, in order, as the iterator is walked; the elements
    /// after it move down when the iterator is dropped. A drain that is leaked
    /// (`mem::forget`) leaves the vector shortened to `range.start`: its tail is lost, never a
    /// moved-out slot exposed.
    ///
    /// # Panics
    ///
    /// When the range starts after it ends or ends past `len`.
    #[track_caller]
    pub fn drain(&mut self, range: impl RangeBounds<usize>) -> Drain<'_, T, I> {
        let len = self.len();
        let (start, end) = bounds(&range, len);
        // SAFETY: `start <= len <= I::MAX_USIZE`.
        self.raw.len = unsafe { I::from_usize(start).unwrap_unchecked() };
        Drain {
            base: self.raw.ptr_non_null(),
            next: start,
            end,
            tail: end,
            tail_len: len - end,
            len: &mut self.raw.len,
            _owns: PhantomData,
        }
    }

    /// The elements as a slice that lives as long as the arena borrow: the vector is
    /// consumed, its block left to the arena (which frees it in bulk). A `T` that needs drop is
    /// refused at compile time, so no element has a drop to lose; such a vector becomes a
    /// [`FrameBox`](crate::FrameBox) (`into_boxed_slice`), whose drop drops the elements.
    #[inline]
    pub fn into_slice(self) -> &'id mut [T] {
        const { assert!(!core::mem::needs_drop::<T>(), "FrameVec::into_slice: elements that need drop go in into_boxed_slice") };
        let this = ManuallyDrop::new(self);
        // SAFETY: slots `0..len` hold initialized values; the block is the arena's, live for
        // `'id` (`Arena`'s points 1 to 4: the vector grew only through an `Arena<'id>`, and no
        // arena container frees), and the one owner is consumed here without its drop, which a
        // `T` that needs no drop does not need. An empty vector's pointer is dangling and
        // aligned, a valid empty slice.
        unsafe { slice::from_raw_parts_mut(this.raw.ptr_non_null().as_ptr(), this.raw.len()) }
    }

    /// Inserts `value` where the vector stays sorted by `Ord`, after the elements equal to it,
    /// and returns its index: the vector must be sorted already. A refused growth gives the
    /// value back with why, the vector unchanged. (A map's insert-or-replace looks first:
    /// `binary_search_by_key`, then `v[i] = ..` or `insert_shift(&arena, i, ..)`.)
    pub fn try_sorted_insert<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, value: T) -> Result<usize, Refused<T>>
    where
        T: Ord,
    {
        let at = self.as_slice().partition_point(|held| *held <= value);
        self.try_insert_shift(arena, at, value)?;
        Ok(at)
    }

    /// [`FrameVec::try_sorted_insert`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn sorted_insert<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, value: T) -> usize
    where
        T: Ord,
    {
        match self.try_sorted_insert(arena, value) {
            Ok(at) => at,
            Err(refused) => fail_in(refused.why, arena.inner()),
        }
    }

    /// [`FrameVec::try_sorted_insert`] by `key`: the vector sorted by it, `value` after the
    /// elements of an equal key.
    pub fn try_sorted_insert_by_key<A: Allocator, K: Ord>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        value: T,
        mut key: impl FnMut(&T) -> K,
    ) -> Result<usize, Refused<T>> {
        let wanted = key(&value);
        let at = self.as_slice().partition_point(|held| key(held) <= wanted);
        self.try_insert_shift(arena, at, value)?;
        Ok(at)
    }

    /// [`FrameVec::try_sorted_insert_by_key`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn sorted_insert_by_key<A: Allocator, K: Ord>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        value: T,
        key: impl FnMut(&T) -> K,
    ) -> usize {
        match self.try_sorted_insert_by_key(arena, value, key) {
            Ok(at) => at,
            Err(refused) => fail_in(refused.why, arena.inner()),
        }
    }
}

// The rest of `Vec`'s surface, the arena first after `self`. Each
// growing method has a `try_` form whose refusal leaves the vector as it was (but
// `try_replace_range`, which says what a late refusal leaves), and a panicking one that names
// the arena. None frees, grows in place or shrinks through the arena (`Arena`'s point 1).
impl<'id, T, I: LenIdx> FrameVecIdx<'id, T, I> {
    /// Makes the length `new_len`: the tail cut and dropped, or clones of `value` appended
    /// (`value` itself the last). A clone that panics leaves the ones before it.
    pub fn try_resize<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, new_len: usize, value: T) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        let len = self.len();
        if new_len <= len {
            self.raw.truncate(new_len);
            return Ok(());
        }
        let more = new_len - len;
        self.try_reserve(arena, more)?;
        // SAFETY: `try_reserve` made room for `more` past `len`.
        unsafe { self.raw.extend_elem_unchecked(value, more) };
        Ok(())
    }

    /// [`FrameVec::try_resize`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn resize<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, new_len: usize, value: T)
    where
        T: Clone,
    {
        if let Err(failure) = self.try_resize(arena, new_len, value) {
            fail_in(failure, arena.inner());
        }
    }

    /// Makes the length `new_len`: the tail cut and dropped, or `make()`'s values appended. A
    /// `make` that panics leaves the values it made before.
    pub fn try_resize_with<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        new_len: usize,
        mut make: impl FnMut() -> T,
    ) -> Result<(), AllocFailure> {
        let len = self.len();
        if new_len <= len {
            self.raw.truncate(new_len);
            return Ok(());
        }
        self.try_reserve(arena, new_len - len)?;
        for _ in len..new_len {
            let value = make();
            // SAFETY: room for `new_len - len` was made past `len`; each push takes one slot of
            // it and counts it at once, so a later panic in `make` leaves no hole.
            unsafe { self.raw.push_unchecked(value) };
        }
        Ok(())
    }

    /// [`FrameVec::try_resize_with`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn resize_with<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, new_len: usize, make: impl FnMut() -> T) {
        if let Err(failure) = self.try_resize_with(arena, new_len, make) {
            fail_in(failure, arena.inner());
        }
    }

    /// A clone of the vector in `arena` (any arena: the copy's lifetime is that arena's).
    /// A clone that panics drops the clones before it.
    pub fn try_clone_in<'b, A: Allocator>(&self, arena: &BrandedBump<'b, A>) -> Result<FrameVecIdx<'b, T, I>, AllocFailure>
    where
        T: Clone,
    {
        let mut copy = FrameVecIdx::<'b, T, I>::try_with_capacity_in(arena, self.len())?;
        // SAFETY: `copy` is empty with room for `self.len()`, a block of its own that `self`'s
        // slice does not overlap.
        unsafe { copy.raw.extend_from_slice_unchecked(self.as_slice()) };
        Ok(copy)
    }

    /// [`FrameVec::try_clone_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn clone_in<'b, A: Allocator>(&self, arena: &BrandedBump<'b, A>) -> FrameVecIdx<'b, T, I>
    where
        T: Clone,
    {
        match self.try_clone_in(arena) {
            Ok(copy) => copy,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Moves every element of `other` to the end of `self`, in order, leaving `other` empty (its
    /// block stays the arena's).
    pub fn try_append<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, other: &mut FrameVecIdx<'_, T, I>) -> Result<(), AllocFailure> {
        let more = other.len();
        self.try_reserve(arena, more)?;
        let len = self.len();
        // SAFETY: `try_reserve` made room for `more` past `len`; `other` is another vector (both
        // borrowed mutably), so its block does not overlap `self`'s. Its `more` values move
        // bitwise, and its length is zeroed, so each is owned once, by `self`.
        unsafe {
            ptr::copy_nonoverlapping(other.raw.as_ptr(), self.raw.as_mut_ptr().add(len), more);
            other.raw.len = I::ZERO;
            // `len + more <= capacity <= I::MAX_USIZE` after the reserve.
            self.raw.len = I::from_usize(len + more).unwrap_unchecked();
        }
        Ok(())
    }

    /// [`FrameVec::try_append`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn append<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, other: &mut FrameVecIdx<'_, T, I>) {
        if let Err(failure) = self.try_append(arena, other) {
            fail_in(failure, arena.inner());
        }
    }

    /// The elements `at..` moved into a new vector in `arena`, `self` keeping `..at`.
    ///
    /// # Panics
    ///
    /// When `at > len`.
    #[track_caller]
    pub fn try_split_off<'b, A: Allocator>(&mut self, arena: &BrandedBump<'b, A>, at: usize) -> Result<FrameVecIdx<'b, T, I>, AllocFailure> {
        let len = self.len();
        assert!(at <= len, "split_off index (is {at}) should be <= len (is {len})");
        let moved = len - at;
        let mut tail = FrameVecIdx::<'b, T, I>::try_with_capacity_in(arena, moved)?;
        // SAFETY: slots `at..len` hold values; `tail` is empty with room for `moved` in a block
        // of its own. The values move bitwise, `self`'s length drops to `at` (which fits, as
        // `at <= len`) and `tail`'s rises to `moved` (within its capacity), so each is owned once.
        unsafe {
            ptr::copy_nonoverlapping(self.raw.as_ptr().add(at), tail.raw.as_mut_ptr(), moved);
            self.raw.len = I::from_usize(at).unwrap_unchecked();
            tail.raw.len = I::from_usize(moved).unwrap_unchecked();
        }
        Ok(tail)
    }

    /// [`FrameVec::try_split_off`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn split_off<'b, A: Allocator>(&mut self, arena: &BrandedBump<'b, A>, at: usize) -> FrameVecIdx<'b, T, I> {
        match self.try_split_off(arena, at) {
            Ok(tail) => tail,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Replaces the elements of `range` (dropped) with `items`, in order: `Vec::splice` taken
    /// whole, with nothing returned (an eager replace; `drain(range)` first gives the removed
    /// ones). Room for `items`' size hint is made before anything changes, so a refusal of it
    /// leaves the vector as it was; a refusal after that (an iterator that gives more than its
    /// hint) leaves the range removed and the items placed so far in its place, the item that
    /// met the refusal dropped and the rest not taken. An iterator that panics leaves the range
    /// removed and what it gave in its place.
    ///
    /// # Panics
    ///
    /// When the range starts after it ends or ends past `len`.
    #[track_caller]
    pub fn try_replace_range<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        range: impl RangeBounds<usize>,
        items: impl IntoIterator<Item = T>,
    ) -> Result<(), AllocFailure> {
        let (start, end) = bounds(&range, self.len());
        let items = items.into_iter();
        let hint = items.size_hint().0;
        let removed = end - start;
        if hint > removed {
            self.try_reserve(arena, hint - removed)?;
        }
        drop(self.drain(start..end));
        let kept = self.len();
        // However the appending ends (done, refused, or a panic in the iterator), what it
        // appended is turned from the end into the range's place. A rotation runs no user code.
        let mut this = DropGuard::new(&mut *self, move |v: &mut FrameVecIdx<'id, T, I>| {
            #[cfg(test)]
            if crate::plant::on(crate::plant::Plant::FrameReplaceRangeAppends) {
                return;
            }
            let added = v.len() - kept;
            v.as_mut_slice()[start..].rotate_right(added);
        });
        this.try_extend(arena, items)
    }

    /// [`FrameVec::try_replace_range`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn replace_range<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        range: impl RangeBounds<usize>,
        items: impl IntoIterator<Item = T>,
    ) {
        if let Err(failure) = self.try_replace_range(arena, range, items) {
            fail_in(failure, arena.inner());
        }
    }

    /// Clones of the elements of `range` appended, in order. A clone that panics leaves the
    /// ones before it.
    ///
    /// # Panics
    ///
    /// When the range starts after it ends or ends past `len`.
    #[track_caller]
    pub fn try_extend_from_within<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, range: impl RangeBounds<usize>) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        let (start, end) = bounds(&range, self.len());
        self.try_reserve(arena, end - start)?;
        let base = self.raw.as_ptr();
        // SAFETY: slots `start..end` (`end <= len`) hold values, read through `base` (the block
        // after the reserve); the clones go to the empty slots `len..len + (end - start)` the
        // reserve made, which do not overlap them, and `extend_from_slice_unchecked` borrows
        // only the vector's parts, not its block.
        unsafe {
            let source = slice::from_raw_parts(base.add(start), end - start);
            self.raw.extend_from_slice_unchecked(source);
        }
        Ok(())
    }

    /// [`FrameVec::try_extend_from_within`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend_from_within<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, range: impl RangeBounds<usize>)
    where
        T: Clone,
    {
        if let Err(failure) = self.try_extend_from_within(arena, range) {
            fail_in(failure, arena.inner());
        }
    }

    /// The slots past the length, empty: written, then counted with [`FrameVec::set_len`].
    #[inline]
    pub fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<T>] {
        let len = self.len();
        // SAFETY: slots `len..capacity` lie inside the block (or `T` is zero-sized, any count of
        // which is zero bytes at an aligned address), hold no value, and are lent only through
        // `&mut self`; `MaybeUninit<T>` has `T`'s layout and asks nothing of the bytes.
        unsafe { slice::from_raw_parts_mut(self.raw.as_mut_ptr().add(len).cast::<MaybeUninit<T>>(), self.capacity() - len) }
    }

    /// Sets the length to `new_len`, dropping and initializing nothing.
    ///
    /// # Safety
    ///
    /// `new_len <= self.capacity()`; slots `0..new_len` hold initialized values (those past the
    /// old length written through [`FrameVec::spare_capacity_mut`]); and a cut leaves the cut
    /// values to the caller (they are not dropped).
    #[inline]
    pub unsafe fn set_len(&mut self, new_len: usize) {
        debug_assert!(new_len <= self.capacity(), "set_len {new_len} past the capacity {}", self.capacity());
        // SAFETY: `new_len <= capacity <= I::MAX_USIZE` (the caller's contract).
        self.raw.len = unsafe { I::from_usize(new_len).unwrap_unchecked() };
    }
}

/// A [`FrameVec`] taken by value: its elements, front first (or back first), each moved out
/// once. Dropping it drops the ones not taken; it frees nothing (the block is the arena's).
pub struct IntoIter<'id, T> {
    base: NonNull<T>,
    /// The elements not yet taken: `next..end`.
    next: usize,
    end: usize,
    _brand: Brand<'id>,
    _owns: PhantomData<T>,
}

// SAFETY: an `IntoIter` owns the elements not yet taken, as the `FrameVec` it was did.
unsafe impl<T: Send> Send for IntoIter<'_, T> {}
// SAFETY: `&IntoIter` reaches only `&[T]` (`as_slice`).
unsafe impl<T: Sync> Sync for IntoIter<'_, T> {}

impl<'id, T, I: LenIdx> IntoIterator for FrameVecIdx<'id, T, I> {
    type Item = T;
    type IntoIter = IntoIter<'id, T>;

    #[inline]
    fn into_iter(self) -> IntoIter<'id, T> {
        // The vector's drop does not run: the iterator owns its elements from here.
        let this = ManuallyDrop::new(self);
        IntoIter { base: this.raw.ptr_non_null(), next: 0, end: this.raw.len(), _brand: Brand::PHANTOM, _owns: PhantomData }
    }
}

impl<T> IntoIter<'_, T> {
    /// The elements not yet taken.
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: slots `next..end` hold values not yet taken.
        unsafe { slice::from_raw_parts(self.base.as_ptr().add(self.next), self.end - self.next) }
    }
}

impl<T> Iterator for IntoIter<'_, T> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        if self.next == self.end {
            return None;
        }
        // SAFETY: `next < end`: a value not yet taken, read once (`next` moves past it).
        let value = unsafe { self.base.as_ptr().add(self.next).read() };
        self.next += 1;
        Some(value)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.end - self.next;
        (left, Some(left))
    }
}

impl<T> DoubleEndedIterator for IntoIter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        if self.next == self.end {
            return None;
        }
        self.end -= 1;
        // SAFETY: the old `end - 1` is a value not yet taken, read once (`end` moves below it).
        Some(unsafe { self.base.as_ptr().add(self.end).read() })
    }
}

impl<T> ExactSizeIterator for IntoIter<'_, T> {}
impl<T> FusedIterator for IntoIter<'_, T> {}

impl<T: fmt::Debug> fmt::Debug for IntoIter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

// Not `may_dangle` in `'id`: the elements sit in the arena borrowed for `'id`, and dropping them
// reads that memory (`Arena`'s point 4, as for `FrameVec`).
impl<T> Drop for IntoIter<'_, T> {
    fn drop(&mut self) {
        let (next, end) = (self.next, self.end);
        // Marked taken first, so a drop that panics cannot see one dropped twice.
        self.next = end;
        // SAFETY: slots `next..end` hold values not yet taken, dropped once here; a panicking
        // drop among them still drops the rest (`drop_in_place` of a slice).
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(self.base.as_ptr().add(next), end - next)) };
    }
}

/// The bounds of `range` in a vector of `len`, as `Vec::drain` checks them.
#[track_caller]
fn bounds(range: &impl RangeBounds<usize>, len: usize) -> (usize, usize) {
    let start = match range.start_bound() {
        Bound::Included(&start) => start,
        Bound::Excluded(&start) => start.checked_add(1).expect("a range that starts after usize::MAX"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&end) => end.checked_add(1).expect("a range that ends after usize::MAX"),
        Bound::Excluded(&end) => end,
        Bound::Unbounded => len,
    };
    assert!(start <= end, "range start (is {start}) should be <= end (is {end})");
    assert!(end <= len, "range end (is {end}) should be <= len (is {len})");
    (start, end)
}

/// [`FrameVec::retain_mut`]'s walk: `processed` slots looked at, `deleted` of them removed.
struct Retain<'l, I: LenIdx> {
    len: &'l mut I,
    processed: usize,
    deleted: usize,
    original: usize,
}

impl<I: LenIdx> Retain<'_, I> {
    /// Moves the slots not yet looked at down over the holes, and counts what is kept.
    fn close<T>(self, base: *mut T) {
        let rest = self.original - self.processed;
        if self.deleted > 0 && rest > 0 {
            // SAFETY: slots `processed..original` hold values not yet looked at; the `deleted`
            // slots below them are holes: an overlapping move down.
            unsafe { ptr::copy(base.add(self.processed), base.add(self.processed - self.deleted), rest) };
        }
        // SAFETY: `original - deleted <= original <= I::MAX_USIZE`.
        *self.len = unsafe { I::from_usize(self.original - self.deleted).unwrap_unchecked() };
    }
}

/// [`FrameVec::dedup_by`]'s walk: `read` slots looked at, the first `write` kept.
struct Dedup<'l, I: LenIdx> {
    len: &'l mut I,
    read: usize,
    write: usize,
    original: usize,
}

impl<I: LenIdx> Dedup<'_, I> {
    /// Moves the slots not yet looked at down to the last kept one, and counts what is kept.
    fn close<T>(self, base: *mut T) {
        let rest = self.original - self.read;
        if rest > 0 && self.write != self.read {
            // SAFETY: slots `read..original` hold values not yet looked at; `write..read` are
            // holes: an overlapping move down.
            unsafe { ptr::copy(base.add(self.read), base.add(self.write), rest) };
        }
        // SAFETY: `write + rest <= original <= I::MAX_USIZE`.
        *self.len = unsafe { I::from_usize(self.write + rest).unwrap_unchecked() };
    }
}

/// The elements of a range of a [`FrameVec`], taken by value ([`FrameVec::drain`]).
pub struct Drain<'v, T, I: LenIdx = u32> {
    /// The vector's length, `range.start` while the drain lives.
    len: &'v mut I,
    base: NonNull<T>,
    /// The range's elements not yet taken: `next..end`.
    next: usize,
    end: usize,
    /// The elements after the range: `tail..tail + tail_len`, moved down at the drop.
    tail: usize,
    tail_len: usize,
    _owns: PhantomData<T>,
}

// SAFETY: a `Drain` owns the elements not yet taken and borrows the vector mutably, as a
// `&mut FrameVec` would.
unsafe impl<T: Send, I: LenIdx> Send for Drain<'_, T, I> {}
// SAFETY: `&Drain` reaches only `&[T]` (`as_slice`).
unsafe impl<T: Sync, I: LenIdx> Sync for Drain<'_, T, I> {}

impl<T, I: LenIdx> Drain<'_, T, I> {
    /// The elements not yet taken.
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: slots `next..end` hold values not yet taken.
        unsafe { slice::from_raw_parts(self.base.as_ptr().add(self.next), self.end - self.next) }
    }
}

impl<T, I: LenIdx> Iterator for Drain<'_, T, I> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        if self.next == self.end {
            return None;
        }
        // SAFETY: `next < end`: a value not yet taken, read once (`next` moves past it).
        let value = unsafe { self.base.as_ptr().add(self.next).read() };
        self.next += 1;
        Some(value)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.end - self.next;
        (left, Some(left))
    }
}

impl<T, I: LenIdx> DoubleEndedIterator for Drain<'_, T, I> {
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        if self.next == self.end {
            return None;
        }
        self.end -= 1;
        // SAFETY: the old `end - 1` is a value not yet taken, read once (`end` moves below it).
        Some(unsafe { self.base.as_ptr().add(self.end).read() })
    }
}

impl<T, I: LenIdx> ExactSizeIterator for Drain<'_, T, I> {}
impl<T, I: LenIdx> FusedIterator for Drain<'_, T, I> {}

impl<T: fmt::Debug, I: LenIdx> fmt::Debug for Drain<'_, T, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Drain").field(&self.as_slice()).finish()
    }
}

impl<T, I: LenIdx> Drop for Drain<'_, T, I> {
    fn drop(&mut self) {
        let (next, end) = (self.next, self.end);
        self.next = self.end;
        let (base, tail, tail_len) = (self.base, self.tail, self.tail_len);
        // Moves the tail down however the drops below end.
        let _tail = DropGuard::new(&mut *self.len, move |len| {
            let start = len.to_usize();
            if tail_len > 0 && tail != start {
                // SAFETY: slots `tail..tail + tail_len` hold the tail; `start..tail` are taken
                // or dropped: an overlapping move down.
                unsafe { ptr::copy(base.as_ptr().add(tail), base.as_ptr().add(start), tail_len) };
            }
            // SAFETY: `start + tail_len` is at most the vector's length before the drain.
            *len = unsafe { I::from_usize(start + tail_len).unwrap_unchecked() };
        });
        // SAFETY: slots `next..end` hold values not yet taken, dropped once here.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(base.as_ptr().add(next), end - next)) };
    }
}

// Compile-time hardware-floor layout proofs (64-bit targets).
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<Brand<'_>>() == 0);
    // Default I = u32: strictly 16 bytes (2 ARM64 registers), Option niche = 16 bytes.
    assert!(size_of::<FrameVec<'_, u64>>() == 16);
    assert!(size_of::<Option<FrameVec<'_, u64>>>() == 16);
    assert!(size_of::<UnmanagedVec<'_, u64>>() == 16);
    assert!(size_of::<Option<UnmanagedVec<'_, u64>>>() == 16);
    // Small I = u16: strictly 12 bytes (align 4), packs with u32 tag into 16 bytes total!
    assert!(size_of::<SmallFrameVec<'_, u64>>() == 12);
    assert!(size_of::<Option<SmallFrameVec<'_, u64>>>() == 12);
    assert!(size_of::<SmallUnmanagedVec<'_, u64>>() == 12);
    assert!(size_of::<Option<SmallUnmanagedVec<'_, u64>>>() == 12);
    assert!(size_of::<(u32, SmallFrameVec<'_, u64>)>() == 16);
    assert!(size_of::<(u32, SmallUnmanagedVec<'_, u64>)>() == 16);
    // Large I = usize: 24 bytes, Option niche = 24 bytes.
    assert!(size_of::<LargeFrameVec<'_, u64>>() == 24);
    assert!(size_of::<Option<LargeFrameVec<'_, u64>>>() == 24);
    assert!(size_of::<LargeUnmanagedVec<'_, u64>>() == 24);
    assert!(size_of::<Option<LargeUnmanagedVec<'_, u64>>>() == 24);
};

#[cfg(test)]
mod tests {
    use core::{
        alloc::{AllocError, Allocator, Layout},
        cell::Cell,
        mem::size_of,
        ptr::NonNull,
    };

    use super::*;
    use crate::{
        BumpAlloc, Erased, Inline,
        brand::{Arena, BrandedAlloc, DropWith, with_brand},
        testing::{Counting, TestHeap, every_failure},
    };

    /// Bump allocator wrapper that panics if `deallocate` is ever called.
    struct NoDeallocBump<'a, const N: usize>(&'a Inline<N>);

    // SAFETY: delegates allocation to `&Inline<N>`, which is bulk-reclaimed on drop; `deallocate`
    // is forbidden and unreachable from `FrameVec`.
    unsafe impl<const N: usize> Allocator for NoDeallocBump<'_, N> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            (&self.0).allocate(layout)
        }

        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
            panic!("FrameVec must never call deallocate on a BrandedBump arena");
        }
    }

    // SAFETY: backed by `&Inline<N>`, which reclaims all allocations in bulk when dropped.
    unsafe impl<const N: usize> BumpAlloc for NoDeallocBump<'_, N> {}

    /// Element that counts its own drops into a shared counter cell.
    struct DropCounter<'c> {
        id: u32,
        drops: &'c Cell<usize>,
    }

    impl Drop for DropCounter<'_> {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    #[test]
    fn layout_sizes_and_niches() {
        assert_eq!(size_of::<Brand<'_>>(), 0);
        assert_eq!(size_of::<FrameVec<'_, u64>>(), 16);
        assert_eq!(size_of::<Option<FrameVec<'_, u64>>>(), 16);
        assert_eq!(size_of::<UnmanagedVec<'_, u64>>(), 16);
        assert_eq!(size_of::<Option<UnmanagedVec<'_, u64>>>(), 16);

        assert_eq!(size_of::<SmallFrameVec<'_, u64>>(), 12);
        assert_eq!(size_of::<SmallUnmanagedVec<'_, u64>>(), 12);
        assert_eq!(size_of::<(u32, SmallFrameVec<'_, u64>)>(), 16);
        assert_eq!(size_of::<(u32, SmallUnmanagedVec<'_, u64>)>(), 16);

        assert_eq!(size_of::<LargeFrameVec<'_, u64>>(), 24);
        assert_eq!(size_of::<Option<LargeFrameVec<'_, u64>>>(), 24);
        assert_eq!(size_of::<LargeUnmanagedVec<'_, u64>>(), 24);
        assert_eq!(size_of::<Option<LargeUnmanagedVec<'_, u64>>>(), 24);
    }

    #[test]
    fn frame_vec_growth_and_ops_without_dealloc() {
        let inline = Inline::<4096>::new();
        with_brand(|_| {
            let erased = Erased::new(NoDeallocBump(&inline));
            let arena = Arena::of_frame(&erased);
            let mut v = FrameVec::<u64>::new();
            assert!(v.is_empty());
            assert_eq!(v.len(), 0);
            assert_eq!(v.capacity(), 0);

            for i in 0..64u64 {
                v.push(&arena, i * 10);
            }
            assert_eq!(v.len(), 64);
            assert!(v.capacity() >= 64);
            assert_eq!(v[0], 0);
            assert_eq!(v[63], 630);

            // Mutate via DerefMut / IntoIterator.
            for slot in &mut v {
                *slot += 1;
            }
            let sum: u64 = (&v).into_iter().copied().sum();
            assert_eq!(sum, (0..64u64).map(|i| i * 10 + 1).sum::<u64>());

            // remove_swap, pop, truncate, clear.
            assert_eq!(v.remove_swap(0), 1);
            assert_eq!(v[0], 631);
            assert_eq!(v.len(), 63);
            assert_eq!(v.pop(), Some(621));
            assert_eq!(v.len(), 62);
            v.truncate(10);
            assert_eq!(v.len(), 10);
            v.extend_from_slice(&arena, &[7, 8, 9]);
            assert_eq!(&v[10..], &[7, 8, 9]);
            v.clear();
            assert!(v.is_empty());

            // with_capacity_in and from_elem_in.
            let pre = FrameVec::<u32>::with_capacity_in(&arena, 16);
            assert_eq!(pre.capacity(), 16);
            assert!(pre.is_empty());

            let repeated = FrameVec::<_>::from_elem_in(&arena, 42u32, 5);
            assert_eq!(repeated, [42, 42, 42, 42, 42]);
        });
    }

    #[test]
    fn frame_vec_drop_counter_exact() {
        let inline = Inline::<4096>::new();
        let drops = Cell::new(0usize);

        with_brand(|_| {
            let erased = Erased::new(NoDeallocBump(&inline));
            let arena = Arena::of_frame(&erased);
            let mut v = FrameVec::<_>::new();
            for id in 0..20u32 {
                v.push(&arena, DropCounter { id, drops: &drops });
            }
            assert_eq!(drops.get(), 0);

            // pop moves out without dropping until we drop the popped value.
            let popped = v.pop().unwrap();
            assert_eq!(popped.id, 19);
            assert_eq!(drops.get(), 0);
            drop(popped);
            assert_eq!(drops.get(), 1);

            // remove_swap moves out one element.
            let swapped = v.remove_swap(3);
            assert_eq!(swapped.id, 3);
            assert_eq!(drops.get(), 1);
            drop(swapped);
            assert_eq!(drops.get(), 2);

            // truncate drops 18 - 10 = 8 elements.
            v.truncate(10);
            assert_eq!(drops.get(), 10);

            // clear drops 10 elements.
            v.clear();
            assert_eq!(drops.get(), 20);

            // Re-populate 7 more and let FrameVec::drop run.
            for id in 100..107u32 {
                v.push(&arena, DropCounter { id, drops: &drops });
            }
            assert_eq!(drops.get(), 20);
        });
        assert_eq!(drops.get(), 27);
    }

    #[test]
    fn frame_vec_zst_and_small_index_overflow() {
        let inline = Inline::<64>::new();
        with_brand(|_| {
            let erased = Erased::new(NoDeallocBump(&inline));
            let arena = Arena::of_frame(&erased);

            // ZST never allocates even on a tiny arena.
            let mut zst = FrameVec::<()>::new();
            assert_eq!(zst.capacity(), u32::MAX as usize);
            for _ in 0..1000 {
                zst.push(&arena, ());
            }
            assert_eq!(zst.len(), 1000);
            assert_eq!(inline.used(), 0);
            assert_eq!(zst.pop(), Some(()));
            zst.truncate(10);
            assert_eq!(zst.len(), 10);

            // SmallFrameVec (u16): overflow past u16::MAX is refused cleanly, never truncated.
            let err = SmallFrameVec::<u32>::try_with_capacity_in(&arena, u16::MAX as usize + 1)
                .unwrap_err();
            assert!(matches!(err, AllocFailure::CapacityOverflow { .. }));

            let mut small_zst = SmallFrameVec::<()>::new();
            assert_eq!(small_zst.capacity(), u16::MAX as usize);
            small_zst.extend_from_slice(&arena, &[(); 16]);
            assert_eq!(small_zst.len(), 16);
            let err = small_zst.try_reserve(&arena, u16::MAX as usize).unwrap_err();
            assert!(matches!(err, AllocFailure::CapacityOverflow { .. }));
            assert_eq!(small_zst.len(), 16);
        });
    }

    #[test]
    fn frame_vec_oom_preserves_contents() {
        // 32 bytes fits one initial slice of 4 u64s (32 B), then refuses growth to 8 u64s (64 B).
        let inline = Inline::<32>::new();
        with_brand(|_| {
            let erased = Erased::new(&inline);
            let arena = Arena::of_frame(&erased);
            let mut v = FrameVec::<u64>::new();
            for i in 0..4u64 {
                v.try_push(&arena, i).expect("fits in initial 32-byte slice");
            }
            let refused = v.try_push(&arena, 99).unwrap_err();
            assert_eq!(refused.value, 99);
            assert!(matches!(refused.why, AllocFailure::Refused { .. }));
            assert_eq!(v.as_slice(), &[0, 1, 2, 3]);
        });
    }

    #[test]
    fn unmanaged_vec_counting_alloc_and_drop_with_composites() {
        let counting = Counting::new(TestHeap);
        let drops = Cell::new(0usize);

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);

            // Single UnmanagedVec with growth, shrink, slice ops, and drop_with.
            let mut v = UnmanagedVec::<u64>::with_capacity_in(&alloc, 4);
            for i in 0..50u64 {
                v.push(&alloc, i);
            }
            v.extend_from_slice(&alloc, &[100, 101, 102]);
            assert_eq!(v.len(), 53);
            assert_eq!(v.remove_swap(0), 0);
            assert_eq!(v[0], 102);
            v.truncate(10);
            v.shrink_to_fit(&alloc);
            assert_eq!(v.capacity(), 10);
            v.drop_with(&alloc);
            assert_eq!(counting.live(), 0);
            assert_eq!(counting.live_bytes(), 0);

            // Option<UnmanagedVec>: Some and None via DropWith.
            let mut some_v = UnmanagedVec::new();
            some_v.push(&alloc, DropCounter { id: 1, drops: &drops });
            some_v.push(&alloc, DropCounter { id: 2, drops: &drops });
            let opt_some: Option<UnmanagedVec<'_, DropCounter<'_>>> = Some(some_v);
            let opt_none: Option<UnmanagedVec<'_, DropCounter<'_>>> = None;
            opt_some.drop_with(&alloc);
            opt_none.drop_with(&alloc);
            assert_eq!(drops.get(), 2);
            assert_eq!(counting.live(), 0);

            // Result<UnmanagedVec, &str>: Ok and Err via DropWith.
            let mut ok_v = UnmanagedVec::new();
            ok_v.push(&alloc, 7u32);
            let res_ok: Result<UnmanagedVec<'_, u32>, &str> = Ok(ok_v);
            let res_err: Result<UnmanagedVec<'_, u32>, &str> = Err("nope");
            res_ok.drop_with(&alloc);
            res_err.drop_with(&alloc);
            assert_eq!(counting.live(), 0);

            // Tuple (UnmanagedVec, UnmanagedVec) via DropWith where C: Copy.
            let mut a = UnmanagedVec::<_>::new();
            let mut b = UnmanagedVec::<_>::new();
            for i in 0..12u32 {
                a.push(&alloc, i);
                b.push(&alloc, i * 2);
            }
            (a, b).drop_with(&alloc);
            assert_eq!(counting.live(), 0);

            // SmallUnmanagedVec (12 B) + LargeUnmanagedVec (24 B) + ZST.
            let mut small = SmallUnmanagedVec::<u32>::new();
            small.extend_from_slice(&alloc, &[1, 2, 3, 4]);
            assert_eq!(small.as_slice(), &[1, 2, 3, 4]);
            let overflow = small.try_reserve(&alloc, u16::MAX as usize).unwrap_err();
            assert!(matches!(overflow, AllocFailure::CapacityOverflow { .. }));
            small.drop_with(&alloc);

            let mut large = LargeUnmanagedVec::<u8>::new();
            large.extend_from_slice(&alloc, b"blaze");
            assert_eq!(large.as_slice(), b"blaze");
            large.drop_with(&alloc);

            let mut zst = UnmanagedVec::<()>::new();
            zst.push(&alloc, ());
            zst.push(&alloc, ());
            assert_eq!(zst.len(), 2);
            zst.drop_with(&alloc);
        });

        counting.assert_empty();
    }

    #[test]
    fn unmanaged_vec_every_failure_preserves_contents_and_zero_leaks() {
        let events = every_failure(&TestHeap, |alloc| -> Result<(), AllocFailure> {
            with_brand(|brand| {
                let branded = BrandedAlloc::new(alloc, brand);
                let mut v = UnmanagedVec::<u64>::new();
                // Ensure `v` is always freed even on `?` error return.
                let res = (|| -> Result<(), AllocFailure> {
                    for i in 0..24u64 {
                        if let Err(refused) = v.try_push(&branded, i) {
                            // Contents prior to refusal must stay completely intact.
                            assert_eq!(v.len(), i as usize);
                            for j in 0..i {
                                assert_eq!(v[j as usize], j);
                            }
                            return Err(refused.why);
                        }
                    }
                    v.try_extend_from_slice(&branded, &[100, 101, 102, 103])?;
                    Ok(())
                })();
                v.drop_with(&branded);
                res
            })
        })
        .expect("every allocation refusal must fail cleanly with zero leaks");
        assert!(events >= 3, "expected multiple allocations/growths, saw {events}");
    }

    #[test]
    fn unmanaged_vec_free_deallocates_on_element_drop_panic() {
        struct PanicOnDrop(bool);
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                if self.0 {
                    panic!("intentional drop panic");
                }
            }
        }

        let counting = Counting::new(TestHeap);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_brand(|brand| {
                let alloc = BrandedAlloc::new(&counting, brand);
                let mut v = UnmanagedVec::<_>::new();
                v.push(&alloc, PanicOnDrop(false));
                v.push(&alloc, PanicOnDrop(true));
                v.push(&alloc, PanicOnDrop(false));
                v.free(&alloc);
            });
        }));
        assert!(result.is_err());
        counting.assert_empty();
    }

    #[test]
    fn unmanaged_and_frame_vec_clone_slice_resize_iter_and_ord() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);

            let mut v = UnmanagedVec::<u32>::from_slice_in(&alloc, &[3, 1, 4, 1]);
            assert_eq!(v.as_slice(), &[3, 1, 4, 1]);

            let cloned = v.clone_in(&alloc);
            assert_eq!(v, cloned);
            assert_eq!(v.cmp(&cloned), Ordering::Equal);
            assert_eq!(v.partial_cmp(&cloned), Some(Ordering::Equal));

            let res_grow = v.try_resize(&alloc, 7, 9);
            assert_eq!(res_grow, Ok(()));
            assert_eq!(v.as_slice(), &[3, 1, 4, 1, 9, 9, 9]);
            assert!(PartialOrd::gt(&v, &cloned));
            assert!(PartialOrd::lt(&cloned, &v));

            // Shrink via resize drops tail without failing.
            let res_shrink = v.try_resize(&alloc, 2, 0);
            assert_eq!(res_shrink, Ok(()));
            assert_eq!(v.as_slice(), &[3, 1]);
            assert!(PartialOrd::lt(&v, &cloned));

            // Extend from exact-size iterator and filtered iterator (size_hint lower == 0).
            let res_ext = v.try_extend_from_iter(&alloc, 10u32..14);
            assert_eq!(res_ext, Ok(()));
            let res_filter = v.try_extend_from_iter(&alloc, (20u32..26).filter(|x| x % 2 == 0));
            assert_eq!(res_filter, Ok(()));
            assert_eq!(v.as_slice(), &[3, 1, 10, 11, 12, 13, 20, 22, 24]);

            // Empty slice & from_elem_in.
            let empty = UnmanagedVec::<u32>::from_slice_in(&alloc, &[]);
            assert!(empty.is_empty());
            assert_eq!(empty.capacity(), 0);
            let repeated = UnmanagedVec::<u32>::from_elem_in(&alloc, 7, 4);
            assert_eq!(repeated.as_slice(), &[7, 7, 7, 7]);

            empty.drop_with(&alloc);
            repeated.drop_with(&alloc);
            cloned.drop_with(&alloc);
            v.drop_with(&alloc);
        });
        counting.assert_empty();

        // Mirror checks on FrameVec (zero deallocations).
        let inline = Inline::<4096>::new();
        {
            let erased = Erased::new(NoDeallocBump(&inline));
            let arena = Arena::of_frame(&erased);
            let mut fv = FrameVec::<u32>::from_slice_in(&arena, &[2, 7, 1]);
            let fv_clone = fv.clone_in(&arena);
            assert_eq!(fv, fv_clone);
            assert_eq!(fv.cmp(&fv_clone), Ordering::Equal);

            fv.resize(&arena, 5, 8);
            assert_eq!(fv.as_slice(), &[2, 7, 1, 8, 8]);
            assert!(fv > fv_clone);

            fv.resize(&arena, 2, 0);
            fv.extend(&arena, (0u32..6).filter(|n| n % 2 == 1));
            assert_eq!(fv.as_slice(), &[2, 7, 1, 3, 5]);
        }
    }

    #[test]
    fn unmanaged_vec_free_elements_with_reverse_order_and_zero_leaks() {
        #[blaze::linear]
        struct NestedRecord<'id, 'log> {
            id: u32,
            items: UnmanagedVec<'id, u64>,
            order: &'log Cell<[u32; 4]>,
            pos: &'log Cell<usize>,
        }

        impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NestedRecord<'id, '_> {
            #[blaze::consumes]
            fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
                let mut arr = self.order.get();
                let idx = self.pos.get();
                if idx < arr.len() {
                    arr[idx] = self.id;
                    self.order.set(arr);
                    self.pos.set(idx + 1);
                }
                self.items.free(cx);
            }
        }

        let counting = Counting::new(TestHeap);
        let order = Cell::new([0u32; 4]);
        let pos = Cell::new(0usize);

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut outer: UnmanagedVec<'_, NestedRecord<'_, '_>> = UnmanagedVec::new();
            for id in 1u32..=4 {
                let mut items = UnmanagedVec::<u64>::new();
                for j in 0..u64::from(id) * 3 {
                    items.push(&alloc, j);
                }
                outer.push(&alloc, NestedRecord { id, items, order: &order, pos: &pos });
            }
            // Outer vector + 4 inner vectors = 5 live blocks.
            assert_eq!(counting.live(), 5);
            outer.free_elements_with(&alloc);
            assert_eq!(pos.get(), 4);
            assert_eq!(order.get(), [4, 3, 2, 1]);
            assert_eq!(counting.live(), 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn unmanaged_vec_ergonomics_every_failure_zero_leaks() {
        let res = every_failure(&TestHeap, |alloc| -> Result<(), AllocFailure> {
            with_brand(|brand| {
                let branded = BrandedAlloc::new(alloc, brand);
                let mut outer: UnmanagedVec<'_, UnmanagedVec<'_, u32>> = UnmanagedVec::new();
                let run = (|| -> Result<(), AllocFailure> {
                    let base = UnmanagedVec::<u32>::try_from_slice_in(&branded, &[1, 2, 3, 4])?;
                    let mut copy = match base.try_clone_in(&branded) {
                        Ok(c) => c,
                        Err(err) => {
                            base.free(&branded);
                            return Err(err);
                        }
                    };
                    let inner_res = (|| -> Result<(), AllocFailure> {
                        copy.try_resize(&branded, 10, 42)?;
                        copy.try_extend_from_iter(&branded, (100u32..112).filter(|n| n % 2 == 0))?;
                        Ok(())
                    })();
                    if let Err(err) = inner_res {
                        copy.free(&branded);
                        base.free(&branded);
                        return Err(err);
                    }
                    if let Err(refused) = outer.try_push(&branded, base) {
                        refused.value.free(&branded);
                        copy.free(&branded);
                        return Err(refused.why);
                    }
                    if let Err(refused) = outer.try_push(&branded, copy) {
                        refused.value.free(&branded);
                        return Err(refused.why);
                    }
                    Ok(())
                })();
                outer.free_elements_with(&branded);
                run
            })
        });
        assert!(res.is_ok(), "every allocation refusal must fail cleanly with zero leaks: {res:?}");
        if let Ok(events) = res {
            assert!(events >= 4, "expected multiple allocations/growths, saw {events}");
        }
    }
}
