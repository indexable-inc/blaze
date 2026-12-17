//! Shared index widths and raw storage for [`crate::cap::VecIdx`] and branded collections.
//!
//! `FrameVecIdx` binds storage to a bump arena. [`BrandedVecIdx`] binds growth
//! and teardown to one branded allocator. Neither stores an allocator.
//!
//! | Index | Size on 64-bit targets | Alignment | Maximum length |
//! |---|---|---|---|
//! | `u16` | 12 bytes | 4 | `u16::MAX` |
//! | `u32` | 16 bytes | 8 | `u32::MAX` |
//! | `usize` | 24 bytes | 8 | limited by the allocation layout |
//!
//! Overflow past `I::MAX` is always refused explicitly with [`AllocFailure::CapacityOverflow`],
//! never silently truncated.

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
#[cfg(test)]
use core::{fmt, iter::FusedIterator, mem::ManuallyDrop};
use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    hash::{Hash, Hasher},
    marker::PhantomData,
    mem::DropGuard,
    ops::{Deref, DerefMut, Index, IndexMut},
    ptr::{self, NonNull},
    slice::{self, SliceIndex},
};

use crate::{
    blaze_int::Cast,
    brand::{Brand, BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    raw::{growth_capacity, is_zst},
    spec::CloneSlice,
    vec::Refused,
};

mod private {
    pub trait Sealed {}
}

/// 4-byte-aligned non-null pointer used by `I = u16`.
///
/// Storing `NonNull<T>` at 4-byte alignment eliminates the 4 bytes of tail padding after two
/// `u16` fields, keeping the vector at **12 bytes** so a vector and a `u32` tag
/// pack into **16 bytes** total while preserving pointer provenance and the `NonNull` niche.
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
pub trait PtrRepr<T, Storage>: Copy + private::Sealed {
    /// Erase only after choosing a dangling pointer aligned for T.
    const DANGLING: Storage;

    fn from_non_null(ptr: NonNull<T>) -> Storage;
    fn into_non_null(ptr: Storage) -> NonNull<T>;
}

impl<T> PtrRepr<T, NonNull<()>> for NonNull<T> {
    const DANGLING: NonNull<()> = NonNull::<T>::dangling().cast();

    #[inline(always)]
    fn from_non_null(ptr: NonNull<T>) -> NonNull<()> {
        ptr.cast()
    }

    #[inline(always)]
    fn into_non_null(ptr: NonNull<()>) -> NonNull<T> {
        ptr.cast()
    }
}

impl<T> PtrRepr<T, Align4NonNull<()>> for Align4NonNull<T> {
    const DANGLING: Align4NonNull<()> = Align4NonNull(NonNull::<T>::dangling().cast());

    #[inline(always)]
    fn from_non_null(ptr: NonNull<T>) -> Align4NonNull<()> {
        Align4NonNull(ptr.cast())
    }

    #[inline(always)]
    fn into_non_null(ptr: Align4NonNull<()>) -> NonNull<T> {
        // Copy the packed field by value. Packing affects only the pointer's
        // storage, never the address or alignment of its pointee (including ZSTs).
        ptr.0.cast()
    }
}

/// Sealed length/capacity index width for capability and branded vectors.
///
/// Implemented for [`u16`], [`u32`] (default), and [`usize`].
pub trait LenIdx: Copy + Eq + Ord + private::Sealed {
    /// Pointer representation matched to this index width's alignment.
    type Ptr<T>: PtrRepr<T, Self::Ptr<()>>;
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
    const MAX_USIZE: usize = Cast::<u16, usize>::widen(u16::MAX);

    #[inline(always)]
    fn to_usize(self) -> usize {
        usize::from(self)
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
    const MAX_USIZE: usize = Cast::<u32, usize>::widen(u32::MAX);

    #[inline(always)]
    fn to_usize(self) -> usize {
        Cast::<u32, usize>::widen(self)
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

/// Shared raw storage (`ptr`, `len`, `cap`) for capability and branded vectors.
///
/// Has **no `Drop` impl** so [`BrandedVecIdx`] stays purely `#[blaze::linear]` with zero drop glue,
/// while `_owns: PhantomData<T>` declares ownership of `T` for dropck on [`FrameVecIdx`].
///
/// # Invariants
///
/// - For zero-sized `T`: `cap == I::MAX`, `ptr` is dangling and aligned, and nothing is ever
///   allocated.
/// - For non-ZST `T` with `cap == 0`: `len == 0`, `ptr` is dangling and aligned, and nothing is
///   allocated.
/// - Otherwise `ptr` points to a block allocated by the matching branded allocator/arena for
///   `Layout::array::<T>(cap.to_usize())`, `len <= cap`, and slots `0..len` hold initialized `T`s.
#[blaze::covariant(T)]
pub(crate) struct RawParts<T, I: LenIdx> {
    // A projection I::Ptr<T> is invariant in T. Only the owning PhantomData<T>
    // should constrain T here, so shared reads can shorten element lifetimes.
    pub(crate) ptr: I::Ptr<()>,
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
        I::Ptr::<T>::into_non_null(self.ptr)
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
    fn plan_grow(&self, additional: usize, exact: bool) -> Result<(I, Layout), AllocFailure> {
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
            growth_capacity::<T>(self.capacity(), required).min(I::MAX_USIZE)
        };
        let layout = Layout::array::<T>(target).map_err(|_| overflow)?;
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
        // SAFETY: the pointer is aligned and non-null even when empty. The
        // initialized prefix of `len()` elements is exclusively borrowed here.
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
            // SAFETY: distinct in-bounds indices have disjoint byte ranges (both empty
            // for ZSTs). Move the last value into the vacated slot before shortening.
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
        // Even an exact request within spare capacity must never pass a
        // smaller layout to Allocator::grow or allocate for a ZST.
        if !self.needs_to_grow(additional) {
            return Ok(());
        }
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

    /// Grows a full or undersized buffer without returning the old block to an allocator.
    /// Requests that fit in spare capacity are a no-op.
    ///
    /// # Safety
    /// Any current block must be arena storage live for `'id`. Leave all backing
    /// blocks to their arenas.
    #[cold]
    #[inline(never)]
    pub(crate) unsafe fn try_grow_in_bump<'id, A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        if !self.needs_to_grow(additional) {
            return Ok(());
        }
        let (new_cap, new_layout) = self.plan_grow(additional, exact)?;
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout: new_layout };
        // The newest block of the arena grows where it lies: the bytes stay, nothing is copied
        // and no old block is left behind (`Arena`'s point 1).
        if let Some(old) = self.current_layout() {
            // SAFETY: `ptr` is this vector's block of `old` (`current_layout` is `Some` only for
            // a sized `T` with `cap > 0`, so `old.size() > 0`), from an arena live for `'id`
            // (the brand), owned by `&mut self`; `new_layout` is `Layout::array::<T>` too, so the
            // same alignment, and of more elements, so no smaller.
            let grown = unsafe { arena.try_extend_top(self.ptr_non_null().cast(), old, new_layout) };
            if let Some(block) = grown.map_err(|_| refused)? {
                // The first `old.size()` bytes are the old block's (`try_extend_top`), so slots
                // `0..len` still hold the values; the arena's pointer is the one used from here.
                self.ptr = I::Ptr::<T>::from_non_null(block.cast());
                self.cap = new_cap;
                return Ok(());
            }
        }
        // Allocate a fresh slice from the bump arena; never call `deallocate` on the old slice.
        let block = arena.inner().allocate(new_layout).map_err(|_| refused)?;
        let new_ptr: NonNull<T> = block.cast();
        let len = self.len();
        if len > 0 {
            // SAFETY: `self.as_ptr()` holds `len` initialized `T`s; `new_ptr` is a freshly
            // allocated non-overlapping block with room for `new_cap >= len` elements.
            unsafe { ptr::copy_nonoverlapping(self.as_ptr(), new_ptr.as_ptr(), len) };
        }
        self.ptr = I::Ptr::<T>::from_non_null(new_ptr);
        self.cap = new_cap;
        Ok(())
    }

    /// Appends `value`, returning `Err(Refused { value, why })` if growing fails.
    ///
    /// # Safety
    /// Any current block must be arena storage live for `'id`. The caller must
    /// preserve this lifetime and leave all backing blocks to their arenas.
    #[inline]
    pub(crate) unsafe fn try_push_in_bump<'id, A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        value: T,
    ) -> Result<(), Refused<T>> {
        if self.len == self.cap {
            // SAFETY: the caller guarantees the block lives for the arena borrow,
            // and a full buffer needs one additional slot.
            if let Err(why) = unsafe { self.try_grow_in_bump(arena, 1, false) } {
                return Err(Refused { value, why });
            }
        }
        // SAFETY: `self.len < self.cap` now holds.
        unsafe { self.push_unchecked(value) };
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
    /// `other` does not overlap the slots past `self.len()`.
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

/// Branded unmanaged bump-arena vector (`16` bytes for `I = u32`, `12` bytes for `I = u16`, `24` bytes
/// for `I = usize`).
///
/// Allocates from a [`BrandedBump<'id, A>`] arena whose backing storage is reclaimed in O(1) on
/// reset or drop. Growth allocates a fresh slice and copies elements without deallocating the old
/// bump slice. Dropping a `FrameVecIdx` runs element destructors only (elided for non-`Drop` types)
/// and performs **zero `deallocate` calls**.
pub(crate) struct FrameVecIdx<'id, T, I: LenIdx> {
    raw: RawParts<T, I>,
    _brand: PhantomData<Brand<'id>>,
}

// SAFETY: `FrameVecIdx` uniquely owns its initialized `T` elements (`T: Send`) and holds no allocator
// reference; its `Drop` only drops `T` elements.
unsafe impl<T: Send, I: LenIdx> Send for FrameVecIdx<'_, T, I> {}
// SAFETY: a shared `&FrameVecIdx` exposes only `&[T]` (`T: Sync`).
unsafe impl<T: Sync, I: LenIdx> Sync for FrameVecIdx<'_, T, I> {}

// Only the linear vector marks element-preserving mutable receivers with #[blaze::consumes].
macro_rules! branded_vec_methods {
    ($grant:ident, $accessor:ident $(, extra: $extra_attr:meta)?; $($attr:tt)*) => {
        #[inline]
        pub fn len(&self) -> usize {
            self.raw.len()
        }

        #[inline]
        pub fn is_empty(&self) -> bool {
            self.raw.len == I::ZERO
        }

        /// Capacity in elements (`I::MAX` for zero-sized `T`).
        $(#[$extra_attr])?
        #[inline]
        pub fn capacity(&self) -> usize {
            self.raw.capacity()
        }

        $(#[$extra_attr])?
        #[inline]
        pub fn as_mut_ptr($($attr)* &mut self) -> *mut T {
            self.raw.as_mut_ptr()
        }

        #[inline]
        pub fn as_slice(&self) -> &[T] {
            self.raw.as_slice()
        }

        #[inline]
        pub fn as_mut_slice($($attr)* &mut self) -> &mut [T] {
            self.raw.as_mut_slice()
        }

        /// Removes and returns the last element, or `None` if empty.
        $(#[$extra_attr])?
        #[blaze::cost(O(1))]
        #[inline]
        pub fn pop($($attr)* &mut self) -> Option<T> {
            self.raw.pop()
        }

        /// Drops all elements, resetting `len` to 0 while retaining capacity.
        $(#[$extra_attr])?
        #[inline]
        pub fn clear(&mut self) {
            self.truncate(0);
        }

        /// Shortens the vector to `len`, dropping excess elements in place.
        $(#[$extra_attr])?
        #[inline]
        pub fn truncate(&mut self, len: usize) {
            self.raw.truncate(len);
        }

        /// Truncate or append clones of `value`, moving `value` into the final slot.
        /// Allocation failure leaves the vector unchanged. If cloning panics, the
        /// successfully appended elements remain in the vector.
        pub fn try_resize<A: Allocator>(
            &mut self,
            alloc: &$grant<'id, A>,
            new_len: usize,
            value: T,
        ) -> Result<(), AllocFailure>
        where
            T: Clone,
        {
            let len = self.len();
            if new_len <= len {
                self.raw.truncate(new_len);
                return Ok(());
            }
            let more = new_len - len;
            self.try_reserve(alloc, more)?;
            // SAFETY: `try_reserve` made room for `more` past `len`.
            unsafe { self.raw.extend_elem_unchecked(value, more) };
            Ok(())
        }

        /// Like [`Self::try_resize`], panicking with the allocator's name on refusal.
        #[inline]
        #[track_caller]
        pub fn resize<A: Allocator>(&mut self, alloc: &$grant<'id, A>, new_len: usize, value: T)
        where
            T: Clone,
        {
            if let Err(failure) = self.try_resize(alloc, new_len, value) {
                fail_in(failure, alloc.$accessor());
            }
        }
    };
}

impl<'id, T, I: LenIdx> FrameVecIdx<'id, T, I> {
    /// Creates an empty `FrameVecIdx` with zero allocations (needs no arena handle).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawParts::new(), _brand: PhantomData }
    }

    /// Creates an empty `FrameVecIdx` with room for at least `capacity` elements in `arena`.
    #[cfg(test)]
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'id, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        let mut vec = Self::new();
        vec.try_reserve_exact(arena, capacity)?;
        Ok(vec)
    }

    /// Creates an empty `FrameVecIdx` with room for at least `capacity` elements; panics with
    /// [`AllocFailure`], naming the arena, on overflow or OOM.
    #[cfg(test)]
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'id, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(arena, capacity) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    branded_vec_methods!(BrandedBump, inner, extra: cfg(test););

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

    /// [`FrameVecIdx::try_reserve`], panicking with [`AllocFailure`], naming the arena, on overflow
    /// or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, arena: &BrandedBump<'id, A>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// Reserves room for at least `additional` more elements without exponential over-allocation.
    #[cfg(test)]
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

    #[inline]
    fn try_grow_cold<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        // SAFETY: the brand keeps this arena block live for `'id`. Every caller
        // has checked that the requested growth exceeds the spare capacity.
        unsafe { self.raw.try_grow_in_bump(arena, additional, exact) }
    }

    /// Appends `value`, returning `Err(Refused { value, why })` if growing fails.
    #[cfg(test)]
    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'id, A>,
        value: T,
    ) -> Result<(), Refused<T>> {
        // SAFETY: the brand keeps every block live for `'id` and Drop only drops elements.
        unsafe { self.raw.try_push_in_bump(arena, value) }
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
}

#[cfg(test)]
impl<'id, T, I: LenIdx> Default for FrameVecIdx<'id, T, I> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// SAFETY: `RawParts::_owns: PhantomData<T>` preserves drop checking for owned elements
// that need drop glue. We only drop the initialized prefix, without inspecting any
// borrowed data in `T`. Only `T` has `may_dangle` because the arena backing the
// prefix must remain live through destruction via `'id` (see `Arena`'s point 4).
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

impl_vec_slice_traits!(LenIdx, FrameVecIdx<'_, T, I>, FrameVecIdx<'_, U, J>);
#[cfg(test)]
impl_vec_index!(FrameVecIdx<'_, T, I>);
#[cfg(test)]
impl_vec_ref_iter!(LenIdx, FrameVecIdx<'_, T, I>);

/// Branded, linear, heap-backed vector (`16` bytes for `I = u32`, `12` bytes for `I = u16`,
/// `24` bytes for `I = usize`).
///
/// Stores **no allocator** and has **no `Drop` impl**. Use [`BrandedAlloc::scope`] and the
/// supplied allocator for all growth and explicit teardown via [`Self::free`],
/// [`Self::free_elements_with`] or [`DropWith::drop_with`]. The scope keeps the original
/// allocator live for every access, including reads.
#[blaze::linear]
pub struct BrandedVecIdx<'id, T, I: LenIdx> {
    raw: RawParts<T, I>,
    _brand: PhantomData<Brand<'id>>,
}

// SAFETY: `BrandedVecIdx` uniquely owns its initialized `T` elements (`T: Send`) and backing
// buffer; any subsequent allocation or free still requires `&BrandedAlloc<'id, A>` for `'id`.
unsafe impl<T: Send, I: LenIdx> Send for BrandedVecIdx<'_, T, I> {}
// SAFETY: a shared `&BrandedVecIdx` exposes only `&[T]` (`T: Sync`).
unsafe impl<T: Sync, I: LenIdx> Sync for BrandedVecIdx<'_, T, I> {}

impl<'id, T, I: LenIdx> Default for BrandedVecIdx<'id, T, I> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<'id, T, I: LenIdx> BrandedVecIdx<'id, T, I> {
    /// Creates an empty `BrandedVecIdx` with zero allocations (needs no allocator handle).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawParts::new(), _brand: PhantomData }
    }

    /// Creates an empty `BrandedVecIdx` with room for at least `capacity` elements in `alloc`.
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

    /// Like [`Self::try_with_capacity_in`], panicking on overflow or allocation failure.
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

    /// Creates a `BrandedVecIdx` containing `n` clones of `value` in `alloc`.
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
        // the linear `BrandedVecIdx` through generic `core::mem::DropGuard`.
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc.alloc()` via `try_with_capacity_in`.
            unsafe { raw.free_in(alloc.alloc()) };
        });
        // SAFETY: `guard` is empty and has capacity >= `n`.
        unsafe { guard.extend_elem_unchecked(value, n) };
        Ok(Self { raw: DropGuard::dismiss(guard), _brand: PhantomData })
    }

    /// Like [`Self::try_from_elem_in`], panicking on overflow or allocation failure.
    #[track_caller]
    pub fn from_elem_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, value: T, n: usize) -> Self
    where
        T: Clone,
    {
        match Self::try_from_elem_in(alloc, value, n) {
            Ok(vec) => vec,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Creates a `BrandedVecIdx` containing clones of `slice` in `alloc`.
    pub fn try_from_slice_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        slice: &[T],
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let raw = Self::try_with_capacity_in(alloc, slice.len())?.into_raw();
        // `RawParts` is non-linear: free the partial buffer if `T::clone` unwinds without passing
        // the linear `BrandedVecIdx` through generic `core::mem::DropGuard`.
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc.alloc()` via `try_with_capacity_in`.
            unsafe { raw.free_in(alloc.alloc()) };
        });
        // SAFETY: `try_with_capacity_in` ensured room for at least `slice.len()` elements.
        unsafe { guard.extend_from_slice_unchecked(slice) };
        Ok(Self { raw: DropGuard::dismiss(guard), _brand: PhantomData })
    }

    /// Creates a `BrandedVecIdx` containing clones of `slice` in `alloc`; panics with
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

    /// Clones `self` into a fresh `BrandedVecIdx` backed by `alloc`.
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

    /// Clone into fresh storage in this scope, panicking on allocation failure.
    #[inline]
    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self
    where
        T: Clone,
    {
        Self::from_slice_in(alloc, self.as_slice())
    }

    branded_vec_methods!(BrandedAlloc, alloc; #[blaze::consumes]);

    /// Borrow one element without shadowing range access through slice `get_mut`.
    #[inline]
    pub fn get_mut_at(#[blaze::consumes] &mut self, index: usize) -> Option<&mut T> {
        self.as_mut_slice().get_mut(index)
    }

    /// Return the element at `index`, shifting later elements left.
    #[inline]
    #[track_caller]
    pub fn remove_shift(#[blaze::consumes] &mut self, index: usize) -> T {
        self.raw.remove_shift(index)
    }

    /// Return the element at `index`, filling its slot with the last element.
    #[inline]
    pub fn remove_swap(#[blaze::consumes] &mut self, index: usize) -> T {
        self.raw.remove_swap(index)
    }

    /// Mutable reference to the last element, or `None` if empty (preserves linear elements).
    #[inline]
    pub fn last_mut(#[blaze::consumes] &mut self) -> Option<&mut T> {
        self.raw.as_mut_slice().last_mut()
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

    /// [`BrandedVecIdx::try_reserve`], panicking with [`AllocFailure`], naming the allocator, on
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

    /// Like [`Self::try_reserve_exact`], panicking on overflow or allocation failure.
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
        // SAFETY: RawParts records the block's layout. BrandedAlloc::scope binds
        // `'id` to the allocator that owns the block.
        unsafe { self.raw.try_grow_in(alloc.alloc(), additional, exact) }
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

    /// Reset to empty before dropping elements and releasing the previous buffer.
    /// For nested linear owners, use [`Self::clear_elements_with`] or [`Self::free_elements_with`].
    #[inline]
    pub fn clear_and_free<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) {
        crate::replace_linear(self, Self::new()).free(alloc);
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
                // SAFETY: after decrement, slot `remaining` is the last initialized
                // slot not yet moved out. The vector itself already counts none.
                let elem = unsafe { ptr.add(remaining).read() };
                f(elem, alloc);
            }
        });
        while guard.0 > 0 {
            guard.0 -= 1;
            // SAFETY: decrementing the nonzero prefix length selects its last
            // initialized element and excludes it from the unwind drain.
            let elem = unsafe { ptr.add(guard.0).read() };
            (guard.1)(elem, alloc);
        }
        DropGuard::dismiss(guard);
    }

    /// Consumes the vector, dropping all initialized elements and freeing its backing block in
    /// `alloc` (even if an element's destructor unwinds).
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        // SAFETY: the single live allocator binding for `'id` supplies the block's
        // owner. Consuming self transfers sole ownership of the block to free_in.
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
    pub fn free_elements_with<'a, A: Allocator>(self, alloc: &'a BrandedAlloc<'id, A>)
    where
        T: DropWith<&'a BrandedAlloc<'id, A>>,
    {
        self.drop_with_each(alloc, alloc);
    }
}

impl<'a, 'id, T, I: LenIdx, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for BrandedVecIdx<'id, T, I>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl_vec_slice_traits!(LenIdx, BrandedVecIdx<'_, T, I>, BrandedVecIdx<'_, U, J>);
impl_vec_index!(BrandedVecIdx<'_, T, I>);
impl_vec_ref_iter!(LenIdx, BrandedVecIdx<'_, T, I>);

/// Growing methods borrow the arena. Removal and retention only move or drop elements.
#[cfg(test)]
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
        if self.raw.len == self.raw.cap {
            if let Err(why) = self.try_grow_cold(arena, 1, false) {
                return Err(Refused { value, why });
            }
        }
        let base = self.as_mut_ptr();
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

    /// Removes and returns the element at `index`, shifting the rest left.
    ///
    /// # Panics
    ///
    /// When `index >= len`.
    #[track_caller]
    pub fn remove_shift(&mut self, index: usize) -> T {
        if crate::plant::on(crate::plant::Plant::FrameRemoveSwaps) {
            return self.raw.remove_swap(index);
        }
        self.raw.remove_shift(index)
    }

    /// Keeps the elements `keep` accepts, in order, dropping the rest.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.retain_mut(|value| keep(value));
    }

    /// [`FrameVecIdx::retain`], `keep` given each element to change.
    pub fn retain_mut(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        let original = self.len();
        if original == 0 {
            return;
        }
        let base = self.as_mut_ptr();
        // Counted empty while it runs: a `keep` or a drop that panics leaves the guard to close
        // the gap and count what is kept, never a slot dropped twice or a hole counted.
        self.raw.len = I::ZERO;
        let mut walk =
            DropGuard::new(Retain { len: &mut self.raw.len, processed: 0, deleted: 0, original }, |walk| {
                // SAFETY: this exclusive walk never reallocates. At each call to user
                // code the counters exclude exactly the dropped or moved slots,
                // and no element borrow survives the predicate's return or unwind.
                unsafe { walk.close(base) };
            });
        while walk.processed < original {
            // SAFETY: `processed < original`: the slot holds a value not yet looked at, lent
            // alone (the guard holds only the length).
            let cur: *mut T = unsafe { base.add(walk.processed) };
            // SAFETY: `cur` points at the initialized, unprocessed slot. The guard
            // borrows only the length, so the predicate has exclusive element access.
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

    /// The elements as a slice that lives as long as the arena borrow: the vector is
    /// consumed, its block left to the arena (which frees it in bulk). The elements must
    /// need no drop because the slice has no owner to run their destructors.
    #[inline]
    pub fn into_slice(self) -> &'id mut [T] {
        const { assert!(!core::mem::needs_drop::<T>(), "FrameVecIdx::into_slice requires elements without drop glue") };
        let this = ManuallyDrop::new(self);
        // SAFETY: slots `0..len` hold initialized values; the block is the arena's, live for
        // `'id` (`Arena`'s points 1 to 4: the vector grew only through an `Arena<'id>`, and no
        // arena container frees), and the one owner is consumed here without its drop, which a
        // `T` that needs no drop does not need. An empty vector's pointer is dangling and
        // aligned, a valid empty slice.
        unsafe { slice::from_raw_parts_mut(this.raw.ptr_non_null().as_ptr(), this.raw.len()) }
    }
}

/// A [`FrameVecIdx`] taken by value: its elements, front first (or back first), each moved out
/// once. Dropping it drops the ones not taken; it frees nothing (the block is the arena's).
#[cfg(test)]
pub(crate) struct IntoIter<'id, T> {
    base: NonNull<T>,
    /// The elements not yet taken: `next..end`.
    next: usize,
    end: usize,
    _brand: Brand<'id>,
    _owns: PhantomData<T>,
}

// SAFETY: an `IntoIter` owns the elements not yet taken, as the `FrameVecIdx` it was did.
#[cfg(test)]
unsafe impl<T: Send> Send for IntoIter<'_, T> {}
// SAFETY: `&IntoIter` reaches only `&[T]` (`as_slice`).
#[cfg(test)]
unsafe impl<T: Sync> Sync for IntoIter<'_, T> {}

#[cfg(test)]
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

#[cfg(test)]
impl<T> IntoIter<'_, T> {
    /// The elements not yet taken.
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: slots `next..end` hold values not yet taken.
        unsafe { slice::from_raw_parts(self.base.as_ptr().add(self.next), self.end - self.next) }
    }
}

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
impl<T> ExactSizeIterator for IntoIter<'_, T> {}
#[cfg(test)]
impl<T> FusedIterator for IntoIter<'_, T> {}

#[cfg(test)]
impl<T: fmt::Debug> fmt::Debug for IntoIter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

// Not `may_dangle` in `'id`: the elements sit in the arena borrowed for `'id`, and dropping them
// reads that memory (`Arena`'s point 4, as for `FrameVecIdx`).
#[cfg(test)]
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

/// [`FrameVecIdx::retain_mut`]'s walk: `processed` slots looked at, `deleted` of them removed.
#[cfg(test)]
struct Retain<'l, I: LenIdx> {
    len: &'l mut I,
    processed: usize,
    deleted: usize,
    original: usize,
}

#[cfg(test)]
impl<I: LenIdx> Retain<'_, I> {
    /// Moves the slots not yet looked at down over the holes, and counts what is kept.
    ///
    /// # Safety
    /// `base` must exclusively cover the original vector, with `deleted <= processed <= original`.
    /// The first `processed - deleted` slots and the suffix from `processed` must be
    /// initialized, separated by exactly `deleted` holes.
    unsafe fn close<T>(self, base: *mut T) {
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

// Compile-time hardware-floor layout proofs (64-bit targets).
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<Brand<'_>>() == 0);
    // Compact I = u32: strictly 16 bytes (2 ARM64 registers), Option niche = 16 bytes.
    assert!(size_of::<FrameVecIdx<'_, u64, u32>>() == 16);
    assert!(size_of::<Option<FrameVecIdx<'_, u64, u32>>>() == 16);
    assert!(size_of::<BrandedVecIdx<'_, u64, u32>>() == 16);
    assert!(size_of::<Option<BrandedVecIdx<'_, u64, u32>>>() == 16);
    // Small I = u16: strictly 12 bytes (align 4), packs with u32 tag into 16 bytes total!
    assert!(size_of::<FrameVecIdx<'_, u64, u16>>() == 12);
    assert!(size_of::<Option<FrameVecIdx<'_, u64, u16>>>() == 12);
    assert!(size_of::<BrandedVecIdx<'_, u64, u16>>() == 12);
    assert!(size_of::<Option<BrandedVecIdx<'_, u64, u16>>>() == 12);
    assert!(size_of::<(u32, FrameVecIdx<'_, u64, u16>)>() == 16);
    assert!(size_of::<(u32, BrandedVecIdx<'_, u64, u16>)>() == 16);
    // Large I = usize: 24 bytes, Option niche = 24 bytes.
    assert!(size_of::<FrameVecIdx<'_, u64, usize>>() == 24);
    assert!(size_of::<Option<FrameVecIdx<'_, u64, usize>>>() == 24);
    assert!(size_of::<BrandedVecIdx<'_, u64, usize>>() == 24);
    assert!(size_of::<Option<BrandedVecIdx<'_, u64, usize>>>() == 24);
};

#[cfg(test)]
mod tests {
    use core::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::{BrandedAlloc, BrandedVecIdx, DropWith};
    use crate::testing::{Counting, TestHeap};

    #[test]
    fn nested_allocator_scopes_copy_values_between_allocators() {
        let first = Counting::new(TestHeap);
        let second = Counting::new(TestHeap);
        let result = BrandedAlloc::scope(&first, |outer| {
            let source = BrandedVecIdx::<u32, u16>::from_slice_in(outer, &[10, 20]);
            let result = BrandedAlloc::scope(&second, |inner| {
                let mut copy = BrandedVecIdx::<u32, u16>::from_slice_in(inner, source.as_slice());
                copy.push(inner, 30);
                let sum = copy.as_slice().iter().copied().sum::<u32>();
                copy.drop_with(inner);
                sum
            });
            second.assert_empty();
            assert_eq!(source.as_slice(), &[10, 20]);
            source.free(outer);
            result
        });
        assert_eq!(result, 60);
        first.assert_empty();
    }

    #[test]
    fn scoped_free_finishes_reverse_teardown_after_panic() {
        struct Item<'a> {
            digit: u32,
            order: &'a Cell<u32>,
        }

        impl<'a, 'id, A> DropWith<&'a BrandedAlloc<'id, A>> for Item<'_> {
            #[blaze::consumes]
            fn drop_with(self, _alloc: &'a BrandedAlloc<'id, A>) {
                self.order.set(self.order.get() * 10 + self.digit);
                if self.digit == 2 {
                    panic!("mid-teardown panic");
                }
            }
        }

        let counting = Counting::new(TestHeap);
        let order = Cell::new(0);
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            BrandedAlloc::scope(&counting, |alloc| {
                let mut items = BrandedVecIdx::<_, u32>::new();
                for digit in 1..=3 {
                    items.push(alloc, Item { digit, order: &order });
                }
                items.free_elements_with(alloc);
            });
        }));
        assert!(panicked.is_err());
        assert_eq!(order.get(), 321);
        counting.assert_empty();
    }
}
