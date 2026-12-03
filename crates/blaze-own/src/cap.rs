//! Capability-threaded (`using alloc: Alloc<'_>`) zero-stored-allocator containers
//! (`docs/plan/design/using-alloc-unification.md`, Option A Wave 1).
//!
//! Every container here stores **zero allocator bytes** and delegates raw buffer storage directly to
//! [`crate::frame_vec::RawParts`] (Rule 30: one concept, one home):
//!
//! | type | `I` | size (64-bit) | `Option<Self>` | notes |
//! |---|---|---|---|---|
//! | [`Vec<T>`] / [`String`] | `usize` | **24 B** (`3 * usize`) | **24 B** (`NonNull` niche) | zero stored allocator; drop-in 3-word layout |
//! | [`CompactVec<T>`] / [`CompactString`] | `u32` | **16 B** | **16 B** | 2 AAPCS64 registers, 4 per cache line |
//! | [`SmallVec<T>`] / [`SmallString`] | `u16` | **12 B** (align 4) | **12 B** | packs `(u32, SmallVec<T>)` into **16 B** |
//! | [`Box<T>`] | — | **8 B** (`1 * usize`) | **8 B** | single owned heap/arena value |
//!
//! Every allocating or growing method declares `using alloc: Alloc<'_>` with **zero ambient global
//! heap** and **zero thread-local storage**. Callers supply the capability via `using alloc: Alloc<'_>`
//! (or `using (alloc: Alloc<'_>)`), `with alloc = ... { ... }`, or `region tmp = ...;` using any
//! [`Provide<'_, Alloc<'_>>`](crate::Provide) allocator (`Frame`, `Arena`, `Heap`, `Erased<A>`,
//! `Bump`, `SharedAlloc`).
//!
//! All types are `#[blaze::linear]` and implement:
//! - [`DropWith<Alloc<'_>>`] (drops elements and deallocates the backing block),
//! - [`DropWith<Bump<'_>>`] and [`DropWith<Arena<'_>>`] (drops elements with **zero `deallocate`
//!   calls**, eliding to **0 instructions** for `!needs_drop::<T>()` under `#[blaze::bump_alloc]`).

use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
    mem::{DropGuard, size_of},
    ops::{Deref, DerefMut, Index, IndexMut},
    ptr::{self, NonNull},
    slice::SliceIndex,
    str,
};

use crate::{
    Alloc, Arena, Bump, DropWith, LenIdx,
    error::{AllocFailure, fail_in},
    frame_vec::{PtrRepr, RawParts},
    vec::Refused,
};

/// Zero-stored-allocator capability-threaded vector parameterized by index width `I: LenIdx`.
///
/// Use the fixed-width aliases so `Vec::new()` infers `I` with zero turbofish:
/// - [`Vec<T>`] (`I = usize`, `3 * size_of::<usize>()` = 24 B on 64-bit),
/// - [`CompactVec<T>`] (`I = u32`, 16 B),
/// - [`SmallVec<T>`] (`I = u16`, 12 B).
#[blaze::linear]
pub struct VecIdx<T, I: LenIdx> {
    raw: RawParts<T, I>,
}

/// Canonical 3-word zero-stored-allocator vector (`size_of::<Vec<T>>() == 3 * size_of::<usize>()`).
pub type Vec<T> = VecIdx<T, usize>;

/// Compact 16-byte zero-stored-allocator vector (`u32` len/cap, up to `u32::MAX` elements).
pub type CompactVec<T> = VecIdx<T, u32>;

/// Small 12-byte (align 4) zero-stored-allocator vector (`u16` len/cap, up to `65,535` elements).
pub type SmallVec<T> = VecIdx<T, u16>;

// Compile-time layout proofs: zero stored allocator overhead, NonNull niche preserved.
const _: () = assert!(size_of::<Vec<u8>>() == 3 * size_of::<usize>());
const _: () = assert!(size_of::<Option<Vec<u8>>>() == 3 * size_of::<usize>());
const _: () = assert!(size_of::<Vec<u64>>() == 3 * size_of::<usize>());
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<CompactVec<u8>>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<CompactVec<u8>>>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<SmallVec<u8>>() == 12);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<(u32, SmallVec<u8>)>() == 16);

// SAFETY: `VecIdx` uniquely owns its initialized `T` elements (`T: Send`) and stores no allocator.
unsafe impl<T: Send, I: LenIdx> Send for VecIdx<T, I> {}
// SAFETY: `&VecIdx<T, I>` exposes only `&[T]` (`T: Sync`).
unsafe impl<T: Sync, I: LenIdx> Sync for VecIdx<T, I> {}

impl<T, I: LenIdx> VecIdx<T, I> {
    /// Creates an empty vector with zero allocations (requires no `Alloc` capability).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawParts::new() }
    }

    /// Creates an empty vector with room for at least `capacity` elements from the active
    /// `using alloc: Alloc<'_>` capability.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut vec = Self::new();
        match vec.try_reserve_exact(capacity) {
            Ok(()) => Ok(vec),
            Err(failure) => {
                vec.free();
                Err(failure)
            }
        }
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        let mut vec = Self::new();
        if let Err(failure) = vec.try_reserve_exact(capacity) {
            vec.free();
            fail_in(failure, &alloc);
        }
        vec
    }

    /// Creates a vector containing clones of `slice` in the active `using alloc: Alloc<'_>`.
    pub fn try_from_slice(slice: &[T]) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let mut raw = RawParts::new();
        if raw.needs_to_grow(slice.len()) {
            // SAFETY: `raw` is empty (no prior block).
            unsafe { raw.try_grow_in(&alloc, slice.len(), true)? };
        }
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc` above.
            unsafe { raw.free_in(&alloc) };
        });
        // SAFETY: `try_grow_in` reserved at least `slice.len()` elements.
        unsafe { guard.extend_from_slice_unchecked(slice) };
        Ok(Self { raw: DropGuard::dismiss(guard) })
    }

    /// [`Self::try_from_slice`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_slice(slice: &[T]) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let mut raw = RawParts::new();
        if raw.needs_to_grow(slice.len()) {
            // SAFETY: `raw` is empty (no prior block).
            if let Err(failure) = unsafe { raw.try_grow_in(&alloc, slice.len(), true) } {
                fail_in(failure, &alloc);
            }
        }
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc` above.
            unsafe { raw.free_in(&alloc) };
        });
        // SAFETY: `try_grow_in` reserved at least `slice.len()` elements.
        unsafe { guard.extend_from_slice_unchecked(slice) };
        Self { raw: DropGuard::dismiss(guard) }
    }

    /// Creates a vector containing `n` clones of `value` in the active `using alloc: Alloc<'_>`.
    pub fn try_from_elem(value: T, n: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let mut raw = RawParts::new();
        if raw.needs_to_grow(n) {
            // SAFETY: `raw` is empty (no prior block).
            unsafe { raw.try_grow_in(&alloc, n, true)? };
        }
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc` above.
            unsafe { raw.free_in(&alloc) };
        });
        // SAFETY: `guard` is empty and has capacity >= `n`.
        unsafe { guard.extend_elem_unchecked(value, n) };
        Ok(Self { raw: DropGuard::dismiss(guard) })
    }

    /// [`Self::try_from_elem`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_elem(value: T, n: usize) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let mut raw = RawParts::new();
        if raw.needs_to_grow(n) {
            // SAFETY: `raw` is empty (no prior block).
            if let Err(failure) = unsafe { raw.try_grow_in(&alloc, n, true) } {
                fail_in(failure, &alloc);
            }
        }
        let mut guard = DropGuard::new(raw, |raw| {
            // SAFETY: `raw` was allocated by `alloc` above.
            unsafe { raw.free_in(&alloc) };
        });
        // SAFETY: `guard` is empty and has capacity >= `n`.
        unsafe { guard.extend_elem_unchecked(value, n) };
        Self { raw: DropGuard::dismiss(guard) }
    }

    #[inline]
    #[blaze::consumes]
    fn into_raw(self) -> RawParts<T, I> {
        let Self { raw } = self;
        raw
    }

    /// Number of initialized elements.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    /// Returns `true` if the vector contains no elements.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.raw.len() == 0
    }

    /// Number of elements the current backing buffer can hold without reallocating.
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    /// Raw pointer to the backing buffer (dangling aligned pointer when empty or ZST).
    #[inline(always)]
    pub fn as_ptr(&self) -> *const T {
        self.raw.as_ptr()
    }

    /// Mutable raw pointer to the backing buffer.
    #[inline(always)]
    pub fn as_mut_ptr(&mut self) -> *mut T {
        self.raw.as_mut_ptr()
    }

    /// Borrows the initialized elements as a slice.
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.raw.as_slice()
    }

    /// Mutably borrows the initialized elements as a slice.
    #[inline(always)]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.raw.as_mut_slice()
    }

    /// Reserves room for at least `additional` more elements (amortized doubling).
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: the owning region / `using alloc` capability matches `self`'s backing block.
        unsafe { self.raw.try_grow_in(&alloc, additional, false) }
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve(additional) {
            fail_in(failure, &alloc);
        }
    }

    /// Reserves room for at least `additional` more elements without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: the owning region / `using alloc` capability matches `self`'s backing block.
        unsafe { self.raw.try_grow_in(&alloc, additional, true) }
    }

    /// [`Self::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve_exact(additional) {
            fail_in(failure, &alloc);
        }
    }

    /// Appends `value` to the end, returning `Err(Refused { value, why })` without modifying
    /// `self` if allocation fails or overflows `I::MAX`.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        if self.raw.len() == self.raw.capacity() {
            if let Err(why) = self.try_reserve(1) {
                return Err(Refused { value, why });
            }
        }
        // SAFETY: `self.raw.len() < self.raw.capacity()` after reserving at least 1 slot.
        unsafe { self.raw.push_unchecked(value) };
        Ok(())
    }

    /// Appends `value` to the end; panics with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, value: T) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_push(value) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Appends clones of `other` to the end.
    #[inline]
    pub fn try_extend_from_slice(&mut self, other: &[T]) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        if other.is_empty() {
            return Ok(());
        }
        self.try_reserve(other.len())?;
        // SAFETY: `try_reserve` guaranteed room for `other.len()` elements.
        unsafe { self.raw.extend_from_slice_unchecked(other) };
        Ok(())
    }

    /// [`Self::try_extend_from_slice`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn extend_from_slice(&mut self, other: &[T])
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        if let Err(failure) = self.try_extend_from_slice(other) {
            fail_in(failure, &alloc);
        }
    }

    /// Extends `self` with all items yielded by `iter`.
    pub fn try_extend_from_iter<It: IntoIterator<Item = T>>(
        &mut self,
        iter: It,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        if lower > 0 {
            self.try_reserve(lower)?;
        }
        for item in iter {
            self.try_push(item).map_err(|r| r.why)?;
        }
        Ok(())
    }

    /// [`Self::try_extend_from_iter`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn extend_from_iter<It: IntoIterator<Item = T>>(&mut self, iter: It) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_extend_from_iter(iter) {
            fail_in(failure, &alloc);
        }
    }

    /// Resizes `self` to `new_len`, truncating or appending clones of `value`.
    pub fn try_resize(&mut self, new_len: usize, value: T) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let cur = self.raw.len();
        if new_len <= cur {
            self.raw.truncate(new_len);
            return Ok(());
        }
        let more = new_len - cur;
        self.try_reserve(more)?;
        // SAFETY: `try_reserve` guaranteed room for `more` elements.
        unsafe { self.raw.extend_elem_unchecked(value, more) };
        Ok(())
    }

    /// [`Self::try_resize`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn resize(&mut self, new_len: usize, value: T)
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        if let Err(failure) = self.try_resize(new_len, value) {
            fail_in(failure, &alloc);
        }
    }

    /// Inserts `value` at `index`, shifting elements `index..len` right by one.
    pub fn try_insert_shift(&mut self, index: usize, value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        let len = self.raw.len();
        assert!(index <= len, "insert_shift index (is {index}) should be <= len (is {len})");
        if len == self.raw.capacity() {
            if let Err(why) = self.try_reserve(1) {
                return Err(Refused { value, why });
            }
        }
        let base = self.raw.as_mut_ptr();
        // SAFETY: `index <= len < capacity`, so `base.add(index + 1)` has space for `len - index`
        // shifted elements and `base.add(index)` is valid for writing `value`.
        unsafe {
            let at = base.add(index);
            if index < len {
                ptr::copy(at, at.add(1), len - index);
            }
            at.write(value);
            self.raw.len = I::from_usize(len + 1).unwrap_unchecked();
        }
        Ok(())
    }

    /// [`Self::try_insert_shift`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn insert_shift(&mut self, index: usize, value: T) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_insert_shift(index, value) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Clones `self` into a new vector backed by the active `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        Self::try_from_slice(self.as_slice())
    }

    /// [`Self::try_clone_in`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        Self::from_slice(self.as_slice())
    }

    /// Removes and returns the last element, or `None` if empty (needs no allocator).
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.raw.pop()
    }

    /// Shortens the vector to at most `len` elements, dropping the tail (needs no allocator).
    #[inline]
    pub fn truncate(&mut self, len: usize) {
        self.raw.truncate(len);
    }

    /// Drops all elements while keeping the backing allocation (needs no allocator).
    #[inline]
    pub fn clear(&mut self) {
        self.raw.truncate(0);
    }

    /// Removes and returns the element at `index` in O(1) by swapping with the last element.
    #[inline]
    pub fn remove_swap(&mut self, index: usize) -> T {
        self.raw.remove_swap(index)
    }

    /// Removes and returns the element at `index`, shifting subsequent elements left.
    #[inline]
    #[track_caller]
    pub fn remove_shift(&mut self, index: usize) -> T {
        self.raw.remove_shift(index)
    }

    /// Drops all initialized elements and deallocates the backing block via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { raw } = self;
        // SAFETY: `raw` was allocated by `alloc` and `self` is consumed once.
        unsafe { raw.free_in(&alloc) };
    }

    /// Drops initialized elements without deallocating the backing block (for O(1) bulk-reclaimed
    /// bump arenas). Compiles to 0 instructions when `!needs_drop::<T>()`.
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<'a, T, I: LenIdx> DropWith<Alloc<'a>> for VecIdx<T, I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { raw } = self;
        // SAFETY: `raw` was allocated by `cx` and `self` is consumed once.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, T, I: LenIdx> DropWith<Bump<'a>> for VecIdx<T, I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<'a, T, I: LenIdx> DropWith<Arena<'a>> for VecIdx<T, I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<T, I: LenIdx> Deref for VecIdx<T, I> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> DerefMut for VecIdx<T, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> AsRef<[T]> for VecIdx<T, I> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> AsMut<[T]> for VecIdx<T, I> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx> Borrow<[T]> for VecIdx<T, I> {
    #[inline]
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx> BorrowMut<[T]> for VecIdx<T, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> Index<Idx> for VecIdx<T, I> {
    type Output = Idx::Output;

    #[inline]
    fn index(&self, index: Idx) -> &Self::Output {
        Index::index(self.as_slice(), index)
    }
}

impl<T, I: LenIdx, Idx: SliceIndex<[T]>> IndexMut<Idx> for VecIdx<T, I> {
    #[inline]
    fn index_mut(&mut self, index: Idx) -> &mut Self::Output {
        IndexMut::index_mut(self.as_mut_slice(), index)
    }
}

impl<T: fmt::Debug, I: LenIdx> fmt::Debug for VecIdx<T, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq<U>, U, I: LenIdx, J: LenIdx> PartialEq<VecIdx<U, J>> for VecIdx<T, I> {
    #[inline]
    fn eq(&self, other: &VecIdx<U, J>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<[U]> for VecIdx<T, I> {
    #[inline]
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U, I: LenIdx> PartialEq<&[U]> for VecIdx<T, I> {
    #[inline]
    fn eq(&self, other: &&[U]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq<U>, U, const N: usize, I: LenIdx> PartialEq<[U; N]> for VecIdx<T, I> {
    #[inline]
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq, I: LenIdx> Eq for VecIdx<T, I> {}

impl<T: PartialOrd, I: LenIdx> PartialOrd for VecIdx<T, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.as_slice().partial_cmp(other.as_slice())
    }
}

impl<T: Ord, I: LenIdx> Ord for VecIdx<T, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl<T: Hash, I: LenIdx> Hash for VecIdx<T, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// Zero-stored-allocator capability-threaded UTF-8 string parameterized by index width `I: LenIdx`.
#[blaze::linear]
pub struct StringIdx<I: LenIdx> {
    /// Always valid UTF-8: only `&str` slices and UTF-8-encoded `char`s are appended, and
    /// truncation enforces char boundaries.
    bytes: VecIdx<u8, I>,
}

/// Canonical 3-word zero-stored-allocator UTF-8 string (`size_of::<String>() == 3 * size_of::<usize>()`).
pub type String = StringIdx<usize>;

/// Compact 16-byte zero-stored-allocator UTF-8 string (`u32` len/cap).
pub type CompactString = StringIdx<u32>;

/// Small 12-byte zero-stored-allocator UTF-8 string (`u16` len/cap, up to `65,535` bytes).
pub type SmallString = StringIdx<u16>;

const _: () = assert!(size_of::<String>() == 3 * size_of::<usize>());
const _: () = assert!(size_of::<Option<String>>() == 3 * size_of::<usize>());
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<CompactString>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<SmallString>() == 12);

impl<I: LenIdx> StringIdx<I> {
    /// Creates an empty string with zero allocations (requires no `Alloc` capability).
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: VecIdx::new() }
    }

    /// Creates an empty string with room for at least `capacity` bytes.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { bytes: VecIdx::try_with_capacity(capacity)? })
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { bytes: VecIdx::with_capacity(capacity) }
    }

    /// Creates a string holding a copy of `text`.
    #[inline]
    pub fn try_from_str(text: &str) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { bytes: VecIdx::try_from_slice(text.as_bytes())? })
    }

    /// [`Self::try_from_str`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_str(text: &str) -> Self using alloc: Alloc<'_> {
        Self { bytes: VecIdx::from_slice(text.as_bytes()) }
    }

    /// Byte length of the string.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Returns `true` if the string has length 0.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Allocated capacity in bytes.
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// Borrows the string's UTF-8 bytes.
    #[inline(always)]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Borrows the string as `&str`.
    #[inline(always)]
    pub fn as_str(&self) -> &str {
        // SAFETY: `self.bytes` only ever receives valid UTF-8 and truncates at char boundaries.
        unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
    }

    /// Mutably borrows the string as `&mut str`.
    #[inline(always)]
    pub fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: `self.bytes` only ever holds valid UTF-8.
        unsafe { str::from_utf8_unchecked_mut(self.bytes.as_mut_slice()) }
    }

    /// Reserves room for at least `additional` more bytes.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.bytes.try_reserve(additional)
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.bytes.reserve(additional);
    }

    /// Appends `text` to the end of the string.
    #[inline]
    pub fn try_push_str(&mut self, text: &str) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.bytes.try_extend_from_slice(text.as_bytes())
    }

    /// [`Self::try_push_str`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_str(&mut self, text: &str) using alloc: Alloc<'_> {
        self.bytes.extend_from_slice(text.as_bytes());
    }

    /// Appends a single Unicode scalar `ch`.
    #[inline]
    pub fn try_push(&mut self, ch: char) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let mut buf = [0u8; 4];
        self.try_push_str(ch.encode_utf8(&mut buf))
    }

    /// [`Self::try_push`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, ch: char) using alloc: Alloc<'_> {
        let mut buf = [0u8; 4];
        self.push_str(ch.encode_utf8(&mut buf));
    }

    /// Truncates the string to `new_len` bytes, panicking if `new_len` is not a char boundary.
    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len < self.len() {
            assert!(self.as_str().is_char_boundary(new_len), "truncate index {new_len} is not a UTF-8 char boundary");
            self.bytes.truncate(new_len);
        }
    }

    /// Empties the string while keeping its backing allocation.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    /// Converts the string into its underlying byte vector with zero copy.
    #[inline]
    #[blaze::consumes]
    pub fn into_bytes(self) -> VecIdx<u8, I> {
        let Self { bytes } = self;
        bytes
    }

    /// Deallocates the string's backing buffer via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { bytes: VecIdx { raw } } = self;
        // SAFETY: `raw` was allocated by `alloc` and `self` is consumed once.
        unsafe { raw.free_in(&alloc) };
    }

    /// Consumes the string without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { bytes: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<'a, I: LenIdx> DropWith<Alloc<'a>> for StringIdx<I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { bytes: VecIdx { raw } } = self;
        // SAFETY: `raw` was allocated by `cx` and `self` is consumed once.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, I: LenIdx> DropWith<Bump<'a>> for StringIdx<I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { bytes: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<'a, I: LenIdx> DropWith<Arena<'a>> for StringIdx<I> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { bytes: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<I: LenIdx> Deref for StringIdx<I> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> DerefMut for StringIdx<I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> AsRef<str> for StringIdx<I> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> AsRef<[u8]> for StringIdx<I> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<I: LenIdx> Borrow<str> for StringIdx<I> {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> fmt::Display for StringIdx<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<I: LenIdx> fmt::Debug for StringIdx<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx, J: LenIdx> PartialEq<StringIdx<J>> for StringIdx<I> {
    #[inline]
    fn eq(&self, other: &StringIdx<J>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<str> for StringIdx<I> {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl<I: LenIdx> PartialEq<&str> for StringIdx<I> {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl<I: LenIdx> Eq for StringIdx<I> {}

impl<I: LenIdx> PartialOrd for StringIdx<I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<I: LenIdx> Ord for StringIdx<I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl<I: LenIdx> Hash for StringIdx<I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// Single owned heap/arena value with **zero stored allocator** (`size_of::<Box<T>>() == size_of::<usize>()`).
#[blaze::linear]
pub struct Box<T> {
    ptr: NonNull<T>,
    _owns: PhantomData<T>,
}

const _: () = assert!(size_of::<Box<u64>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<Box<u64>>>() == size_of::<usize>());

// SAFETY: `Box<T>` uniquely owns its `T` and stores no allocator handle.
unsafe impl<T: Send> Send for Box<T> {}
// SAFETY: `&Box<T>` exposes only `&T`.
unsafe impl<T: Sync> Sync for Box<T> {}

impl<T> Box<T> {
    /// Allocates space for `value` from the active `using alloc: Alloc<'_>` capability.
    #[inline]
    pub fn try_new(value: T) -> Result<Self, Refused<T>> using alloc: Alloc<'_> {
        let layout = Layout::new::<T>();
        if layout.size() == 0 {
            let ptr = NonNull::dangling();
            // SAFETY: writing a ZST to a dangling aligned pointer is a no-op and takes ownership of `value`.
            unsafe { ptr.as_ptr().write(value) };
            return Ok(Self { ptr, _owns: PhantomData });
        }
        let Ok(block) = alloc.allocate(layout) else {
            return Err(Refused {
                value,
                why: AllocFailure::Refused { what: type_name::<T>(), layout },
            });
        };
        let ptr: NonNull<T> = block.cast();
        // SAFETY: `block` is freshly allocated for `Layout::new::<T>()`, properly aligned and valid for writes.
        unsafe { ptr.as_ptr().write(value) };
        Ok(Self { ptr, _owns: PhantomData })
    }

    /// [`Self::try_new`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn new(value: T) -> Self using alloc: Alloc<'_> {
        let layout = Layout::new::<T>();
        if layout.size() == 0 {
            let ptr = NonNull::dangling();
            // SAFETY: writing a ZST to a dangling aligned pointer is a no-op and takes ownership of `value`.
            unsafe { ptr.as_ptr().write(value) };
            return Self { ptr, _owns: PhantomData };
        }
        let Ok(block) = alloc.allocate(layout) else {
            fail_in(AllocFailure::Refused { what: type_name::<T>(), layout }, &alloc);
        };
        let ptr: NonNull<T> = block.cast();
        // SAFETY: `block` is freshly allocated for `Layout::new::<T>()`, properly aligned and valid for writes.
        unsafe { ptr.as_ptr().write(value) };
        Self { ptr, _owns: PhantomData }
    }

    /// Moves the value out of the box and frees the backing block via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn into_inner(self) -> T using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
        let value = unsafe { ptr.as_ptr().read() };
        let layout = Layout::new::<T>();
        if layout.size() > 0 {
            // SAFETY: `ptr` was allocated by `alloc` with `layout`, and `self` is consumed once.
            unsafe { alloc.deallocate(ptr.cast(), layout) };
        }
        value
    }

    /// Drops the inner value and frees the backing block via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        let layout = Layout::new::<T>();
        let _dealloc = DropGuard::new(layout, |layout| {
            if layout.size() > 0 {
                // SAFETY: `ptr` was allocated by `alloc` with `layout`, and `self` is consumed once.
                unsafe { alloc.deallocate(ptr.cast(), layout) };
            }
        });
        if core::mem::needs_drop::<T>() {
            // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
            unsafe { ptr::drop_in_place(ptr.as_ptr()) };
        }
    }

    /// Drops the inner value without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ptr, _owns } = self;
        if core::mem::needs_drop::<T>() {
            // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
            unsafe { ptr::drop_in_place(ptr.as_ptr()) };
        }
    }
}

impl<'a, T> DropWith<Alloc<'a>> for Box<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, _owns } = self;
        let layout = Layout::new::<T>();
        let _dealloc = DropGuard::new(layout, |layout| {
            if layout.size() > 0 {
                // SAFETY: `ptr` was allocated by `cx` with `layout`, and `self` is consumed once.
                unsafe { cx.deallocate(ptr.cast(), layout) };
            }
        });
        if core::mem::needs_drop::<T>() {
            // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
            unsafe { ptr::drop_in_place(ptr.as_ptr()) };
        }
    }
}

impl<'a, T> DropWith<Bump<'a>> for Box<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ptr, _owns } = self;
        if core::mem::needs_drop::<T>() {
            // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
            unsafe { ptr::drop_in_place(ptr.as_ptr()) };
        }
    }
}

impl<'a, T> DropWith<Arena<'a>> for Box<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ptr, _owns } = self;
        if core::mem::needs_drop::<T>() {
            // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self`.
            unsafe { ptr::drop_in_place(ptr.as_ptr()) };
        }
    }
}

impl<T> Deref for Box<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: `self.ptr` points to an initialized `T` live for `&self`.
        unsafe { self.ptr.as_ref() }
    }
}

impl<T> DerefMut for Box<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: `self.ptr` points to an initialized `T` uniquely owned for `&mut self`.
        unsafe { self.ptr.as_mut() }
    }
}

impl<T: fmt::Debug> fmt::Debug for Box<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use crate::{
        Alloc, Erased, Inline, Provide,
        cap::{Box, CompactString, CompactVec, SmallString, SmallVec, String, Vec},
        testing::{Counting, every_failure, heap},
    };

    fn build_msg() -> Vec<u8> using alloc: Alloc<'_> {
        let mut v = Vec::with_capacity(64);
        v.push(1);
        v.push(2);
        v.extend_from_slice(&[3, 4, 5]);
        v
    }

    fn build_greeting(who: &str) -> String using alloc: Alloc<'_> {
        let mut s = String::with_capacity(16);
        s.push_str("hello, ");
        s.push_str(who);
        s.push('!');
        s
    }

    fn run_vec_roundtrip() -> (bool, bool, bool, bool, u8) using alloc: Alloc<'_> {
        let mut v = build_msg();
        let ok0 = v.as_slice() == [1, 2, 3, 4, 5];
        v.insert_shift(0, 0);
        let ok1 = v.as_slice() == [0, 1, 2, 3, 4, 5];
        let removed = v.remove_shift(1);
        let ok2 = v.as_slice() == [0, 2, 3, 4, 5];
        v.resize(8, 9);
        let ok3 = v.as_slice() == [0, 2, 3, 4, 5, 9, 9, 9];
        v.free();
        (ok0, ok1, ok2, ok3, removed)
    }

    fn run_vec_clone_roundtrip() -> bool using alloc: Alloc<'_> {
        let v = Vec::from_slice(&[10u32, 20, 30]);
        let ok = v.as_slice() == [10, 20, 30];
        v.free();
        ok
    }

    fn run_string_roundtrip() -> (bool, bool) using alloc: Alloc<'_> {
        let mut s = build_greeting("blaze");
        let ok0 = s.as_str() == "hello, blaze!";
        s.truncate(5);
        let ok1 = s.as_str() == "hello";
        s.free();
        (ok0, ok1)
    }

    fn run_box_roundtrip() -> (u64, u64) using alloc: Alloc<'_> {
        let b = Box::new(42u64);
        let deref_val = *b;
        let inner = b.into_inner();
        (deref_val, inner)
    }

    fn run_inline_arena_growth() -> (usize, u8, u8) using alloc: Alloc<'_> {
        let mut v = build_msg();
        for i in 6u8..=40 {
            v.push(i);
        }
        let summary = (v.len(), v[0], v[39]);
        v.drop_in_bump();
        summary
    }

    fn run_fallible_growth() -> Result<usize, crate::AllocFailure> using alloc: Alloc<'_> {
        let mut v = Vec::<u32>::new();
        if let Err(why) = v.try_reserve_exact(4) {
            v.free();
            return Err(why);
        }
        for i in 0..32u32 {
            if let Err(r) = v.try_push(i) {
                v.free();
                return Err(r.why);
            }
        }
        let n = v.len();
        v.free();
        Ok(n)
    }

    #[test]
    fn cap_containers_layout_zero_stored_allocator() {
        assert_eq!(size_of::<Vec<u8>>(), 3 * size_of::<usize>());
        assert_eq!(size_of::<Option<Vec<u8>>>(), 3 * size_of::<usize>());
        assert_eq!(size_of::<String>(), 3 * size_of::<usize>());
        assert_eq!(size_of::<Option<String>>(), 3 * size_of::<usize>());
        assert_eq!(size_of::<Box<u64>>(), size_of::<usize>());
        assert_eq!(size_of::<Option<Box<u64>>>(), size_of::<usize>());
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<CompactVec<u8>>(), 16);
            assert_eq!(size_of::<CompactString>(), 16);
            assert_eq!(size_of::<SmallVec<u8>>(), 12);
            assert_eq!(size_of::<SmallString>(), 12);
        }
    }

    #[test]
    fn cap_vec_string_box_using_alloc_zero_leaks() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let (vec_res, clone_ok, str_res, box_res) = with alloc = erased.provide() {
            (run_vec_roundtrip(), run_vec_clone_roundtrip(), run_string_roundtrip(), run_box_roundtrip())
        };
        assert_eq!(vec_res, (true, true, true, true, 1));
        assert!(clone_ok);
        assert_eq!(str_res, (true, true));
        assert_eq!(box_res, (42, 42));
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);

        // Also exercise `with_alloc` scoped binding helper.
        let (vec_res2, str_res2, box_res2) = crate::with_alloc(&erased, |a| {
            with alloc = a {
                (run_vec_roundtrip(), run_string_roundtrip(), run_box_roundtrip())
            }
        });
        assert_eq!(vec_res2, (true, true, true, true, 1));
        assert_eq!(str_res2, (true, true));
        assert_eq!(box_res2, (42, 42));
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }

    #[test]
    fn cap_vec_scoped_inline_arena_resets_in_o1() {
        let mut inline = Inline::<1024>::new();
        {
            let erased = Erased::new(&inline);
            let (len, first, last) = with alloc = erased.handle() {
                run_inline_arena_growth()
            };
            assert_eq!(len, 40);
            assert_eq!(first, 1);
            assert_eq!(last, 40);
            assert!(inline.used() > 0);
        }
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    #[test]
    fn cap_vec_every_allocation_failure_leaves_zero_leaks() {
        let base = heap().alloc();
        let events = every_failure(&base, |a| -> Result<(), crate::AllocFailure> {
            let erased = Erased::new(a);
            let n = with alloc = erased.handle() {
                run_fallible_growth()?
            };
            assert_eq!(n, 32);
            Ok(())
        })
        .expect("every allocation failure must leave zero leaks");
        assert!(events >= 3);
    }
}
