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

use core::alloc::{Allocator, Layout};
use core::{
    any::type_name,
    borrow::{Borrow, BorrowMut},
    cell::Cell,
    cmp::Ordering,
    hash::{Hash, Hasher},
    iter::FusedIterator,
    marker::PhantomData,
    mem::{self, DropGuard, ManuallyDrop, MaybeUninit, align_of, size_of},
    ops::{Bound, Deref, DerefMut, Index, IndexMut, RangeBounds},
    ptr::{self, NonNull},
    slice::{self, SliceIndex},
    str,
    sync::atomic::{
        self, AtomicBool, AtomicPtr, AtomicU32, AtomicUsize,
        Ordering::{Acquire, Relaxed, Release},
    },
};

use crate::{
    Alloc, Arena, Bump, DropWith, Heap4Plant, LenIdx, Pack,
    btree::{self, RawBTree},
    error::{AllocFailure, MOST_COUNT, abort_count_overflow, fail, fail_in},
    frame_vec::{PtrRepr, RawParts},
    packed,
    planted::{NoPlant, Planted},
    segs,
    soa::{CloneColumns, ColumnAt, Columns, Iter as SoaIter},
    sorted::{self, NotSorted},
    unmanaged_soa::RawSoa,
    vec::{Refused, out_of_bounds},
};

/// Panic-safe backing-block deallocation guard for parametric element teardown.
struct DeallocGuard<A: Allocator> {
    ptr: NonNull<u8>,
    layout: Option<Layout>,
    alloc: A,
}

impl<A: Allocator> Drop for DeallocGuard<A> {
    #[inline]
    fn drop(&mut self) {
        if let Some(layout) = self.layout {
            // SAFETY: `self.ptr` was allocated by `self.alloc` with `layout`, and the owning
            // container was consumed so this block is freed at most once.
            unsafe { self.alloc.deallocate(self.ptr, layout) };
        }
    }
}

/// Panic-safe reverse-order element teardown guard for copyable contexts (`T: DropWith<C>`).
struct DrainEachGuard<T: DropWith<C>, C: Copy> {
    ptr: NonNull<T>,
    rem: usize,
    cx: C,
}

impl<T: DropWith<C>, C: Copy> Drop for DrainEachGuard<T, C> {
    #[inline]
    fn drop(&mut self) {
        while self.rem > 0 {
            self.rem -= 1;
            // SAFETY: slots `0..self.rem` hold initialized unconsumed `T` values; decrementing
            // first guarantees each element is read and torn down at most once even on unwind.
            let elem = unsafe { self.ptr.as_ptr().add(self.rem).read() };
            elem.drop_with(self.cx);
        }
    }
}

/// Panic-safe reverse-order element teardown guard for exclusive `&mut C` contexts.
struct DrainEachMutGuard<'c, T: for<'b> DropWith<&'b mut C>, C: ?Sized> {
    ptr: NonNull<T>,
    rem: usize,
    cx: &'c mut C,
}

impl<T: for<'b> DropWith<&'b mut C>, C: ?Sized> Drop for DrainEachMutGuard<'_, T, C> {
    #[inline]
    fn drop(&mut self) {
        while self.rem > 0 {
            self.rem -= 1;
            // SAFETY: slots `0..self.rem` hold initialized unconsumed `T` values; decrementing
            // first guarantees each element is read and torn down at most once even on unwind.
            let elem = unsafe { self.ptr.as_ptr().add(self.rem).read() };
            elem.drop_with(&mut *self.cx);
        }
    }
}

/// Panic-safe reverse-order element teardown guard for custom teardown closures.
struct DrainFnGuard<T, F: FnMut(T)> {
    ptr: NonNull<T>,
    rem: usize,
    teardown: F,
}

impl<T, F: FnMut(T)> Drop for DrainFnGuard<T, F> {
    #[inline]
    fn drop(&mut self) {
        while self.rem > 0 {
            self.rem -= 1;
            // SAFETY: slots `0..self.rem` hold initialized unconsumed `T` values; decrementing
            // first guarantees each element is read and torn down at most once even on unwind.
            let elem = unsafe { self.ptr.as_ptr().add(self.rem).read() };
            (self.teardown)(elem);
        }
    }
}

/// Zero-stored-allocator bit-packed boolean column.
///
/// The unused high bits of the final word stay zero so word-wide operations can read every word.
#[blaze::linear]
#[repr(transparent)]
pub struct BitCol {
    tags: SmallTagCol<1>,
}

impl BitCol {
    pub const fn new() -> Self {
        Self { tags: SmallTagCol::new() }
    }

    pub fn try_with_capacity(bits: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { tags: SmallTagCol::try_with_capacity_for(bits, "BitCol")? })
    }

    #[track_caller]
    pub fn with_capacity(bits: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(bits) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    pub fn try_from_elem(val: bool, len: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        let len_idx = packed_col_len("BitCol", 0, len)?;
        let word_count = len.div_ceil(64);
        let fill = if val { u64::MAX } else { 0 };
        let mut words = CompactVec::try_from_elem(fill, word_count)?;
        let tail = len % 64;
        if val && tail != 0 {
            words.as_mut_slice()[word_count - 1] = u64::MAX >> (64 - tail);
        }
        Ok(Self { tags: SmallTagCol { words, len: len_idx } })
    }

    #[track_caller]
    pub fn from_elem(val: bool, len: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_from_elem(val, len) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.tags.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tags.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.tags.capacity()
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.tags.words()
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<bool> {
        self.tags.get(i).map(|tag| tag != 0)
    }

    #[inline]
    #[track_caller]
    pub fn set(#[blaze::consumes] &mut self, i: usize, val: bool) {
        assert!(i < self.len(), "BitCol::set: index {i} out of bounds for len {}", self.len());
        self.tags.set_in_bounds(i, u8::from(val));
    }

    #[inline]
    pub fn try_push(#[blaze::consumes] &mut self, val: bool) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.tags.try_push_tag(u8::from(val), "BitCol")
    }

    #[inline]
    #[track_caller]
    pub fn push(#[blaze::consumes] &mut self, val: bool) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_push(val) {
            fail_in(failure, &alloc);
        }
    }

    #[inline]
    pub fn pop(#[blaze::consumes] &mut self) -> Option<bool> {
        self.tags.pop().map(|tag| tag != 0)
    }

    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.tags.try_reserve_for(additional, "BitCol")
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve(additional) {
            fail_in(failure, &alloc);
        }
    }

    #[inline]
    pub fn clear(#[blaze::consumes] &mut self) {
        self.tags.clear();
    }

    #[inline]
    pub fn truncate(#[blaze::consumes] &mut self, new_len: usize) {
        self.tags.truncate(new_len);
    }

    pub fn count_ones(&self) -> usize {
        self.words().iter().map(|word| word.count_ones() as usize).sum()
    }

    pub fn count_zeros(&self) -> usize {
        self.len() - self.count_ones()
    }

    /// Visits the ascending indices of set bits, skipping zero words.
    pub fn ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.words().iter().copied().enumerate().flat_map(|(i, mut word)| {
            core::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let bit = word.trailing_zeros() as usize;
                word &= word - 1;
                Some(i * 64 + bit)
            })
        })
    }

    pub fn iter_ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.ones()
    }

    #[track_caller]
    pub fn and_with(#[blaze::consumes] &mut self, other: &Self) {
        assert_eq!(self.len(), other.len(), "BitCol::and_with: length mismatch");
        for (lhs, rhs) in self.tags.words.as_mut_slice().iter_mut().zip(other.words()) {
            *lhs &= *rhs;
        }
    }

    #[track_caller]
    pub fn or_with(#[blaze::consumes] &mut self, other: &Self) {
        assert_eq!(self.len(), other.len(), "BitCol::or_with: length mismatch");
        for (lhs, rhs) in self.tags.words.as_mut_slice().iter_mut().zip(other.words()) {
            *lhs |= *rhs;
        }
    }

    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { tags: self.tags.try_clone_in()? })
    }

    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { tags: self.tags.clone_in() }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { tags } = self;
        tags.free();
    }
}

impl PartialEq for BitCol {
    fn eq(&self, other: &Self) -> bool {
        self.tags == other.tags
    }
}

impl Eq for BitCol {}

impl core::fmt::Debug for BitCol {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("BitCol")
            .field("len", &self.len())
            .field("ones", &self.count_ones())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for BitCol {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { tags } = self;
        tags.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for BitCol {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { tags } = self;
        tags.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for BitCol {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { tags } = self;
        tags.drop_with(cx);
    }
}

/// Zero-stored-allocator column of packed 1-, 2-, or 4-bit tags.
#[blaze::linear]
pub struct SmallTagCol<const BITS: u32> {
    words: CompactVec<u64>,
    len: u32,
}

fn packed_col_len(what: &'static str, len: u32, additional: usize) -> Result<u32, AllocFailure> {
    u32::try_from(additional)
        .ok()
        .and_then(|additional| len.checked_add(additional))
        .ok_or(AllocFailure::CapacityOverflow { what, len: len as usize, additional })
}

impl<const BITS: u32> SmallTagCol<BITS> {
    const VALID_BITS: () = assert!(
        BITS == 1 || BITS == 2 || BITS == 4,
        "SmallTagCol: BITS must be 1, 2, or 4"
    );

    pub const TAGS_PER_WORD: usize = {
        let () = Self::VALID_BITS;
        (64 / BITS) as usize
    };

    pub const MAX_TAG: u8 = {
        let () = Self::VALID_BITS;
        (1u8 << BITS) - 1
    };

    pub const fn new() -> Self {
        let () = Self::VALID_BITS;
        Self { words: CompactVec::new(), len: 0 }
    }

    fn try_with_capacity_for(tags: usize, what: &'static str) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        packed_col_len(what, 0, tags)?;
        let words = CompactVec::try_with_capacity(tags.div_ceil(Self::TAGS_PER_WORD))?;
        Ok(Self { words, len: 0 })
    }

    pub fn try_with_capacity(tags: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Self::try_with_capacity_for(tags, "SmallTagCol")
    }

    #[track_caller]
    pub fn with_capacity(tags: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(tags) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(Self::TAGS_PER_WORD).min(u32::MAX as usize)
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.words.as_slice()
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<u8> {
        if i >= self.len() {
            return None;
        }
        let shift = (i % Self::TAGS_PER_WORD) as u32 * BITS;
        Some(((self.words[i / Self::TAGS_PER_WORD] >> shift) as u8) & Self::MAX_TAG)
    }

    #[inline]
    fn set_in_bounds(&mut self, i: usize, tag: u8) {
        let shift = (i % Self::TAGS_PER_WORD) as u32 * BITS;
        let mask = u64::from(Self::MAX_TAG) << shift;
        let word = &mut self.words[i / Self::TAGS_PER_WORD];
        *word = (*word & !mask) | (u64::from(tag) << shift);
    }

    #[inline]
    #[track_caller]
    pub fn set(#[blaze::consumes] &mut self, i: usize, tag: u8) {
        assert!(i < self.len(), "SmallTagCol::set: index {i} out of bounds for len {}", self.len());
        assert!(tag <= Self::MAX_TAG, "SmallTagCol::set: tag {tag} out of range");
        self.set_in_bounds(i, tag);
    }

    #[inline]
    fn try_push_tag(&mut self, tag: u8, what: &'static str) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        let next_len = packed_col_len(what, self.len, 1)?;
        let i = self.len();
        let lane = i % Self::TAGS_PER_WORD;
        if lane == 0 {
            self.words.try_push(u64::from(tag)).map_err(|refused| refused.why)?;
        } else {
            self.words[i / Self::TAGS_PER_WORD] |= u64::from(tag) << (lane as u32 * BITS);
        }
        self.len = next_len;
        Ok(())
    }

    #[inline]
    #[track_caller]
    pub fn try_push(#[blaze::consumes] &mut self, tag: u8) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        assert!(tag <= Self::MAX_TAG, "SmallTagCol::push: tag {tag} out of range");
        self.try_push_tag(tag, "SmallTagCol")
    }

    #[inline]
    #[track_caller]
    pub fn push(#[blaze::consumes] &mut self, tag: u8) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_push(tag) {
            fail_in(failure, &alloc);
        }
    }

    #[inline]
    pub fn pop(#[blaze::consumes] &mut self) -> Option<u8> {
        let last = self.len().checked_sub(1)?;
        let tag = self.get(last);
        self.truncate(last);
        tag
    }

    #[inline]
    fn try_reserve_for(&mut self, additional: usize, what: &'static str) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        let len = packed_col_len(what, self.len, additional)? as usize;
        let words = len.div_ceil(Self::TAGS_PER_WORD);
        let additional_words = words - self.words.len();
        self.words.try_reserve(additional_words)
    }

    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.try_reserve_for(additional, "SmallTagCol")
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve(additional) {
            fail_in(failure, &alloc);
        }
    }

    #[inline]
    pub fn clear(#[blaze::consumes] &mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(#[blaze::consumes] &mut self, new_len: usize) {
        if new_len >= self.len() {
            return;
        }
        let words = new_len.div_ceil(Self::TAGS_PER_WORD);
        self.words.truncate(words);
        let tail_bits = (new_len % Self::TAGS_PER_WORD) as u32 * BITS;
        if tail_bits != 0 {
            self.words[words - 1] &= u64::MAX >> (64 - tail_bits);
        }
        self.len = new_len as u32;
    }

    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { words: self.words.try_clone_in()?, len: self.len })
    }

    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { words: self.words.clone_in(), len: self.len }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { words, .. } = self;
        words.free();
    }
}

impl<const BITS: u32> PartialEq for SmallTagCol<BITS> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.words() == other.words()
    }
}

impl<const BITS: u32> Eq for SmallTagCol<BITS> {}

impl<const BITS: u32> core::fmt::Debug for SmallTagCol<BITS> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SmallTagCol")
            .field("bits", &BITS)
            .field("len", &self.len)
            .finish()
    }
}

impl<'a, const BITS: u32> DropWith<Alloc<'a>> for SmallTagCol<BITS> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { words, .. } = self;
        words.drop_with(cx);
    }
}

impl<'a, const BITS: u32> DropWith<Bump<'a>> for SmallTagCol<BITS> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { words, .. } = self;
        words.drop_with(cx);
    }
}

impl<'a, const BITS: u32> DropWith<Arena<'a>> for SmallTagCol<BITS> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { words, .. } = self;
        words.drop_with(cx);
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<BitCol>() == 24);
    assert!(size_of::<SmallTagCol<2>>() == 24);
};

/// Zero-stored-allocator capability-threaded vector parameterized by index width `I: LenIdx`.
///
/// Use the fixed-width aliases so `Vec::new()` infers `I` with zero turbofish:
/// - [`Vec<T>`] (`I = usize`, `3 * size_of::<usize>()` = 24 B on 64-bit),
/// - [`CompactVec<T>`] (`I = u32`, 16 B),
/// - [`SmallVec<T>`] (`I = u16`, 12 B).
#[blaze::linear]
#[blaze::holds]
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
    pub fn as_mut_ptr(#[blaze::consumes] &mut self) -> *mut T {
        self.raw.as_mut_ptr()
    }

    /// Borrows the initialized elements as a slice.
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.raw.as_slice()
    }

    /// Mutably borrows the initialized elements as a slice.
    #[inline(always)]
    pub fn as_mut_slice(#[blaze::consumes] &mut self) -> &mut [T] {
        self.raw.as_mut_slice()
    }

    /// Mutably borrows the element at `index`, returning `None` if out of bounds.
    ///
    /// Named `get_mut_at` rather than `get_mut` so `DerefMut<[T]>::get_mut<I: SliceIndex<[T]>>`
    /// remains unshadowed for range indexing (`v.get_mut(start..end)`).
    #[inline(always)]
    pub fn get_mut_at(#[blaze::consumes] &mut self, index: usize) -> Option<&mut T> {
        if index < self.len() {
            // SAFETY: `index < self.len()`, so the element is initialized and uniquely borrowed.
            Some(unsafe { &mut *self.raw.as_mut_ptr().add(index) })
        } else {
            None
        }
    }

    /// Reserves room for at least `additional` more elements (amortized doubling).
    #[inline]
    pub fn try_reserve(#[blaze::consumes] &mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: the owning region / `using alloc` capability matches `self`'s backing block.
        unsafe { self.raw.try_grow_in(&alloc, additional, false) }
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(#[blaze::consumes] &mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve(additional) {
            fail_in(failure, &alloc);
        }
    }

    /// Reserves room for at least `additional` more elements without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact(#[blaze::consumes] &mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: the owning region / `using alloc` capability matches `self`'s backing block.
        unsafe { self.raw.try_grow_in(&alloc, additional, true) }
    }

    /// [`Self::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact(#[blaze::consumes] &mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve_exact(additional) {
            fail_in(failure, &alloc);
        }
    }

    /// Appends `value` to the end, returning `Err(Refused { value, why })` without modifying
    /// `self` if allocation fails or overflows `I::MAX`.
    #[inline]
    pub fn try_push(#[blaze::consumes] &mut self, #[blaze::consumes] value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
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
    pub fn push(#[blaze::consumes] &mut self, #[blaze::consumes] value: T) using alloc: Alloc<'_> {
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
    pub fn try_insert_shift(#[blaze::consumes] &mut self, index: usize, #[blaze::consumes] value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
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
    pub fn insert_shift(#[blaze::consumes] &mut self, index: usize, #[blaze::consumes] value: T) using alloc: Alloc<'_> {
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
    pub fn pop(#[blaze::consumes] &mut self) -> Option<T> {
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

    /// Keeps the elements accepted by `keep` in order. If a predicate or destructor panics,
    /// the elements it has yet to visit remain in the vector.
    fn retain_mut(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        let len = self.raw.len();
        let base = self.raw.as_mut_ptr();
        self.raw.len = I::ZERO;
        let mut walk = DropGuard::new((0usize, 0usize), |(read, write)| {
            let rest = len - read;
            if read != write && rest != 0 {
                // SAFETY: the unvisited suffix is initialized and fits over the gap.
                unsafe { ptr::copy(base.add(read), base.add(write), rest) };
            }
            self.raw.len = I::from_usize(write + rest).unwrap();
        });
        while walk.0 < len {
            let (read, write) = *walk;
            // SAFETY: `read` is the index of the next initialized element.
            let current = unsafe { base.add(read) };
            // SAFETY: the current element is initialized and exclusively borrowed.
            if keep(unsafe { &mut *current }) {
                if read != write {
                    // SAFETY: `write < read` and the destination is uninitialized.
                    unsafe { ptr::copy_nonoverlapping(current, base.add(write), 1) };
                }
                walk.0 += 1;
                walk.1 += 1;
            } else {
                walk.0 += 1;
                // SAFETY: the element was removed from the initialized suffix before its drop.
                unsafe { ptr::drop_in_place(current) };
            }
        }
    }

    /// Drops all elements and releases the backing allocation, leaving an empty vector.
    #[inline]
    pub fn clear_and_free(#[blaze::consumes] &mut self) using alloc: Alloc<'_> {
        let raw = core::mem::replace(&mut self.raw, RawParts::new());
        // SAFETY: the old backing block was allocated by `alloc` and is uniquely owned.
        unsafe { raw.free_in(&alloc) };
    }

    /// Removes and returns the element at `index` in O(1) by swapping with the last element.
    #[inline]
    pub fn remove_swap(#[blaze::consumes] &mut self, index: usize) -> T {
        self.raw.remove_swap(index)
    }

    /// Removes and returns the element at `index`, shifting subsequent elements left.
    #[inline]
    #[track_caller]
    pub fn remove_shift(#[blaze::consumes] &mut self, index: usize) -> T {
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

    /// Consumes the vector, draining every initialized element in reverse (LIFO) order through
    /// `teardown`, and then deallocating the backing block in `alloc`.
    ///
    /// Panic-safe: if `teardown` unwinds on an element, every remaining earlier element is still
    /// passed to `teardown` in reverse order and the backing block is still freed in `alloc`.
    #[inline(never)]
    #[blaze::consumes]
    pub fn drop_with_fn<A: Allocator, F: FnMut(T)>(self, alloc: A, teardown: F) {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainFnGuard { ptr, rem: len, teardown };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again (here or in `DrainFnGuard::drop`).
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            (drain.teardown)(elem);
        }
    }

    /// Consumes the vector, tearing down every element `T: DropWith<C>` in reverse order using
    /// copyable element context `elem_cx`, then freeing the backing block in `alloc`.
    ///
    /// Use this for nested linear containers (`Vec<Vec<T>>`, `Vec<String>`, `Vec<GpuBuf>`) whose
    /// elements tear down with a shared/copyable context (`Alloc<'a>`, `&GpuDevice`, etc.).
    #[inline]
    #[blaze::consumes]
    pub fn drop_with_each<A: Allocator, C: Copy>(self, alloc: A, elem_cx: C)
    where
        T: DropWith<C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainEachGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again (here or in `DrainEachGuard::drop`).
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(drain.cx);
        }
    }

    /// Consumes the vector, tearing down every element `T: for<'c> DropWith<&'c mut C>` in
    /// reverse order using exclusive mutable context `elem_cx`, then freeing the backing block
    /// in `alloc`.
    ///
    /// Use this for linear handles (`Vec<ReplyOnce>`, `Vec<GpuBuf>`, custom slab/registry handles)
    /// whose [`DropWith`] teardown requires `&mut C`.
    #[inline(never)]
    #[blaze::consumes]
    pub fn drop_with_each_mut<A: Allocator, C: ?Sized>(self, alloc: A, elem_cx: &mut C)
    where
        T: for<'c> DropWith<&'c mut C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainEachMutGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again (here or in `DrainEachMutGuard::drop`).
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(&mut *drain.cx);
        }
    }

    /// Convenience teardown for nested allocator-owned containers (`Vec<Vec<T>>`, `Vec<String>`,
    /// `Vec<Box<T>>`) where every element implements `DropWith<Alloc<'a>>` under the same
    /// `Alloc<'a>` that owns the outer backing buffer.
    #[inline]
    #[blaze::consumes]
    pub fn drop_with_alloc_elems<'a>(self, alloc: Alloc<'a>)
    where
        T: DropWith<Alloc<'a>>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainEachGuard { ptr, rem: len, cx: alloc };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(drain.cx);
        }
    }

    /// Consumes the vector, tearing down every element `T: DropWith<C>` in reverse order via
    /// `elem_cx`, and freeing the outer backing block via the active `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free_with_each<C: Copy>(self, elem_cx: C)
    using alloc: Alloc<'_>
    where
        T: DropWith<C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainEachGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(drain.cx);
        }
    }

    /// Consumes the vector, tearing down every element `T: for<'c> DropWith<&'c mut C>` in
    /// reverse order via `elem_cx`, and freeing the outer backing block via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free_with_each_mut<C: ?Sized>(self, elem_cx: &mut C)
    using alloc: Alloc<'_>
    where
        T: for<'c> DropWith<&'c mut C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        let layout = raw.current_layout();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout, alloc };
        let mut drain = DrainEachMutGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(&mut *drain.cx);
        }
    }

    /// Consumes a bump-arena-backed vector, tearing down every linear element in reverse order
    /// via `teardown` without deallocating the backing buffer (for O(1) bulk-reclaimed arenas).
    #[blaze::consumes]
    pub fn drop_in_bump_fn<F: FnMut(T)>(self, teardown: F) {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let mut drain = DrainFnGuard { ptr, rem: len, teardown };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            (drain.teardown)(elem);
        }
    }

    /// Consumes a bump-arena-backed vector, tearing down every element `T: DropWith<C>` in
    /// reverse order without deallocating the outer backing buffer.
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump_each<C: Copy>(self, elem_cx: C)
    where
        T: DropWith<C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let mut drain = DrainEachGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(drain.cx);
        }
    }

    /// Consumes a bump-arena-backed vector, tearing down every element
    /// `T: for<'c> DropWith<&'c mut C>` in reverse order without deallocating the backing buffer.
    #[inline(never)]
    #[blaze::consumes]
    pub fn drop_in_bump_each_mut<C: ?Sized>(self, elem_cx: &mut C)
    where
        T: for<'c> DropWith<&'c mut C>,
    {
        let Self { mut raw } = self;
        let ptr = raw.ptr_non_null();
        let len = raw.len();
        raw.len = I::ZERO;
        raw.cap = if size_of::<T>() == 0 { I::MAX } else { I::ZERO };
        raw.ptr = I::Ptr::<T>::DANGLING;

        let mut drain = DrainEachMutGuard { ptr, rem: len, cx: elem_cx };
        while drain.rem > 0 {
            drain.rem -= 1;
            let idx = drain.rem;
            // SAFETY: `idx` was decremented from an initialized index `< len`, so slot `idx`
            // holds an owned `T` and will never be read again.
            let elem = unsafe { drain.ptr.as_ptr().add(idx).read() };
            elem.drop_with(&mut *drain.cx);
        }
    }
}

impl<T, I: LenIdx> VecIdx<MaybeUninit<T>, I> {
    fn try_with_uninit_len(len: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut slots = Self::try_with_capacity(len)?;
        slots.raw.len = I::from_usize(len).expect("length fits reserved capacity");
        Ok(slots)
    }

    /// Reinterprets the vector as initialized elements in O(1) without copying.
    ///
    /// # Safety
    ///
    /// Every element in `0..self.len()` must hold an initialized `T`.
    #[inline]
    #[blaze::consumes]
    pub unsafe fn assume_init(self) -> VecIdx<T, I> {
        let Self { raw } = self;
        let ptr = I::Ptr::<T>::from_non_null(raw.ptr_non_null().cast());
        VecIdx { raw: RawParts { ptr, len: raw.len, cap: raw.cap, _owns: PhantomData } }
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

impl<T: core::fmt::Debug, I: LenIdx> core::fmt::Debug for VecIdx<T, I> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_slice(), f)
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
#[blaze::holds]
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
    pub fn try_new(#[blaze::consumes] value: T) -> Result<Self, Refused<T>> using alloc: Alloc<'_> {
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
    pub fn new(#[blaze::consumes] value: T) -> Self using alloc: Alloc<'_> {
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

    /// Moves the inner `T` out, tears it down via [`DropWith::drop_with`] with `elem_cx`, and
    /// frees the backing block in `alloc` (even if `drop_with` unwinds).
    #[inline]
    #[blaze::consumes]
    pub fn drop_with_inner<A: Allocator, C>(self, alloc: A, elem_cx: C)
    where
        T: DropWith<C>,
    {
        let Self { ptr, _owns } = self;
        let layout = Layout::new::<T>();
        let _dealloc = DropGuard::new(layout, |layout| {
            if layout.size() > 0 {
                // SAFETY: `ptr` was allocated by `alloc` with `layout`, and `self` is consumed once.
                unsafe { alloc.deallocate(ptr.cast(), layout) };
            }
        });
        // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self` and read out once.
        let value = unsafe { ptr.as_ptr().read() };
        value.drop_with(elem_cx);
    }

    /// Convenience teardown for `Box<T>` where `T: DropWith<Alloc<'a>>` under the same `Alloc<'a>`.
    #[inline(never)]
    #[blaze::consumes]
    pub fn drop_with_alloc_inner<'a>(self, alloc: Alloc<'a>)
    where
        T: DropWith<Alloc<'a>>,
    {
        let Self { ptr, _owns } = self;
        let layout = Layout::new::<T>();
        let _dealloc = DeallocGuard { ptr: ptr.cast(), layout: (layout.size() > 0).then_some(layout), alloc };
        // SAFETY: `ptr` holds an initialized `T` uniquely owned by `self` and read out once.
        let value = unsafe { ptr.as_ptr().read() };
        value.drop_with(alloc);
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

// =================================================================================================
// RawBuf<T> — zero-stored-allocator uninitialized buffer (16 B on 64-bit)
// =================================================================================================

#[inline(always)]
const fn raw_min_non_zero_cap<T>() -> usize {
    if size_of::<T>() == 1 {
        8
    } else if size_of::<T>() <= 1024 {
        4
    } else {
        1
    }
}

/// Zero-stored-allocator uninitialized buffer of `T` (`2 * size_of::<usize>()` = 16 B on 64-bit).
///
/// Frees the backing block only (drops no `T` values): the owning container tracks initialized
/// slots. Replaces [`crate::RawBuf<T, A>`].
#[blaze::linear]
pub struct RawBuf<T> {
    ptr: NonNull<T>,
    cap: usize,
    _owns: PhantomData<T>,
}

const _: () = assert!(size_of::<RawBuf<u64>>() == 2 * size_of::<usize>());
const _: () = assert!(size_of::<Option<RawBuf<u64>>>() == 2 * size_of::<usize>());

// SAFETY: `RawBuf` uniquely owns its backing allocation and stores no allocator handle.
unsafe impl<T: Send> Send for RawBuf<T> {}
// SAFETY: `&RawBuf` exposes only raw pointers that owners borrow as `&T`.
unsafe impl<T: Sync> Sync for RawBuf<T> {}

impl<T> RawBuf<T> {
    /// Empty buffer with zero allocations (`capacity() == usize::MAX` for ZSTs).
    #[inline]
    pub const fn new() -> Self {
        Self {
            ptr: NonNull::dangling(),
            cap: if size_of::<T>() == 0 { usize::MAX } else { 0 },
            _owns: PhantomData,
        }
    }

    /// Allocates room for at least `capacity` uninitialized `T` values from `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut buf = Self::new();
        if let Err(err) = buf.try_reserve_exact(0, capacity) {
            buf.free();
            return Err(err);
        }
        Ok(buf)
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(capacity) {
            Ok(buf) => buf,
            Err(err) => fail_in(err, &alloc),
        }
    }

    /// Reconstructs a `RawBuf` from raw parts previously returned by [`Self::into_raw_parts`].
    ///
    /// # Safety
    /// `ptr` and `cap` must come from [`Self::into_raw_parts`] (or `cap == 0` with aligned
    /// dangling `ptr`) under the matching allocator.
    #[inline]
    pub const unsafe fn from_raw_parts(ptr: NonNull<T>, cap: usize) -> Self {
        Self {
            ptr,
            cap: if size_of::<T>() == 0 { usize::MAX } else { cap },
            _owns: PhantomData,
        }
    }

    /// Decomposes the buffer into `(ptr, cap)` without freeing.
    #[inline]
    #[blaze::consumes]
    pub fn into_raw_parts(self) -> (NonNull<T>, usize) {
        let Self { ptr, cap, _owns } = self;
        (ptr, cap)
    }

    #[inline(always)]
    pub const fn ptr(&self) -> *mut T {
        self.ptr.as_ptr()
    }

    #[inline(always)]
    pub const fn non_null(&self) -> NonNull<T> {
        self.ptr
    }

    #[inline(always)]
    pub const fn capacity(&self) -> usize {
        self.cap
    }

    #[inline(always)]
    pub const fn needs_to_grow(&self, len: usize, additional: usize) -> bool {
        additional > self.cap.wrapping_sub(len)
    }

    #[inline]
    fn current_layout(&self) -> Option<Layout> {
        if size_of::<T>() == 0 || self.cap == 0 {
            return None;
        }
        // SAFETY: `self.cap` succeeded `Layout::array::<T>` when allocated.
        Some(unsafe { Layout::array::<T>(self.cap).unwrap_unchecked() })
    }

    #[cold]
    #[inline(never)]
    fn grow_to(&mut self, cap: usize, overflow: AllocFailure) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        debug_assert!(size_of::<T>() != 0 && cap > self.cap);
        let Ok(layout) = Layout::array::<T>(cap) else {
            return Err(overflow);
        };
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout };
        let block = match self.current_layout() {
            None => alloc.allocate(layout),
            // SAFETY: `self.ptr` was allocated in `alloc` with `old`; `layout` is larger with same align.
            Some(old) => unsafe { alloc.grow(self.ptr.cast(), old, layout) },
        };
        let block = block.map_err(|_| refused)?;
        self.ptr = block.cast();
        self.cap = cap;
        Ok(())
    }

    /// Reserves room for at least `additional` more elements past `len` (amortized doubling).
    #[inline]
    pub fn try_reserve(&mut self, len: usize, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if !self.needs_to_grow(len, additional) {
            return Ok(());
        }
        let overflow = AllocFailure::CapacityOverflow { what: type_name::<T>(), len, additional };
        let Some(required) = len.checked_add(additional) else {
            return Err(overflow);
        };
        let target = required.max(self.cap.saturating_mul(2)).max(raw_min_non_zero_cap::<T>());
        self.grow_to(target, overflow)
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, len: usize, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve(len, additional) {
            fail_in(err, &alloc);
        }
    }

    /// Reserves room for at least `additional` more elements past `len` without doubling.
    #[inline]
    pub fn try_reserve_exact(&mut self, len: usize, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if !self.needs_to_grow(len, additional) {
            return Ok(());
        }
        let overflow = AllocFailure::CapacityOverflow { what: type_name::<T>(), len, additional };
        let Some(required) = len.checked_add(additional) else {
            return Err(overflow);
        };
        self.grow_to(required, overflow)
    }

    /// [`Self::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact(&mut self, len: usize, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve_exact(len, additional) {
            fail_in(err, &alloc);
        }
    }

    /// Shrinks the buffer to `cap` elements (`0` frees the backing block).
    pub fn try_shrink_to(&mut self, cap: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(old) = self.current_layout() else {
            return Ok(());
        };
        if cap >= self.cap {
            return Ok(());
        }
        if cap == 0 {
            // SAFETY: `self.ptr` was allocated in `alloc` with `old`.
            unsafe { alloc.deallocate(self.ptr.cast(), old) };
            self.ptr = NonNull::dangling();
            self.cap = 0;
            return Ok(());
        }
        // SAFETY: `cap < self.cap`, whose array layout already succeeded.
        let layout = unsafe { Layout::array::<T>(cap).unwrap_unchecked() };
        // SAFETY: `self.ptr` was allocated in `alloc` with `old` and `layout.size() < old.size()`.
        let block = unsafe { alloc.shrink(self.ptr.cast(), old, layout) }
            .map_err(|_| AllocFailure::Refused { what: type_name::<T>(), layout })?;
        self.ptr = block.cast();
        self.cap = cap;
        Ok(())
    }

    /// [`Self::try_shrink_to`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn shrink_to(&mut self, cap: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_shrink_to(cap) {
            fail_in(err, &alloc);
        }
    }

    /// Deallocates the backing block via `using alloc: Alloc<'_>` without dropping any `T`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, cap, _owns } = self;
        if size_of::<T>() > 0 && cap > 0 {
            // SAFETY: `cap` elements were allocated with `Layout::array::<T>(cap)` in `alloc`.
            let layout = unsafe { Layout::array::<T>(cap).unwrap_unchecked() };
            // SAFETY: `ptr` was allocated by `alloc` with `layout`, freed once.
            unsafe { alloc.deallocate(ptr.cast(), layout) };
        }
    }

    /// Consumes the buffer without deallocating (0 instructions for O(1) bump arenas).
    #[inline(always)]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { .. } = self;
    }
}

impl<'a, T> DropWith<Alloc<'a>> for RawBuf<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, cap, _owns } = self;
        if size_of::<T>() > 0 && cap > 0 {
            // SAFETY: `cap` elements were allocated with `Layout::array::<T>(cap)` in `cx`.
            let layout = unsafe { Layout::array::<T>(cap).unwrap_unchecked() };
            // SAFETY: `ptr` was allocated by `cx` with `layout`, freed once.
            unsafe { cx.deallocate(ptr.cast(), layout) };
        }
    }
}

impl<'a, T> DropWith<Bump<'a>> for RawBuf<T> {
    #[inline(always)]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { .. } = self;
    }
}

impl<'a, T> DropWith<Arena<'a>> for RawBuf<T> {
    #[inline(always)]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { .. } = self;
    }
}

// =================================================================================================
// Soa<C> — zero-stored-allocator struct-of-arrays vector (16 B on 64-bit)
// =================================================================================================

/// Zero-stored-allocator capability-threaded struct-of-arrays vector (**16 B** on 64-bit,
/// `Option<Soa<C>>` = **16 B**).
///
/// Delegates 100% of alignment-sorted single-slab layout, growth, and drop math to
/// [`crate::unmanaged_soa::RawSoa`] (Rule 30: one concept, one home). Replaces `Soa<C, A>`,
/// `FrameSoa`, and `UnmanagedSoa`.
#[blaze::linear]
pub struct Soa<C: Columns> {
    raw: RawSoa<C>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Soa<(u64, u32, u8)>>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<Soa<(u64, u32, u8)>>>() == 16);

// SAFETY: `Soa` uniquely owns its initialized column rows and stores no allocator handle.
unsafe impl<C: Columns + Send> Send for Soa<C> {}
// SAFETY: `&Soa` exposes only shared column references.
unsafe impl<C: Columns + Sync> Sync for Soa<C> {}

impl<C: Columns> Soa<C> {
    /// Creates an empty `Soa` with zero allocations (requires no `Alloc` capability).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawSoa::new() }
    }

    /// Creates an empty `Soa` with room for at least `capacity` rows in `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut soa = Self::new();
        if let Err(err) = soa.try_reserve_exact(capacity) {
            soa.free();
            return Err(err);
        }
        Ok(soa)
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(capacity) {
            Ok(soa) => soa,
            Err(err) => fail_in(err, &alloc),
        }
    }

    /// Creates an `Soa` holding `len` copies of `row`, filling one contiguous column at a time.
    pub fn try_from_elem(row: C, len: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        C: Copy,
    {
        let mut soa = Self::try_with_capacity(len)?;
        if len != 0 {
            let cols = soa.raw.cols();
            // SAFETY: `try_with_capacity(len)` ensured `cap >= len`; `C: Copy` cannot panic.
            unsafe { C::fill(row, cols, 0, len) };
            soa.raw.len = len as u32;
        }
        Ok(soa)
    }

    /// [`Self::try_from_elem`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_elem(row: C, len: usize) -> Self
    using alloc: Alloc<'_>
    where
        C: Copy,
    {
        match Self::try_from_elem(row, len) {
            Ok(soa) => soa,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    /// Reserves room for at least `additional` more rows (amortized doubling).
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: `using alloc` matches `self`'s owning allocator.
        unsafe { self.raw.try_grow_in(&alloc, additional, false) }
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve(additional) {
            fail_in(err, &alloc);
        }
    }

    /// Reserves room for at least `additional` more rows without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        // SAFETY: `using alloc` matches `self`'s owning allocator.
        unsafe { self.raw.try_grow_in(&alloc, additional, true) }
    }

    /// [`Self::try_reserve_exact`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve_exact(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve_exact(additional) {
            fail_in(err, &alloc);
        }
    }

    /// Appends `row`, returning `Err(Refused { value, why })` if growing fails.
    #[inline]
    pub fn try_push(&mut self, row: C) -> Result<(), Refused<C>> using alloc: Alloc<'_> {
        if self.raw.len == self.raw.cap {
            // SAFETY: `using alloc` matches `self`'s owning allocator.
            if let Err(why) = unsafe { self.raw.try_grow_in(&alloc, 1, false) } {
                return Err(Refused { value: row, why });
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap`.
        unsafe { self.raw.push_unchecked(row) };
        Ok(())
    }

    /// Appends `row`, panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, row: C) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_push(row) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Inserts `row` at `index`, shifting subsequent rows right by one.
    #[track_caller]
    pub fn try_insert_shift(&mut self, index: usize, row: C) -> Result<(), Refused<C>>
    using alloc: Alloc<'_>
    {
        if index > self.raw.len() {
            out_of_bounds("cap::Soa::insert_shift", index, self.raw.len());
        }
        if self.raw.len == self.raw.cap {
            // SAFETY: `using alloc` matches `self`'s owning allocator.
            if let Err(why) = unsafe { self.raw.try_grow_in(&alloc, 1, false) } {
                return Err(Refused { value: row, why });
            }
        }
        // SAFETY: `index <= len < cap`.
        unsafe { self.raw.insert_shift_unchecked(index, row) };
        Ok(())
    }

    /// [`Self::try_insert_shift`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn insert_shift(&mut self, index: usize, row: C) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_insert_shift(index, row) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Shrinks the slab to at most `max(min_cap, self.len())` rows.
    #[inline]
    pub fn try_shrink_to(&mut self, min_cap: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        // SAFETY: `using alloc` matches `self`'s owning allocator.
        unsafe { self.raw.try_shrink_to_in(&alloc, min_cap) }
    }

    /// [`Self::try_shrink_to`], panicking on allocation failure.
    #[inline]
    #[track_caller]
    pub fn shrink_to(&mut self, min_cap: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_shrink_to(min_cap) {
            fail_in(err, &alloc);
        }
    }

    /// Shrinks the slab to fit `self.len()`.
    #[inline]
    #[track_caller]
    pub fn shrink_to_fit(&mut self) using alloc: Alloc<'_> {
        self.shrink_to(0);
    }

    /// Clones `self` into a fresh `Soa` backed by `using alloc: Alloc<'_>`.
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        C: CloneColumns,
    {
        let mut raw = RawSoa::<C>::new();
        if raw.needs_to_grow(self.len()) {
            // SAFETY: `raw` is empty (no prior slab).
            unsafe { raw.try_grow_in(&alloc, self.len(), true)? };
        }
        let mut guard = DropGuard::new(raw, |r| {
            // SAFETY: `r` was allocated in `alloc` above.
            unsafe { r.free_in(&alloc) };
        });
        // SAFETY: `guard` is empty with `capacity >= self.len()`.
        unsafe { guard.clone_rows_from(&self.raw) };
        Ok(Self { raw: DropGuard::dismiss(guard) })
    }

    /// [`Self::try_clone_in`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        C: CloneColumns,
    {
        match self.try_clone_in() {
            Ok(copy) => copy,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<C> {
        self.raw.pop()
    }

    #[inline]
    pub fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        self.raw.get(row)
    }

    #[inline]
    pub fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        self.raw.get_mut(row)
    }

    #[inline]
    #[track_caller]
    pub fn replace(&mut self, row: usize, new: C) -> C {
        self.raw.replace(row, new)
    }

    #[inline]
    #[track_caller]
    pub fn set(&mut self, row: usize, new: C) {
        self.raw.set(row, new)
    }

    #[inline]
    #[track_caller]
    pub fn remove_swap(&mut self, row: usize) -> C {
        self.raw.remove_swap(row)
    }

    #[inline]
    #[track_caller]
    pub fn remove_shift(&mut self, row: usize) -> C {
        self.raw.remove_shift(row)
    }

    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        self.raw.truncate(new_len)
    }

    #[inline]
    pub fn clear(&mut self) {
        self.raw.truncate(0)
    }

    #[inline]
    pub fn column<const I: usize>(&self) -> &[<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        self.raw.column::<I>()
    }

    #[inline]
    pub fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        self.raw.column_mut::<I>()
    }

    #[inline]
    pub fn columns(&self) -> C::Slices<'_> {
        self.raw.columns()
    }

    #[inline]
    pub fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        self.raw.columns_mut()
    }

    #[inline]
    pub fn iter(&self) -> SoaIter<'_, C> {
        self.raw.iter()
    }

    #[inline]
    pub fn retain_with_flags(&mut self, kept: &[bool]) {
        self.raw.retain_with_flags(kept)
    }

    /// Drops all live rows and deallocates the single slab via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { raw } = self;
        // SAFETY: `raw` was allocated by `alloc` and `self` is consumed once.
        unsafe { raw.free_in(&alloc) };
    }

    /// Drops live rows without deallocating the slab (0 instructions when `!needs_drop::<C>()`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { mut raw } = self;
        if mem::needs_drop::<C>() {
            // SAFETY: rows `0..raw.len` hold initialized values owned by `self`.
            unsafe { raw.drop_elements() };
        }
    }
}

impl<'a, C: Columns> DropWith<Alloc<'a>> for Soa<C> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { raw } = self;
        // SAFETY: `raw` was allocated in `cx` and `self` is consumed once.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, C: Columns> DropWith<Bump<'a>> for Soa<C> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { mut raw } = self;
        if mem::needs_drop::<C>() {
            // SAFETY: rows `0..raw.len` hold initialized values owned by `self`.
            unsafe { raw.drop_elements() };
        }
    }
}

impl<'a, C: Columns> DropWith<Arena<'a>> for Soa<C> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { mut raw } = self;
        if mem::needs_drop::<C>() {
            // SAFETY: rows `0..raw.len` hold initialized values owned by `self`.
            unsafe { raw.drop_elements() };
        }
    }
}

// =================================================================================================
// VecDeque<T> — zero-stored-allocator power-of-two ring buffer (24 B on 64-bit)
// =================================================================================================

const DEQUE_MAX_CAP: u32 = 1 << 31;
const DEQUE_MIN_CAP: u32 = 4;

/// Zero-stored-allocator capability-threaded ring buffer (**24 B** on 64-bit, `Option<Self>` =
/// **24 B**). Replaces `VecDeque<T, A>`, `ADeque`, and `FrameDeque`.
#[blaze::linear]
pub struct VecDeque<T> {
    ptr: NonNull<T>,
    head: u32,
    len: u32,
    cap: u32,
    _owns: PhantomData<T>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<VecDeque<u64>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<VecDeque<u64>>>() == 24);

// SAFETY: `VecDeque` uniquely owns its initialized elements and stores no allocator handle.
unsafe impl<T: Send> Send for VecDeque<T> {}
// SAFETY: `&VecDeque` exposes only `&T`.
unsafe impl<T: Sync> Sync for VecDeque<T> {}

/// Drops `len` elements starting at `head` in a power-of-two ring of `cap` slots.
///
/// # Safety
/// Slots `(head + i) & (cap - 1)` for `i < len` hold initialized `T` values owned by caller.
#[inline]
unsafe fn drop_ring_elements<T>(ptr: NonNull<T>, head: u32, len: u32, cap: u32) {
    if !mem::needs_drop::<T>() || len == 0 {
        return;
    }
    let first_len = (cap - head).min(len) as usize;
    let second_len = (len as usize) - first_len;
    let second_guard = DropGuard::new(second_len, |n| {
        if n > 0 {
            // SAFETY: slots `0..n` hold initialized tail elements of the wrapped ring.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr.as_ptr(), n)) };
        }
    });
    // SAFETY: slots `head..head + first_len` hold initialized front elements of the ring.
    unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr.as_ptr().add(head as usize), first_len)) };
    drop(second_guard);
}

/// Drops all elements and frees the ring's backing block in `alloc` (panic-safe).
///
/// # Safety
/// Same as [`drop_ring_elements`], and when `size_of::<T>() > 0 && cap > 0`, `ptr` was allocated
/// in `alloc` with `Layout::array::<T>(cap as usize)`.
#[inline]
unsafe fn free_ring_parts<T>(ptr: NonNull<T>, head: u32, len: u32, cap: u32, alloc: &Alloc<'_>) {
    let layout = if size_of::<T>() > 0 && cap > 0 {
        // SAFETY: `cap` succeeded `Layout::array::<T>` when allocated.
        Some(unsafe { Layout::array::<T>(cap as usize).unwrap_unchecked() })
    } else {
        None
    };
    let _dealloc = DropGuard::new(layout, |layout| {
        if let Some(layout) = layout {
            // SAFETY: `ptr` was allocated in `alloc` with `layout`, freed once.
            unsafe { alloc.deallocate(ptr.cast(), layout) };
        }
    });
    // SAFETY: caller's contract.
    unsafe { drop_ring_elements(ptr, head, len, cap) };
}

impl<T> VecDeque<T> {
    /// Creates an empty ring buffer with zero allocations (requires no `Alloc` capability).
    #[inline]
    pub const fn new() -> Self {
        Self {
            ptr: NonNull::dangling(),
            head: 0,
            len: 0,
            cap: if size_of::<T>() == 0 { DEQUE_MAX_CAP } else { 0 },
            _owns: PhantomData,
        }
    }

    /// Creates an empty ring with room for at least `capacity` elements in `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut q = Self::new();
        if let Err(err) = q.try_reserve(capacity) {
            q.free();
            return Err(err);
        }
        Ok(q)
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(capacity) {
            Ok(q) => q,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn capacity(&self) -> usize {
        self.cap as usize
    }

    #[inline(always)]
    fn slot(&self, i: u32) -> *mut T {
        let at = self.head.wrapping_add(i) & self.cap.wrapping_sub(1);
        // SAFETY: `at < cap`, inside the ring's backing buffer (or dangling for ZST).
        unsafe { self.ptr.as_ptr().add(at as usize) }
    }

    #[cold]
    #[inline(never)]
    fn try_grow_to(&mut self, wanted: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let overflow = AllocFailure::CapacityOverflow {
            what: type_name::<T>(),
            len: self.len(),
            additional: wanted.saturating_sub(self.len()),
        };
        if wanted > DEQUE_MAX_CAP as usize || size_of::<T>() == 0 {
            return Err(overflow);
        }
        let new_cap = (wanted as u32).max(DEQUE_MIN_CAP).next_power_of_two();
        let layout = Layout::array::<T>(new_cap as usize).map_err(|_| overflow)?;
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout };
        let block = alloc.allocate(layout).map_err(|_| refused)?;
        let fresh: NonNull<T> = block.cast();
        let len = self.len as usize;
        if len > 0 {
            let first = (self.cap - self.head).min(self.len) as usize;
            let head = self.head as usize;
            // SAFETY: front segment `head..head + first` and wrapped segment `0..len - first`
            // hold all `len` initialized values; `fresh` is disjoint with room for `new_cap >= len`.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr().add(head), fresh.as_ptr(), first);
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), fresh.as_ptr().add(first), len - first);
            }
        }
        let old_ptr = self.ptr;
        let old_cap = self.cap;
        self.ptr = fresh;
        self.head = 0;
        self.cap = new_cap;
        if old_cap > 0 {
            // SAFETY: `old_cap` succeeded `Layout::array::<T>` when `old_ptr` was allocated.
            let old_layout = unsafe { Layout::array::<T>(old_cap as usize).unwrap_unchecked() };
            // SAFETY: all elements moved into `fresh`; `old_ptr` was allocated in `alloc`.
            unsafe { alloc.deallocate(old_ptr.cast(), old_layout) };
        }
        Ok(())
    }

    #[inline]
    fn try_room(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if self.len < self.cap {
            return Ok(());
        }
        self.try_grow_to(self.len() + 1)
    }

    /// Reserves room for at least `additional` more elements.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        let wanted = self.len().checked_add(additional).ok_or(AllocFailure::CapacityOverflow {
            what: type_name::<T>(),
            len: self.len(),
            additional,
        })?;
        if wanted <= self.capacity() {
            return Ok(());
        }
        self.try_grow_to(wanted)
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve(additional) {
            fail_in(err, &alloc);
        }
    }

    /// Appends `value` to the back; returns `Err(Refused { value, why })` on failure.
    #[inline]
    pub fn try_push_back(&mut self, value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        if let Err(why) = self.try_room() {
            return Err(Refused { value, why });
        }
        // SAFETY: `self.len < self.cap`, so back slot is empty and in bounds.
        unsafe { self.slot(self.len).write(value) };
        self.len += 1;
        Ok(())
    }

    /// [`Self::try_push_back`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_back(&mut self, value: T) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_push_back(value) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Prepends `value` to the front; returns `Err(Refused { value, why })` on failure.
    #[inline]
    pub fn try_push_front(&mut self, value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        if let Err(why) = self.try_room() {
            return Err(Refused { value, why });
        }
        self.head = self.head.wrapping_sub(1) & self.cap.wrapping_sub(1);
        // SAFETY: `self.len < self.cap`, so new front slot is empty and in bounds.
        unsafe { self.slot(0).write(value) };
        self.len += 1;
        Ok(())
    }

    /// [`Self::try_push_front`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn push_front(&mut self, value: T) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_push_front(value) {
            fail_in(refused.why, &alloc);
        }
    }

    /// Extends the back with items yielded by `iter`.
    pub fn try_extend(&mut self, iter: impl IntoIterator<Item = T>) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        if lower > 0 {
            self.try_reserve(lower)?;
        }
        for item in iter {
            self.try_push_back(item).map_err(|r| r.why)?;
        }
        Ok(())
    }

    /// [`Self::try_extend`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn extend(&mut self, iter: impl IntoIterator<Item = T>) using alloc: Alloc<'_> {
        if let Err(err) = self.try_extend(iter) {
            fail_in(err, &alloc);
        }
    }

    /// Removes and returns the front element, or `None` if empty.
    #[inline]
    pub fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        // SAFETY: slot `0` is initialized and live.
        let value = unsafe { self.slot(0).read() };
        self.head = self.head.wrapping_add(1) & self.cap.wrapping_sub(1);
        self.len -= 1;
        Some(value)
    }

    /// Removes and returns the back element, or `None` if empty.
    #[inline]
    pub fn pop_back(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: slot `self.len` (old `len - 1`) is initialized and live.
        Some(unsafe { self.slot(self.len).read() })
    }

    #[inline]
    pub fn front(&self) -> Option<&T> {
        self.get(0)
    }

    #[inline]
    pub fn front_mut(&mut self) -> Option<&mut T> {
        self.get_mut(0)
    }

    #[inline]
    pub fn back(&self) -> Option<&T> {
        if self.len == 0 { None } else { self.get((self.len - 1) as usize) }
    }

    #[inline]
    pub fn back_mut(&mut self) -> Option<&mut T> {
        if self.len == 0 { None } else { self.get_mut((self.len - 1) as usize) }
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len() {
            return None;
        }
        // SAFETY: `index < self.len`, initialized slot borrowed for `&self`.
        Some(unsafe { &*self.slot(index as u32) })
    }

    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index >= self.len() {
            return None;
        }
        // SAFETY: `index < self.len`, initialized slot uniquely borrowed for `&mut self`.
        Some(unsafe { &mut *self.slot(index as u32) })
    }

    /// Returns the front and wrapped back contiguous slices of the ring.
    #[inline]
    pub fn as_slices(&self) -> (&[T], &[T]) {
        if self.len == 0 {
            return (&[], &[]);
        }
        let first_len = (self.cap - self.head).min(self.len) as usize;
        let second_len = self.len() - first_len;
        // SAFETY: front segment `head..head + first_len` and wrapped `0..second_len` are disjoint
        // initialized slices inside `self.ptr[..self.cap]`.
        unsafe {
            let first = slice::from_raw_parts(self.ptr.as_ptr().add(self.head as usize), first_len);
            let second = slice::from_raw_parts(self.ptr.as_ptr(), second_len);
            (first, second)
        }
    }

    /// Returns mutable front and wrapped back contiguous slices of the ring.
    #[inline]
    pub fn as_mut_slices(&mut self) -> (&mut [T], &mut [T]) {
        if self.len == 0 {
            return (&mut [], &mut []);
        }
        let first_len = (self.cap - self.head).min(self.len) as usize;
        let second_len = self.len() - first_len;
        // SAFETY: `head + first_len <= cap` and `second_len <= head`, so the two slices are
        // strictly non-overlapping initialized regions of `self.ptr`.
        unsafe {
            let first = slice::from_raw_parts_mut(self.ptr.as_ptr().add(self.head as usize), first_len);
            let second = slice::from_raw_parts_mut(self.ptr.as_ptr(), second_len);
            (first, second)
        }
    }

    /// Drops all elements while retaining the backing allocation.
    #[inline]
    pub fn clear(&mut self) {
        let head = self.head;
        let len = self.len;
        let cap = self.cap;
        self.head = 0;
        self.len = 0;
        // SAFETY: `len` slots starting at `head` held initialized values no longer counted.
        unsafe { drop_ring_elements(self.ptr, head, len, cap) };
    }

    /// Shortens the ring to at most `new_len` elements from the back.
    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        while self.len() > new_len {
            let _ = self.pop_back();
        }
    }

    #[inline]
    pub fn iter(&self) -> DequeIter<'_, T> {
        let (front, back) = self.as_slices();
        DequeIter { front: front.iter(), back: back.iter() }
    }

    #[inline]
    pub fn iter_mut(&mut self) -> DequeIterMut<'_, T> {
        let (front, back) = self.as_mut_slices();
        DequeIterMut { front: front.iter_mut(), back: back.iter_mut() }
    }

    /// Drops all elements and frees the backing block via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, head, len, cap, _owns } = self;
        // SAFETY: `ptr` was allocated in `alloc` with `cap` slots and `len` live entries.
        unsafe { free_ring_parts(ptr, head, len, cap, &alloc) };
    }

    /// Drops live elements without freeing the backing block (0 instructions when `!needs_drop::<T>()`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ptr, head, len, cap, _owns } = self;
        // SAFETY: `len` slots starting at `head` hold initialized values owned by `self`.
        unsafe { drop_ring_elements(ptr, head, len, cap) };
    }
}

impl<'a, T> DropWith<Alloc<'a>> for VecDeque<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, head, len, cap, _owns } = self;
        // SAFETY: `ptr` was allocated in `cx` with `cap` slots and `len` live entries.
        unsafe { free_ring_parts(ptr, head, len, cap, &cx) };
    }
}

impl<'a, T> DropWith<Bump<'a>> for VecDeque<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ptr, head, len, cap, _owns } = self;
        // SAFETY: `len` slots starting at `head` hold initialized values owned by `self`.
        unsafe { drop_ring_elements(ptr, head, len, cap) };
    }
}

impl<'a, T> DropWith<Arena<'a>> for VecDeque<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ptr, head, len, cap, _owns } = self;
        // SAFETY: `len` slots starting at `head` hold initialized values owned by `self`.
        unsafe { drop_ring_elements(ptr, head, len, cap) };
    }
}

impl<T> Index<usize> for VecDeque<T> {
    type Output = T;

    #[inline]
    #[track_caller]
    fn index(&self, index: usize) -> &T {
        match self.get(index) {
            Some(v) => v,
            None => out_of_bounds("cap::VecDeque::index", index, self.len()),
        }
    }
}

impl<T> IndexMut<usize> for VecDeque<T> {
    #[inline]
    #[track_caller]
    fn index_mut(&mut self, index: usize) -> &mut T {
        let len = self.len();
        match self.get_mut(index) {
            Some(v) => v,
            None => out_of_bounds("cap::VecDeque::index_mut", index, len),
        }
    }
}

impl<T: PartialEq> PartialEq for VecDeque<T> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl<T: Eq> Eq for VecDeque<T> {}

/// Shared iterator over a [`VecDeque`] from front to back.
pub struct DequeIter<'a, T> {
    front: slice::Iter<'a, T>,
    back: slice::Iter<'a, T>,
}

impl<'a, T> Iterator for DequeIter<'a, T> {
    type Item = &'a T;

    #[inline]
    fn next(&mut self) -> Option<&'a T> {
        self.front.next().or_else(|| self.back.next())
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.front.len() + self.back.len();
        (len, Some(len))
    }
}

impl<'a, T> DoubleEndedIterator for DequeIter<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a T> {
        self.back.next_back().or_else(|| self.front.next_back())
    }
}

impl<T> ExactSizeIterator for DequeIter<'_, T> {}
impl<T> FusedIterator for DequeIter<'_, T> {}

/// Mutable iterator over a [`VecDeque`] from front to back.
pub struct DequeIterMut<'a, T> {
    front: slice::IterMut<'a, T>,
    back: slice::IterMut<'a, T>,
}

impl<'a, T> Iterator for DequeIterMut<'a, T> {
    type Item = &'a mut T;

    #[inline]
    fn next(&mut self) -> Option<&'a mut T> {
        self.front.next().or_else(|| self.back.next())
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.front.len() + self.back.len();
        (len, Some(len))
    }
}

impl<'a, T> DoubleEndedIterator for DequeIterMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut T> {
        self.back.next_back().or_else(|| self.front.next_back())
    }
}

impl<T> ExactSizeIterator for DequeIterMut<'_, T> {}
impl<T> FusedIterator for DequeIterMut<'_, T> {}

// =================================================================================================
// BTreeMap<K, V> & BTreeSet<T> — zero-stored-allocator B-tree (24 B on 64-bit)
// =================================================================================================

/// Zero-stored-allocator capability-threaded ordered B-tree map (**24 B** on 64-bit).
///
/// Delegates 100% of cache-line-aligned `B = 8` node splitting, merging, and balancing to
/// [`crate::btree::RawBTree`] (Rule 30: one concept, one home). Replaces `BTreeMap<K, V, A>` and
/// `ABTreeMap`.
#[blaze::linear]
pub struct BTreeMap<K, V> {
    raw: RawBTree<K, V>,
}

/// Zero-stored-allocator capability-threaded ordered B-tree set (**24 B** on 64-bit): a thin
/// wrapper over [`BTreeMap<T, ()>`]. Replaces `BTreeSet<T, A>` and `ABTreeSet`.
#[blaze::linear]
pub struct BTreeSet<T> {
    map: BTreeMap<T, ()>,
}

const _: () = assert!(size_of::<BTreeMap<u64, u64>>() == 3 * size_of::<usize>());
const _: () = assert!(size_of::<BTreeSet<u64>>() == 3 * size_of::<usize>());

impl<K, V> BTreeMap<K, V> {
    /// Creates an empty map with zero allocations (requires no `Alloc` capability).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawBTree::new() }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.raw.len()
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    #[inline]
    pub fn iter(&self) -> btree::Iter<'_, K, V> {
        self.raw.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> btree::IterMut<'_, K, V> {
        self.raw.iter_mut()
    }

    #[inline]
    pub fn keys(&self) -> btree::Keys<'_, K, V> {
        self.raw.keys()
    }

    #[inline]
    pub fn values(&self) -> btree::Values<'_, K, V> {
        self.raw.values()
    }

    #[inline]
    pub fn values_mut(&mut self) -> btree::ValuesMut<'_, K, V> {
        self.raw.values_mut()
    }

    #[inline]
    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        self.raw.first_key_value()
    }

    #[inline]
    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        self.raw.last_key_value()
    }

    /// Removes and returns the minimum `(K, V)` entry, freeing emptied nodes in `using alloc`.
    #[inline]
    pub fn pop_first(&mut self) -> Option<(K, V)> using alloc: Alloc<'_> {
        self.raw.pop_first_in(&alloc)
    }

    /// Removes and returns the maximum `(K, V)` entry, freeing emptied nodes in `using alloc`.
    #[inline]
    pub fn pop_last(&mut self) -> Option<(K, V)> using alloc: Alloc<'_> {
        self.raw.pop_last_in(&alloc)
    }

    /// Drops all entries and frees every node via `using alloc: Alloc<'_>`.
    #[inline]
    pub fn clear(&mut self) using alloc: Alloc<'_> {
        self.raw.clear_in(&alloc);
    }

    /// Deep-clones `self` into `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        K: Clone,
        V: Clone,
    {
        Ok(Self { raw: self.raw.try_clone_in(&alloc)? })
    }

    /// [`Self::try_clone_in`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        K: Clone,
        V: Clone,
    {
        match self.try_clone_in() {
            Ok(copy) => copy,
            Err(err) => fail_in(err, &alloc),
        }
    }

    /// Drops all entries and frees every node via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { raw } = self;
        // SAFETY: every node in `raw` was allocated in `alloc`.
        unsafe { raw.free_in(&alloc) };
    }

    /// Drops live entries without freeing nodes (0 instructions when `!needs_drop::<(K, V)>()`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<K: Ord, V> BTreeMap<K, V> {
    #[inline]
    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.raw.get(key)
    }

    #[inline]
    pub fn get_key_value<Q: Ord + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
    {
        self.raw.get_key_value(key)
    }

    #[inline]
    pub fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.raw.get_mut(key)
    }

    #[inline]
    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.raw.contains_key(key)
    }

    #[inline]
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
    using alloc: Alloc<'_>
    {
        self.raw.try_insert_in(&alloc, key, value)
    }

    #[inline]
    #[track_caller]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> using alloc: Alloc<'_> {
        match self.try_insert(key, value) {
            Ok(old) => old,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    #[inline]
    pub fn remove<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<V>
    using alloc: Alloc<'_>
    where
        K: Borrow<Q>,
    {
        self.remove_entry(key).map(|(_, v)| v)
    }

    #[inline]
    pub fn remove_entry<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<(K, V)>
    using alloc: Alloc<'_>
    where
        K: Borrow<Q>,
    {
        self.raw.remove_entry_in(&alloc, key)
    }

    #[inline]
    pub fn retain(&mut self, keep: impl FnMut(&K, &mut V) -> bool) using alloc: Alloc<'_> {
        self.raw.retain_in(&alloc, keep);
    }

    #[inline]
    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> btree::Range<'_, K, V>
    where
        K: Borrow<Q>,
    {
        self.raw.range(range)
    }
}

impl<'a, K, V> DropWith<Alloc<'a>> for BTreeMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { raw } = self;
        // SAFETY: every node in `raw` was allocated in `cx`.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, K, V> DropWith<Bump<'a>> for BTreeMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<'a, K, V> DropWith<Arena<'a>> for BTreeMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { raw } = self;
        raw.drop_elements_only();
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for BTreeMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl<K: Eq, V: Eq> Eq for BTreeMap<K, V> {}

impl<T> BTreeSet<T> {
    /// Creates an empty set with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { map: BTreeMap::new() }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.map.len()
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline]
    pub fn iter(&self) -> btree::Keys<'_, T, ()> {
        self.map.keys()
    }

    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.map.first_key_value().map(|(k, _)| k)
    }

    #[inline]
    pub fn last(&self) -> Option<&T> {
        self.map.last_key_value().map(|(k, _)| k)
    }

    #[inline]
    pub fn pop_first(&mut self) -> Option<T> using alloc: Alloc<'_> {
        self.map.pop_first().map(|(k, ())| k)
    }

    #[inline]
    pub fn pop_last(&mut self) -> Option<T> using alloc: Alloc<'_> {
        self.map.pop_last().map(|(k, ())| k)
    }

    #[inline]
    pub fn clear(&mut self) using alloc: Alloc<'_> {
        self.map.clear();
    }

    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        Ok(Self { map: self.map.try_clone_in()? })
    }

    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        Self { map: self.map.clone_in() }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { map: BTreeMap { raw } } = self;
        // SAFETY: every node in `raw` was allocated in `alloc`.
        unsafe { raw.free_in(&alloc) };
    }

    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { map: BTreeMap { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<T: Ord> BTreeSet<T> {
    #[inline]
    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.map.contains_key(value)
    }

    #[inline]
    pub fn get<Q: Ord + ?Sized>(&self, value: &Q) -> Option<&T>
    where
        T: Borrow<Q>,
    {
        self.map.get_key_value(value).map(|(k, _)| k)
    }

    #[inline]
    pub fn try_insert(&mut self, value: T) -> Result<bool, Refused<T>> using alloc: Alloc<'_> {
        match self.map.try_insert(value, ()) {
            Ok(prev) => Ok(prev.is_none()),
            Err(Refused { value: (v, ()), why }) => Err(Refused { value: v, why }),
        }
    }

    #[inline]
    #[track_caller]
    pub fn insert(&mut self, value: T) -> bool using alloc: Alloc<'_> {
        match self.try_insert(value) {
            Ok(added) => added,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    #[inline]
    pub fn remove<Q: Ord + ?Sized>(&mut self, value: &Q) -> bool
    using alloc: Alloc<'_>
    where
        T: Borrow<Q>,
    {
        self.map.remove(value).is_some()
    }

    #[inline]
    pub fn take<Q: Ord + ?Sized>(&mut self, value: &Q) -> Option<T>
    using alloc: Alloc<'_>
    where
        T: Borrow<Q>,
    {
        self.map.remove_entry(value).map(|(k, ())| k)
    }

    #[inline]
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) using alloc: Alloc<'_> {
        self.map.retain(|k, ()| keep(k));
    }
}

impl<'a, T> DropWith<Alloc<'a>> for BTreeSet<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { map: BTreeMap { raw } } = self;
        // SAFETY: every node in `raw` was allocated in `cx`.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, T> DropWith<Bump<'a>> for BTreeSet<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { map: BTreeMap { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<'a, T> DropWith<Arena<'a>> for BTreeSet<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { map: BTreeMap { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<T: PartialEq> PartialEq for BTreeSet<T> {
    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<T: Eq> Eq for BTreeSet<T> {}

// =================================================================================================
// Arc<T> & Rc<T> — zero-stored-allocator reference-counted pointers (8 B on 64-bit)
// =================================================================================================

#[repr(C)]
struct ArcInner<T> {
    strong: AtomicUsize,
    value: T,
}

/// Zero-stored-allocator atomically reference-counted pointer (**8 B** on 64-bit, `Option<Self>`
/// = **8 B**). Replaces `Arc<T, A>` and `AArc<T>`.
#[blaze::linear]
pub struct Arc<T> {
    ptr: NonNull<ArcInner<T>>,
    _owns: PhantomData<ArcInner<T>>,
}

const _: () = assert!(size_of::<Arc<u64>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<Arc<u64>>>() == size_of::<usize>());

// SAFETY: `Arc<T>` shares `&T` across threads (`T: Sync`) and the last handle drops `T` (`T: Send`).
unsafe impl<T: Send + Sync> Send for Arc<T> {}
// SAFETY: `&Arc<T>` can create a new handle via `share()` on another thread.
unsafe impl<T: Send + Sync> Sync for Arc<T> {}

impl<T> Arc<T> {
    /// Allocates a new `Arc<T>` holding `value` from `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_new(value: T) -> Result<Self, Refused<T>> using alloc: Alloc<'_> {
        let layout = Layout::new::<ArcInner<T>>();
        let Ok(block) = alloc.allocate(layout) else {
            return Err(Refused {
                value,
                why: AllocFailure::Refused { what: type_name::<T>(), layout },
            });
        };
        let ptr: NonNull<ArcInner<T>> = block.cast();
        // SAFETY: `ptr` is freshly allocated for `ArcInner<T>`.
        unsafe { ptr.as_ptr().write(ArcInner { strong: AtomicUsize::new(1), value }) };
        Ok(Self { ptr, _owns: PhantomData })
    }

    /// [`Self::try_new`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn new(value: T) -> Self using alloc: Alloc<'_> {
        match Self::try_new(value) {
            Ok(arc) => arc,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    #[inline]
    fn inner(&self) -> &ArcInner<T> {
        // SAFETY: `self.ptr` points to a live `ArcInner<T>` whose strong count includes `self`.
        unsafe { self.ptr.as_ref() }
    }

    /// Increments the strong count and returns a new owned handle (needs no allocator).
    #[inline]
    pub fn share(&self) -> Self {
        let prev = self.inner().strong.fetch_add(1, Relaxed);
        if prev > MOST_COUNT {
            abort_count_overflow("cap::Arc");
        }
        Self { ptr: self.ptr, _owns: PhantomData }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        self.inner().strong.load(Acquire)
    }

    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    /// Returns a mutable reference to the inner `T` iff this is the unique handle.
    #[inline]
    pub fn get_mut(&mut self) -> Option<&mut T> {
        if self.inner().strong.load(Acquire) != 1 {
            return None;
        }
        // SAFETY: `strong == 1` with `Acquire` synchronization and `&mut self` guarantees sole access.
        Some(unsafe { &mut (*self.ptr.as_ptr()).value })
    }

    /// Returns a mutable reference to the inner `T`, cloning into a fresh allocation if shared.
    pub fn make_mut(&mut self) -> &mut T
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        if self.inner().strong.load(Acquire) != 1 {
            let Self { ptr: new_ptr, _owns } = Self::new((**self).clone());
            let old_ptr = mem::replace(&mut self.ptr, new_ptr);
            // SAFETY: `old_ptr` was allocated in `alloc` and we owned one strong count.
            unsafe { release_arc(old_ptr, Some(&alloc)) };
        }
        // SAFETY: this handle is now uniquely owned (`strong == 1`).
        unsafe { &mut (*self.ptr.as_ptr()).value }
    }

    /// Unwraps the inner `T` and frees the block if this is the only handle; otherwise returns `Err(self)`.
    #[inline]
    #[blaze::consumes]
    pub fn try_unwrap(self) -> Result<T, Self> using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` points to a live `ArcInner<T>` whose strong count includes this handle.
        if unsafe { (*ptr.as_ptr()).strong.compare_exchange(1, 0, Relaxed, Relaxed) }.is_err() {
            return Err(Self { ptr, _owns });
        }
        atomic::fence(Acquire);
        // SAFETY: strong count transitioned 1 -> 0 with Acquire fence; value is uniquely ours.
        let value = unsafe { ptr::read(&(*ptr.as_ptr()).value) };
        // SAFETY: `ptr` was allocated in `alloc` with `Layout::new::<ArcInner<T>>()`.
        unsafe { alloc.deallocate(ptr.cast(), Layout::new::<ArcInner<T>>()) };
        Ok(value)
    }

    /// Releases this handle, dropping `T` and freeing the block via `using alloc: Alloc<'_>` if last.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `alloc` and `self` owns one strong count.
        unsafe { release_arc(ptr, Some(&alloc)) };
    }

    /// Releases this handle in a bump arena (drops `T` if last and `needs_drop::<T>()`, never calls
    /// `deallocate`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; arena reclaims the block in O(1).
        unsafe { release_arc(ptr, None) };
    }
}

/// Decrements strong count; on last handle drops `T` and optionally frees the block in `alloc`.
///
/// # Safety
/// `ptr` points to a live `ArcInner<T>` whose strong count includes this consumed handle; if
/// `alloc` is `Some(a)`, `ptr` was allocated in `a` with `Layout::new::<ArcInner<T>>()`.
#[inline]
unsafe fn release_arc<T>(ptr: NonNull<ArcInner<T>>, alloc: Option<&Alloc<'_>>) {
    // SAFETY: `ptr` is live while our strong count is held.
    if unsafe { (*ptr.as_ptr()).strong.fetch_sub(1, Release) } != 1 {
        return;
    }
    atomic::fence(Acquire);
    let _dealloc = DropGuard::new(alloc, |alloc| {
        if let Some(a) = alloc {
            // SAFETY: last handle; `ptr` was allocated in `a` with `Layout::new::<ArcInner<T>>()`.
            unsafe { a.deallocate(ptr.cast(), Layout::new::<ArcInner<T>>()) };
        }
    });
    if mem::needs_drop::<T>() {
        // SAFETY: strong count reached 0 after Acquire fence; `value` is dropped once.
        unsafe { ptr::drop_in_place(&raw mut (*ptr.as_ptr()).value) };
    }
}

impl<'a, T> DropWith<Alloc<'a>> for Arc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `cx` and `self` owns one strong count.
        unsafe { release_arc(ptr, Some(&cx)) };
    }
}

impl<'a, T> DropWith<Bump<'a>> for Arc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; bump arena reclaims the block in O(1).
        unsafe { release_arc(ptr, None) };
    }
}

impl<'a, T> DropWith<Arena<'a>> for Arc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; arena reclaims the block in O(1).
        unsafe { release_arc(ptr, None) };
    }
}

impl<T> Deref for Arc<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.inner().value
    }
}

impl<T> AsRef<T> for Arc<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.inner().value
    }
}

impl<T> Borrow<T> for Arc<T> {
    #[inline]
    fn borrow(&self) -> &T {
        &self.inner().value
    }
}

impl<T: PartialEq> PartialEq for Arc<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for Arc<T> {}

impl<T: PartialOrd> PartialOrd for Arc<T> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }
}

impl<T: Ord> Ord for Arc<T> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        (**self).cmp(&**other)
    }
}

impl<T: Hash> Hash for Arc<T> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

#[repr(C)]
struct RcInner<T> {
    strong: Cell<usize>,
    value: T,
}

/// Zero-stored-allocator single-threaded reference-counted pointer (**8 B** on 64-bit,
/// `Option<Self>` = **8 B**). Replaces `Rc<T, A>` and `ARc<T>`.
#[blaze::linear]
pub struct Rc<T> {
    ptr: NonNull<RcInner<T>>,
    _owns: PhantomData<RcInner<T>>,
}

const _: () = assert!(size_of::<Rc<u64>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<Rc<u64>>>() == size_of::<usize>());

impl<T> Rc<T> {
    /// Allocates a new `Rc<T>` holding `value` from `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_new(value: T) -> Result<Self, Refused<T>> using alloc: Alloc<'_> {
        let layout = Layout::new::<RcInner<T>>();
        let Ok(block) = alloc.allocate(layout) else {
            return Err(Refused {
                value,
                why: AllocFailure::Refused { what: type_name::<T>(), layout },
            });
        };
        let ptr: NonNull<RcInner<T>> = block.cast();
        // SAFETY: `ptr` is freshly allocated for `RcInner<T>`.
        unsafe { ptr.as_ptr().write(RcInner { strong: Cell::new(1), value }) };
        Ok(Self { ptr, _owns: PhantomData })
    }

    /// [`Self::try_new`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn new(value: T) -> Self using alloc: Alloc<'_> {
        match Self::try_new(value) {
            Ok(rc) => rc,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    #[inline]
    fn inner(&self) -> &RcInner<T> {
        // SAFETY: `self.ptr` points to a live `RcInner<T>` whose strong count includes `self`.
        unsafe { self.ptr.as_ref() }
    }

    /// Increments the strong count and returns a new owned handle (needs no allocator).
    #[inline]
    pub fn share(&self) -> Self {
        let now = self.inner().strong.get();
        if now > MOST_COUNT {
            abort_count_overflow("cap::Rc");
        }
        self.inner().strong.set(now + 1);
        Self { ptr: self.ptr, _owns: PhantomData }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        self.inner().strong.get()
    }

    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    #[inline]
    pub fn get_mut(&mut self) -> Option<&mut T> {
        if self.inner().strong.get() != 1 {
            return None;
        }
        // SAFETY: single-threaded and `strong == 1` with `&mut self` guarantees sole access.
        Some(unsafe { &mut (*self.ptr.as_ptr()).value })
    }

    pub fn make_mut(&mut self) -> &mut T
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        if self.inner().strong.get() != 1 {
            let Self { ptr: new_ptr, _owns } = Self::new((**self).clone());
            let old_ptr = mem::replace(&mut self.ptr, new_ptr);
            // SAFETY: `old_ptr` was allocated in `alloc` and we owned one strong count.
            unsafe { release_rc(old_ptr, Some(&alloc)) };
        }
        // SAFETY: this handle is now uniquely owned (`strong == 1`).
        unsafe { &mut (*self.ptr.as_ptr()).value }
    }

    #[inline]
    #[blaze::consumes]
    pub fn try_unwrap(self) -> Result<T, Self> using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` points to a live `RcInner<T>` whose strong count includes this handle.
        let strong = unsafe { &(*ptr.as_ptr()).strong };
        if strong.get() != 1 {
            return Err(Self { ptr, _owns });
        }
        strong.set(0);
        // SAFETY: strong count transitioned 1 -> 0; value is uniquely ours.
        let value = unsafe { ptr::read(&(*ptr.as_ptr()).value) };
        // SAFETY: `ptr` was allocated in `alloc` with `Layout::new::<RcInner<T>>()`.
        unsafe { alloc.deallocate(ptr.cast(), Layout::new::<RcInner<T>>()) };
        Ok(value)
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `alloc` and `self` owns one strong count.
        unsafe { release_rc(ptr, Some(&alloc)) };
    }

    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; bump arena reclaims the block in O(1).
        unsafe { release_rc(ptr, None) };
    }
}

#[inline]
unsafe fn release_rc<T>(ptr: NonNull<RcInner<T>>, alloc: Option<&Alloc<'_>>) {
    // SAFETY: `ptr` is live while our strong count is held.
    let strong = unsafe { &(*ptr.as_ptr()).strong };
    let prev = strong.get();
    strong.set(prev - 1);
    if prev != 1 {
        return;
    }
    let _dealloc = DropGuard::new(alloc, |alloc| {
        if let Some(a) = alloc {
            // SAFETY: last handle; `ptr` was allocated in `a` with `Layout::new::<RcInner<T>>()`.
            unsafe { a.deallocate(ptr.cast(), Layout::new::<RcInner<T>>()) };
        }
    });
    if mem::needs_drop::<T>() {
        // SAFETY: strong count reached 0; `value` is dropped once.
        unsafe { ptr::drop_in_place(&raw mut (*ptr.as_ptr()).value) };
    }
}

impl<'a, T> DropWith<Alloc<'a>> for Rc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `cx` and `self` owns one strong count.
        unsafe { release_rc(ptr, Some(&cx)) };
    }
}

impl<'a, T> DropWith<Bump<'a>> for Rc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; bump arena reclaims the block in O(1).
        unsafe { release_rc(ptr, None) };
    }
}

impl<'a, T> DropWith<Arena<'a>> for Rc<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; arena reclaims the block in O(1).
        unsafe { release_rc(ptr, None) };
    }
}

impl<T> Deref for Rc<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.inner().value
    }
}

impl<T> AsRef<T> for Rc<T> {
    #[inline]
    fn as_ref(&self) -> &T {
        &self.inner().value
    }
}

impl<T> Borrow<T> for Rc<T> {
    #[inline]
    fn borrow(&self) -> &T {
        &self.inner().value
    }
}

impl<T: PartialEq> PartialEq for Rc<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for Rc<T> {}

impl<T: PartialOrd> PartialOrd for Rc<T> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }
}

impl<T: Ord> Ord for Rc<T> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        (**self).cmp(&**other)
    }
}

impl<T: Hash> Hash for Rc<T> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

// =================================================================================================
// ThinArc<H, T>, ThinArcSlice<T>, ThinStr — zero-stored-allocator 1-word header + inline slice
// =================================================================================================

const THIN_IMMORTAL_MARK: u32 = 0xC000_0000;
const THIN_IMMORTAL_COUNT: usize = u32::MAX as usize;
const THIN_MAX_REFCOUNT: u32 = 0x3FFF_FFFF;

#[inline(always)]
const fn is_thin_immortal(count: u32) -> bool {
    (count as i32) < 0
}

#[repr(C)]
struct CapThinPrefix {
    strong: AtomicU32,
    len: u32,
}

#[repr(C)]
struct CapThinHeader<H> {
    prefix: CapThinPrefix,
    header: H,
}

static CAP_EMPTY_THIN_STR: CapThinPrefix = CapThinPrefix {
    strong: AtomicU32::new(u32::MAX),
    len: 0,
};

#[inline(always)]
const fn thin_data_offset<H, T>() -> usize {
    size_of::<CapThinHeader<H>>().next_multiple_of(align_of::<T>())
}

#[inline]
fn thin_block_layout<H, T>(len: usize) -> Option<(Layout, usize)> {
    if len > u32::MAX as usize {
        return None;
    }
    let header_layout = Layout::new::<CapThinHeader<H>>();
    let slice_layout = Layout::array::<T>(len).ok()?;
    let (combined, offset) = header_layout.extend(slice_layout).ok()?;
    debug_assert_eq!(offset, thin_data_offset::<H, T>());
    Some((combined.pad_to_align(), offset))
}

/// Zero-stored-allocator single-word atomically reference-counted header `H` + inline `[T]` slice
/// (**8 B** on 64-bit, `Option<Self>` = **8 B**; stores **zero allocator bytes** in either the
/// handle or the heap header). Replaces `ThinArc<H, T, A>` and `AThinArc<H, T>`.
#[blaze::linear]
pub struct ThinArc<H, T> {
    ptr: NonNull<u8>,
    _owns: PhantomData<(H, T)>,
}

/// Zero-stored-allocator single-word atomically reference-counted `[T]` slice.
/// Replaces `ThinArcSlice<T, A>` and `AThinArcSlice<T>`.
pub type ThinArcSlice<T> = ThinArc<(), T>;

/// Zero-stored-allocator single-word atomically reference-counted UTF-8 string (**8 B** on 64-bit,
/// `Option<ThinStr>` = **8 B**; empty strings point to a static immortal sentinel with zero
/// allocations). Replaces `ThinStr<A>` and `AThinStr`.
#[blaze::linear]
pub struct ThinStr {
    inner: ThinArc<(), u8>,
}

const _: () = assert!(size_of::<ThinArc<u64, u8>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<ThinArc<u64, u8>>>() == size_of::<usize>());
const _: () = assert!(size_of::<ThinArcSlice<u32>>() == size_of::<usize>());
const _: () = assert!(size_of::<ThinStr>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<ThinStr>>() == size_of::<usize>());

// SAFETY: `ThinArc` shares `&H` and `&[T]` across threads (`Sync`) and last handle drops both (`Send`).
unsafe impl<H: Send + Sync, T: Send + Sync> Send for ThinArc<H, T> {}
// SAFETY: `&ThinArc` can create a new handle via `share()` on another thread.
unsafe impl<H: Send + Sync, T: Send + Sync> Sync for ThinArc<H, T> {}

impl<H, T> ThinArc<H, T> {
    /// Allocates a `ThinArc` holding `header` and the elements yielded by `items`.
    pub fn try_new<I>(header: H, items: I) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        I: IntoIterator<Item = T>,
        I::IntoIter: ExactSizeIterator,
    {
        let mut iter = items.into_iter();
        let len = iter.len();
        let Some((layout, offset)) = thin_block_layout::<H, T>(len) else {
            return Err(AllocFailure::CapacityOverflow {
                what: type_name::<T>(),
                len: 0,
                additional: len,
            });
        };
        let block = alloc
            .allocate(layout)
            .map_err(|_| AllocFailure::Refused { what: type_name::<Self>(), layout })?
            .cast::<u8>();
        // SAFETY: `offset` lies within `layout` and is aligned to `T`.
        let data_ptr = unsafe { block.as_ptr().add(offset).cast::<T>() };
        let mut written = DropGuard::new(0usize, |n| {
            // SAFETY: `data_ptr[..n]` are initialized; `block` was allocated in `alloc` with `layout`.
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(data_ptr, n));
                alloc.deallocate(block, layout);
            }
        });
        for i in 0..len {
            let Some(item) = iter.next() else {
                panic!("blaze_own::cap::ThinArc: ExactSizeIterator yielded fewer items than len()");
            };
            // SAFETY: `i < len` is within the allocated `[T; len]` tail.
            unsafe { data_ptr.add(i).write(item) };
            *written = i + 1;
        }
        DropGuard::dismiss(written);
        // SAFETY: `block` is aligned to `CapThinHeader<H>` and uninitialized in its header prefix.
        unsafe {
            block.as_ptr().cast::<CapThinHeader<H>>().write(CapThinHeader {
                prefix: CapThinPrefix { strong: AtomicU32::new(1), len: len as u32 },
                header,
            });
        }
        Ok(Self { ptr: block, _owns: PhantomData })
    }

    /// [`Self::try_new`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn new<I>(header: H, items: I) -> Self
    using alloc: Alloc<'_>
    where
        I: IntoIterator<Item = T>,
        I::IntoIter: ExactSizeIterator,
    {
        match Self::try_new(header, items) {
            Ok(arc) => arc,
            Err(err) => fail_in(err, &alloc),
        }
    }

    /// Allocates a `ThinArc` holding `header` and clones of `slice`.
    pub fn try_from_header_and_slice(header: H, slice: &[T]) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        Self::try_new(header, slice.iter().cloned())
    }

    /// [`Self::try_from_header_and_slice`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn from_header_and_slice(header: H, slice: &[T]) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        match Self::try_from_header_and_slice(header, slice) {
            Ok(arc) => arc,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline(always)]
    fn prefix(&self) -> &CapThinPrefix {
        // SAFETY: offset 0 of every `ThinArc` (and `CAP_EMPTY_THIN_STR`) is `CapThinPrefix`.
        unsafe { &*self.ptr.as_ptr().cast::<CapThinPrefix>() }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.prefix().len as usize
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.prefix().len == 0
    }

    #[inline(always)]
    pub fn header(&self) -> &H {
        // SAFETY: every non-sentinel `ThinArc` initializes `CapThinHeader<H>` at offset 0.
        unsafe { &(*self.ptr.as_ptr().cast::<CapThinHeader<H>>()).header }
    }

    #[inline(always)]
    pub fn slice(&self) -> &[T] {
        let len = self.len();
        if len == 0 {
            return &[];
        }
        // SAFETY: `len` initialized `T`s live at `thin_data_offset::<H, T>()` inside the block.
        unsafe {
            let data = self.ptr.as_ptr().add(thin_data_offset::<H, T>()).cast::<T>();
            slice::from_raw_parts(data, len)
        }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        let raw = self.prefix().strong.load(Acquire);
        if is_thin_immortal(raw) { THIN_IMMORTAL_COUNT } else { raw as usize }
    }

    #[inline]
    pub fn is_immortal(&self) -> bool {
        is_thin_immortal(self.prefix().strong.load(Relaxed))
    }

    /// Marks this allocation immortal so future `share`/`free` calls skip atomic RMWs.
    #[inline]
    pub fn make_immortal(&self) {
        if !self.is_immortal() {
            self.prefix().strong.store(THIN_IMMORTAL_MARK, Release);
        }
    }

    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    /// Creates another owned handle to the same allocation (needs no allocator).
    #[inline]
    pub fn share(&self) -> Self {
        let strong = &self.prefix().strong;
        if !is_thin_immortal(strong.load(Relaxed)) {
            let prev = strong.fetch_add(1, Relaxed);
            if !is_thin_immortal(prev) && prev > THIN_MAX_REFCOUNT {
                abort_count_overflow("cap::ThinArc");
            }
        }
        Self { ptr: self.ptr, _owns: PhantomData }
    }

    /// Releases this handle, dropping `H` and `[T]` and freeing the block via `using alloc` if last.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `alloc` (or is immortal) and `self` owns one strong count.
        unsafe { release_thin_arc::<H, T>(ptr, Some(&alloc)) };
    }

    /// Releases this handle in a bump arena (drops `H` and `[T]` if last and needed, never frees).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; bump arena reclaims the block in O(1).
        unsafe { release_thin_arc::<H, T>(ptr, None) };
    }
}

#[inline]
unsafe fn release_thin_arc<H, T>(ptr: NonNull<u8>, alloc: Option<&Alloc<'_>>) {
    // SAFETY: offset 0 is always a live `CapThinPrefix`.
    let prefix = unsafe { &*ptr.as_ptr().cast::<CapThinPrefix>() };
    if is_thin_immortal(prefix.strong.load(Relaxed)) {
        return;
    }
    let prev = prefix.strong.fetch_sub(1, Release);
    if prev != 1 {
        return;
    }
    atomic::fence(Acquire);
    let len = prefix.len as usize;
    let layout = alloc.and_then(|_| thin_block_layout::<H, T>(len).map(|(l, _)| l));
    let _dealloc = DropGuard::new((alloc, layout), |(alloc, layout)| {
        if let (Some(a), Some(layout)) = (alloc, layout) {
            // SAFETY: `ptr` was allocated in `a` with `layout`, freed once.
            unsafe { a.deallocate(ptr, layout) };
        }
    });
    if mem::needs_drop::<T>() && len > 0 {
        // SAFETY: `len` trailing `T` elements are initialized at `thin_data_offset::<H, T>()`.
        unsafe {
            let data = ptr.as_ptr().add(thin_data_offset::<H, T>()).cast::<T>();
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(data, len));
        }
    }
    if mem::needs_drop::<H>() {
        // SAFETY: `header` is initialized in `CapThinHeader<H>`.
        unsafe { ptr::drop_in_place(&raw mut (*ptr.as_ptr().cast::<CapThinHeader<H>>()).header) };
    }
}

impl<'a, H, T> DropWith<Alloc<'a>> for ThinArc<H, T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `ptr` was allocated in `cx` (or is immortal) and `self` owns one strong count.
        unsafe { release_thin_arc::<H, T>(ptr, Some(&cx)) };
    }
}

impl<'a, H, T> DropWith<Bump<'a>> for ThinArc<H, T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; bump arena reclaims the block in O(1).
        unsafe { release_thin_arc::<H, T>(ptr, None) };
    }
}

impl<'a, H, T> DropWith<Arena<'a>> for ThinArc<H, T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ptr, _owns } = self;
        // SAFETY: `self` owns one strong count; arena reclaims the block in O(1).
        unsafe { release_thin_arc::<H, T>(ptr, None) };
    }
}

impl<H, T> Deref for ThinArc<H, T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.slice()
    }
}

impl<H: PartialEq, T: PartialEq> PartialEq for ThinArc<H, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.header() == other.header() && self.slice() == other.slice()
    }
}

impl<H: Eq, T: Eq> Eq for ThinArc<H, T> {}

impl ThinStr {
    /// Returns an empty `ThinStr` pointing at the static immortal sentinel (zero allocations).
    #[inline]
    pub const fn empty() -> Self {
        let ptr = (&raw const CAP_EMPTY_THIN_STR).cast::<u8>().cast_mut();
        // SAFETY: `CAP_EMPTY_THIN_STR` is a static, non-null, immortal `CapThinPrefix` with `len == 0`.
        Self { inner: ThinArc { ptr: unsafe { NonNull::new_unchecked(ptr) }, _owns: PhantomData } }
    }

    /// Allocates a `ThinStr` holding a copy of `text` (returns [`Self::empty`] without allocating
    /// when `text.is_empty()`).
    #[inline]
    pub fn try_from_str(text: &str) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        if text.is_empty() {
            return Ok(Self::empty());
        }
        Ok(Self { inner: ThinArc::try_from_header_and_slice((), text.as_bytes())? })
    }

    /// [`Self::try_from_str`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn from_str(text: &str) -> Self using alloc: Alloc<'_> {
        match Self::try_from_str(text) {
            Ok(s) => s,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline(always)]
    pub fn as_bytes(&self) -> &[u8] {
        self.inner.slice()
    }

    #[inline(always)]
    pub fn as_str(&self) -> &str {
        // SAFETY: `ThinStr` is only ever constructed from valid `&str` bytes or empty sentinel.
        unsafe { str::from_utf8_unchecked(self.inner.slice()) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        self.inner.strong_count()
    }

    #[inline]
    pub fn is_immortal(&self) -> bool {
        self.inner.is_immortal()
    }

    #[inline]
    pub fn make_immortal(&self) {
        self.inner.make_immortal();
    }

    #[inline]
    pub fn share(&self) -> Self {
        Self { inner: self.inner.share() }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { inner } = self;
        inner.free();
    }

    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { inner } = self;
        inner.drop_in_bump();
    }
}

impl<'a> DropWith<Alloc<'a>> for ThinStr {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { inner } = self;
        inner.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for ThinStr {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { inner } = self;
        inner.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for ThinStr {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { inner } = self;
        inner.drop_with(cx);
    }
}

impl Deref for ThinStr {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for ThinStr {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl Borrow<str> for ThinStr {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq for ThinStr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl PartialEq<str> for ThinStr {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for ThinStr {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl Eq for ThinStr {}

impl PartialOrd for ThinStr {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ThinStr {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl Hash for ThinStr {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

// =================================================================================================
// Heap4<T> — zero-stored-allocator 4-ary min-heap (24 B on 64-bit)
// =================================================================================================

const HEAP4_ARITY: usize = 4;

struct CapHeapHole<'a, T> {
    data: &'a mut [T],
    element: ManuallyDrop<T>,
    at: usize,
}

impl<'a, T> CapHeapHole<'a, T> {
    unsafe fn new(data: &'a mut [T], at: usize) -> Self {
        // SAFETY: `at < data.len()` guaranteed by caller; written back on drop.
        let element = unsafe { ptr::read(data.get_unchecked(at)) };
        Self { data, element: ManuallyDrop::new(element), at }
    }

    #[inline(always)]
    fn element(&self) -> &T {
        &self.element
    }

    #[inline(always)]
    unsafe fn get(&self, index: usize) -> &T {
        // SAFETY: `index < data.len() && index != at` guaranteed by caller.
        unsafe { self.data.get_unchecked(index) }
    }

    #[inline(always)]
    unsafe fn move_to(&mut self, index: usize) {
        // SAFETY: `index < data.len()` and `index != self.at`.
        unsafe {
            let base = self.data.as_mut_ptr();
            ptr::copy_nonoverlapping(base.add(index), base.add(self.at), 1);
        }
        self.at = index;
    }
}

impl<T> Drop for CapHeapHole<'_, T> {
    fn drop(&mut self) {
        // SAFETY: `self.at` is the live hole slot; write `element` back once.
        unsafe {
            let at = self.at;
            ptr::copy_nonoverlapping(&raw const *self.element, self.data.get_unchecked_mut(at), 1);
        }
    }
}

/// Zero-stored-allocator 4-ary min-heap over [`Vec<T>`] (**24 B** on 64-bit, `Option<Self>` =
/// **24 B**). Replaces [`crate::Heap4<T, A>`].
#[blaze::linear]
pub struct Heap4<T: Ord> {
    data: Vec<T>,
}

const _: () = assert!(size_of::<Heap4<u64>>() == 3 * size_of::<usize>());
const _: () = assert!(size_of::<Option<Heap4<u64>>>() == 3 * size_of::<usize>());

impl<T: Ord> Heap4<T> {
    /// Creates an empty min-heap with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { data: Vec::new() }
    }

    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { data: Vec::try_with_capacity(capacity)? })
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { data: Vec::with_capacity(capacity) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.data.capacity()
    }

    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.data.try_reserve(additional)
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.data.reserve(additional);
    }

    #[inline]
    pub fn peek(&self) -> Option<&T> {
        self.data.as_slice().first()
    }

    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        self.data.try_push(value)?;
        let last = self.data.len() - 1;
        // SAFETY: `last < self.data.len()`.
        unsafe { self.sift_up(last) };
        Ok(())
    }

    #[inline]
    #[track_caller]
    pub fn push(&mut self, value: T) using alloc: Alloc<'_> {
        if let Err(refused) = self.try_push(value) {
            fail_in(refused.why, &alloc);
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.pop_planted(NoPlant)
    }

    pub fn pop_planted(&mut self, plant: impl Planted<Heap4Plant>) -> Option<T> {
        let mut last = self.data.pop()?;
        if !self.data.is_empty() {
            mem::swap(&mut last, &mut self.data[0]);
            // SAFETY: heap is non-empty.
            unsafe { self.sift_down(0, plant) };
        }
        Some(last)
    }

    #[inline]
    pub fn push_pop(&mut self, value: T) -> T {
        self.push_pop_planted(value, NoPlant)
    }

    pub fn push_pop_planted(&mut self, mut value: T, plant: impl Planted<Heap4Plant>) -> T {
        match self.data.as_mut_slice().first_mut() {
            Some(top) if *top < value => {
                mem::swap(top, &mut value);
                // SAFETY: heap is non-empty.
                unsafe { self.sift_down(0, plant) };
                value
            }
            _ => value,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.data.clear();
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.data.as_slice()
    }

    #[inline]
    pub fn drain_unordered(&mut self) -> impl Iterator<Item = T> + '_ {
        core::iter::from_fn(move || self.data.pop())
    }

    unsafe fn sift_up(&mut self, at: usize) {
        // SAFETY: `at < self.data.len()`.
        let mut hole = unsafe { CapHeapHole::new(self.data.as_mut_slice(), at) };
        while hole.at > 0 {
            let parent = (hole.at - 1) / HEAP4_ARITY;
            // SAFETY: `parent < hole.at < len`.
            if hole.element() >= unsafe { hole.get(parent) } {
                break;
            }
            // SAFETY: as above.
            unsafe { hole.move_to(parent) };
        }
    }

    unsafe fn sift_down(&mut self, at: usize, plant: impl Planted<Heap4Plant>) {
        let len = self.data.len();
        let checked = if plant.has(Heap4Plant::SkipsFourthChild) { HEAP4_ARITY - 1 } else { HEAP4_ARITY };
        // SAFETY: `at < len`.
        let mut hole = unsafe { CapHeapHole::new(self.data.as_mut_slice(), at) };
        loop {
            let first = hole.at * HEAP4_ARITY + 1;
            if first >= len {
                break;
            }
            let end = (first + checked).min(len);
            let mut best = first;
            for child in (first + 1)..end {
                // SAFETY: `child` and `best` are in bounds and `> hole.at`.
                if unsafe { hole.get(child) < hole.get(best) } {
                    best = child;
                }
            }
            // SAFETY: `best` is in bounds and `> hole.at`.
            if hole.element() <= unsafe { hole.get(best) } {
                break;
            }
            // SAFETY: as above.
            unsafe { hole.move_to(best) };
        }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { data: VecIdx { raw } } = self;
        // SAFETY: `raw` was allocated in `alloc`.
        unsafe { raw.free_in(&alloc) };
    }

    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { data: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<'a, T: Ord> DropWith<Alloc<'a>> for Heap4<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { data: VecIdx { raw } } = self;
        // SAFETY: `raw` was allocated in `cx`.
        unsafe { raw.free_in(&cx) };
    }
}

impl<'a, T: Ord> DropWith<Bump<'a>> for Heap4<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { data: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

impl<'a, T: Ord> DropWith<Arena<'a>> for Heap4<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { data: VecIdx { raw } } = self;
        raw.drop_elements_only();
    }
}

// =================================================================================================
// Buckets<T, K> — fixed partitions in one backing allocation
// =================================================================================================

/// Fixed-count buckets stored consecutively in one allocation.
#[blaze::linear]
#[blaze::holds]
pub struct Buckets<T, const K: usize> {
    items: CompactVec<T>,
    ends: [u32; K],
}

impl<T, const K: usize> Buckets<T, K> {
    pub const fn new() -> Self {
        Self { items: CompactVec::new(), ends: [0; K] }
    }

    /// Counts and scatters items in two passes, preserving order within each bucket.
    #[track_caller]
    pub fn try_from_tagged_slice(pairs: &[(usize, T)]) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        let mut counts = crate::buckets::BucketCounts::new();
        for &(bucket, _) in pairs {
            counts.try_inc(bucket)?;
        }
        let writer = BucketWriter::try_begin(counts)?;
        let mut guard = crate::LinearGuard::new(writer, |writer| writer.drop_with(alloc));
        for (bucket, item) in pairs {
            guard.push(*bucket, item.clone());
        }
        Ok(crate::LinearGuard::dismiss(guard).finish())
    }

    #[track_caller]
    pub fn from_tagged_slice(pairs: &[(usize, T)]) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        match Self::try_from_tagged_slice(pairs) {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    pub const fn num_buckets(&self) -> usize {
        K
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[track_caller]
    pub fn bucket(&self, k: usize) -> &[T] {
        &self.items[bucket_bounds(&self.ends, k)]
    }

    #[track_caller]
    pub fn bucket_mut(#[blaze::consumes] &mut self, k: usize) -> &mut [T] {
        let range = bucket_bounds(&self.ends, k);
        &mut self.items[range]
    }

    pub fn as_slice(&self) -> &[T] {
        self.items.as_slice()
    }

    pub fn as_mut_slice(#[blaze::consumes] &mut self) -> &mut [T] {
        self.items.as_mut_slice()
    }

    pub const fn ends(&self) -> &[u32; K] {
        &self.ends
    }

    pub fn iter(&self) -> crate::lists::Iter<'_, T> {
        crate::lists::Iter::over(self.as_slice(), &self.ends)
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    #[blaze::consumes]
    pub fn free_elements_with<'a>(self)
    using alloc: Alloc<'a>
    where
        T: DropWith<Alloc<'a>>,
    {
        let Self { items, .. } = self;
        items.drop_with_alloc_elems(alloc);
    }
}

#[track_caller]
fn bucket_bounds(ends: &[u32], k: usize) -> core::ops::Range<usize> {
    let end = ends[k] as usize;
    let start = if k == 0 { 0 } else { ends[k - 1] as usize };
    start..end
}

impl<T: core::fmt::Debug, const K: usize> core::fmt::Debug for Buckets<T, K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<'a, T, const K: usize> DropWith<Alloc<'a>> for Buckets<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { items, .. } = self;
        items.drop_with(cx);
    }
}

impl<'a, T, const K: usize> DropWith<Bump<'a>> for Buckets<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { items, .. } = self;
        items.drop_with(cx);
    }
}

impl<'a, T, const K: usize> DropWith<Arena<'a>> for Buckets<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { items, .. } = self;
        items.drop_with(cx);
    }
}

/// Scatters items directly into the final slots of a fixed set of buckets.
#[blaze::linear]
#[blaze::holds]
pub struct BucketWriter<T, const K: usize> {
    slots: CompactVec<MaybeUninit<T>>,
    write_at: [u32; K],
    ends: [u32; K],
}

impl<T, const K: usize> BucketWriter<T, K> {
    pub fn try_begin(counts: crate::buckets::BucketCounts<K>) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_> {
        let mut write_at = [0; K];
        let mut ends = [0; K];
        let mut total = 0u32;
        for (k, &count) in counts.counts().iter().enumerate() {
            write_at[k] = total;
            total = total.checked_add(count).ok_or(AllocFailure::CapacityOverflow {
                what: "Buckets items",
                len: total as usize,
                additional: count as usize,
            })?;
            ends[k] = total;
        }
        let slots = CompactVec::try_with_uninit_len(total as usize)?;
        Ok(Self { slots, write_at, ends })
    }

    #[track_caller]
    pub fn begin(counts: crate::buckets::BucketCounts<K>) -> Self using alloc: Alloc<'_> {
        match Self::try_begin(counts) {
            Ok(writer) => writer,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    #[track_caller]
    pub fn push(#[blaze::consumes] &mut self, bucket: usize, #[blaze::consumes] item: T) {
        let pos = self.write_at[bucket];
        assert!(pos < self.ends[bucket], "BucketWriter::push: bucket {bucket} is full");
        self.slots[pos as usize].write(item);
        self.write_at[bucket] = pos + 1;
    }

    pub fn is_complete(&self) -> bool {
        self.write_at == self.ends
    }

    /// Returns the writer unchanged if any bucket is still underfilled.
    #[blaze::consumes]
    pub fn try_finish(self) -> Result<Buckets<T, K>, Self> {
        if !self.is_complete() {
            return Err(self);
        }
        let Self { slots, ends, .. } = self;
        // SAFETY: Every bucket reached its promised end, initializing every slot.
        let items = unsafe { slots.assume_init() };
        Ok(Buckets { items, ends })
    }

    #[track_caller]
    #[blaze::consumes]
    pub fn finish(self) -> Buckets<T, K> using alloc: Alloc<'_> {
        match self.try_finish() {
            Ok(buckets) => buckets,
            Err(writer) => {
                writer.abort();
                panic!("BucketWriter::finish: not all buckets reached their promised count");
            }
        }
    }

    #[blaze::consumes]
    pub fn abort(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    #[inline]
    fn drop_written(slots: &mut [MaybeUninit<T>], write_at: &[u32; K], ends: &[u32; K]) {
        if !mem::needs_drop::<T>() {
            return;
        }
        let ptr = slots.as_mut_ptr().cast::<T>();
        let drop_bucket = |k| {
            let start = bucket_bounds(ends, k).start;
            let len = write_at[k] as usize - start;
            // SAFETY: The writer initialized exactly this prefix of bucket k. Each bucket
            // is visited once, and the slice drop also tears down the tail on unwind.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr.add(start), len)) };
        };
        let mut remaining = DropGuard::new(0..K, |rest| rest.for_each(drop_bucket));
        for k in &mut *remaining {
            drop_bucket(k);
        }
    }
}

impl<'a, T, const K: usize> DropWith<Alloc<'a>> for BucketWriter<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { slots: VecIdx { mut raw }, write_at, ends } = self;
        let _dealloc = DeallocGuard {
            ptr: raw.ptr_non_null().cast(),
            layout: raw.current_layout(),
            alloc: cx,
        };
        Self::drop_written(raw.as_mut_slice(), &write_at, &ends);
    }
}

impl<'a, T, const K: usize> DropWith<Bump<'a>> for BucketWriter<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { slots: VecIdx { mut raw }, write_at, ends } = self;
        Self::drop_written(raw.as_mut_slice(), &write_at, &ends);
    }
}

impl<'a, T, const K: usize> DropWith<Arena<'a>> for BucketWriter<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { slots: VecIdx { mut raw }, write_at, ends } = self;
        Self::drop_written(raw.as_mut_slice(), &write_at, &ends);
    }
}

// =================================================================================================
// FlatMap and FlatSet — ordered collections backed by one compact vector
// =================================================================================================

/// A map with strictly increasing keys. Lookup takes logarithmic time, and insertion and
/// removal may shift the entries after the affected key.
#[blaze::linear]
#[must_use]
pub struct FlatMap<K, V> {
    entries: CompactVec<(K, V)>,
}

impl<K, V> FlatMap<K, V> {
    pub const fn new() -> Self {
        Self { entries: CompactVec::new() }
    }

    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { entries: CompactVec::try_with_capacity(capacity)? })
    }

    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { entries: CompactVec::with_capacity(capacity) }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> sorted::Iter<'_, K, V> {
        sorted::Iter::over(self.as_slice())
    }

    pub fn iter_mut(&mut self) -> sorted::IterMut<'_, K, V> {
        sorted::IterMut::over(self.entries.as_mut_slice())
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + '_ {
        self.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + ExactSizeIterator + '_ {
        self.iter().map(|(_, value)| value)
    }

    pub fn as_slice(&self) -> &[(K, V)] {
        self.entries.as_slice()
    }

    #[blaze::consumes]
    pub fn into_vec(self) -> CompactVec<(K, V)> {
        let Self { entries } = self;
        entries
    }

    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        self.iter().next()
    }

    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        self.iter().next_back()
    }

    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if self.is_empty() { None } else { Some(self.entries.remove_shift(0)) }
    }

    pub fn pop_last(&mut self) -> Option<(K, V)> {
        self.entries.pop()
    }

    pub fn clear(&mut self) {
        self.entries.clear();
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(key, value)| keep(key, value));
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { entries } = self;
        entries.free();
    }
}

impl<K: Ord, V> FlatMap<K, V> {
    /// Takes over a strictly increasing vector. On an ordering error, frees the vector using
    /// the capability that allocated it.
    pub fn from_sorted(#[blaze::consumes] entries: CompactVec<(K, V)>) -> Result<Self, NotSorted>
    using alloc: Alloc<'_> {
        if let Some(error) = sorted::first_unsorted(entries.as_slice()) {
            entries.free();
            return Err(error);
        }
        Ok(Self { entries })
    }

    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.get_key_value(key).map(|(_, value)| value)
    }

    pub fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        let at = sorted::search(self.as_slice(), key).ok()?;
        Some(&mut self.entries[at].1)
    }

    pub fn get_key_value<Q: Ord + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
    {
        let at = sorted::search(self.as_slice(), key).ok()?;
        let (key, value) = &self.entries[at];
        Some((key, value))
    }

    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        sorted::search(self.as_slice(), key).is_ok()
    }

    /// On allocation failure, returns the key and value and leaves the map unchanged.
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
    using alloc: Alloc<'_> {
        match sorted::search(self.as_slice(), &key) {
            Ok(at) => Ok(Some(mem::replace(&mut self.entries[at].1, value))),
            Err(at) => self.entries.try_insert_shift(at, (key, value)).map(|()| None),
        }
    }

    #[track_caller]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> using alloc: Alloc<'_> {
        match self.try_insert(key, value) {
            Ok(old) => old,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    pub fn remove<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    pub fn remove_entry<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q>,
    {
        let at = sorted::search(self.as_slice(), key).ok()?;
        Some(self.entries.remove_shift(at))
    }

    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> sorted::Iter<'_, K, V>
    where
        K: Borrow<Q>,
    {
        let entries = self.as_slice();
        sorted::Iter::over(&entries[sorted::range_of(entries, range)])
    }
}

impl<'a, K, V> DropWith<Alloc<'a>> for FlatMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { entries } = self;
        entries.drop_with(cx);
    }
}

impl<'a, K, V> DropWith<Bump<'a>> for FlatMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { entries } = self;
        entries.drop_with(cx);
    }
}

impl<'a, K, V> DropWith<Arena<'a>> for FlatMap<K, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { entries } = self;
        entries.drop_with(cx);
    }
}

impl<K: core::fmt::Debug, V: core::fmt::Debug> core::fmt::Debug for FlatMap<K, V> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// A set with strictly increasing values. It has the same lookup and movement costs as
/// [`FlatMap`].
#[blaze::linear]
#[must_use]
pub struct FlatSet<K> {
    values: CompactVec<K>,
}

impl<K> FlatSet<K> {
    pub const fn new() -> Self {
        Self { values: CompactVec::new() }
    }

    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { values: CompactVec::try_with_capacity(capacity)? })
    }

    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { values: CompactVec::with_capacity(capacity) }
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn iter(&self) -> slice::Iter<'_, K> {
        self.as_slice().iter()
    }

    pub fn as_slice(&self) -> &[K] {
        self.values.as_slice()
    }

    #[blaze::consumes]
    pub fn into_vec(self) -> CompactVec<K> {
        let Self { values } = self;
        values
    }

    pub fn first(&self) -> Option<&K> {
        self.as_slice().first()
    }

    pub fn last(&self) -> Option<&K> {
        self.as_slice().last()
    }

    pub fn pop_first(&mut self) -> Option<K> {
        if self.is_empty() { None } else { Some(self.values.remove_shift(0)) }
    }

    pub fn pop_last(&mut self) -> Option<K> {
        self.values.pop()
    }

    pub fn clear(&mut self) {
        self.values.clear();
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&K) -> bool) {
        self.values.retain_mut(|value| keep(value));
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { values } = self;
        values.free();
    }
}

impl<K: Ord> FlatSet<K> {
    /// Takes over a strictly increasing vector. On an ordering error, frees the vector using
    /// the capability that allocated it.
    pub fn from_sorted(#[blaze::consumes] values: CompactVec<K>) -> Result<Self, NotSorted>
    using alloc: Alloc<'_> {
        if let Some(at) = values.as_slice().windows(2).position(|pair| pair[0] >= pair[1]) {
            values.free();
            return Err(NotSorted { at: at + 1 });
        }
        Ok(Self { values })
    }

    fn find<Q: Ord + ?Sized>(&self, value: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q>,
    {
        self.as_slice().binary_search_by(|held| held.borrow().cmp(value))
    }

    pub fn get<Q: Ord + ?Sized>(&self, value: &Q) -> Option<&K>
    where
        K: Borrow<Q>,
    {
        let at = self.find(value).ok()?;
        Some(&self.values[at])
    }

    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.find(value).is_ok()
    }

    /// On allocation failure, returns the value and leaves the set unchanged.
    pub fn try_insert(&mut self, value: K) -> Result<bool, Refused<K>> using alloc: Alloc<'_> {
        match self.find(&value) {
            Ok(_) => Ok(false),
            Err(at) => self.values.try_insert_shift(at, value).map(|()| true),
        }
    }

    #[track_caller]
    pub fn insert(&mut self, value: K) -> bool using alloc: Alloc<'_> {
        match self.try_insert(value) {
            Ok(inserted) => inserted,
            Err(refused) => fail_in(refused.why, &alloc),
        }
    }

    pub fn remove<Q: Ord + ?Sized>(&mut self, value: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.take(value).is_some()
    }

    pub fn take<Q: Ord + ?Sized>(&mut self, value: &Q) -> Option<K>
    where
        K: Borrow<Q>,
    {
        let at = self.find(value).ok()?;
        Some(self.values.remove_shift(at))
    }

    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> slice::Iter<'_, K>
    where
        K: Borrow<Q>,
    {
        let values = self.as_slice();
        let start = match range.start_bound() {
            Bound::Included(value) => values.partition_point(|held| held.borrow() < value),
            Bound::Excluded(value) => values.partition_point(|held| held.borrow() <= value),
            Bound::Unbounded => 0,
        };
        let end = match range.end_bound() {
            Bound::Included(value) => values.partition_point(|held| held.borrow() <= value),
            Bound::Excluded(value) => values.partition_point(|held| held.borrow() < value),
            Bound::Unbounded => values.len(),
        };
        values[start..end.max(start)].iter()
    }
}

impl<'a, K> DropWith<Alloc<'a>> for FlatSet<K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { values } = self;
        values.drop_with(cx);
    }
}

impl<'a, K> DropWith<Bump<'a>> for FlatSet<K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { values } = self;
        values.drop_with(cx);
    }
}

impl<'a, K> DropWith<Arena<'a>> for FlatSet<K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { values } = self;
        values.drop_with(cx);
    }
}

impl<K: core::fmt::Debug> core::fmt::Debug for FlatSet<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

// =================================================================================================
// Packed<T, K> — zero-stored-allocator variable-width packed byte sequence
// =================================================================================================

/// Zero-stored-allocator variable-width packed sequence of `T: Pack` with optional seek
/// checkpoints every `K` values (`K = 0` disables the checkpoint index). Replaces `Packed<T, A, K>`.
#[blaze::linear]
pub struct Packed<T: Pack, const K: usize = 0> {
    bytes: RawParts<u8, usize>,
    index: RawParts<usize, usize>,
    len: usize,
    _values: PhantomData<fn() -> T>,
}

impl<T: Pack, const K: usize> Packed<T, K> {
    /// Creates an empty `Packed` sequence with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: RawParts::new(), index: RawParts::new(), len: 0, _values: PhantomData }
    }

    /// Creates an empty `Packed` with room for `bytes` payload bytes and `values` checkpoints.
    pub fn try_with_capacity(bytes: usize, values: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        let mut out = Self::new();
        if out.bytes.needs_to_grow(bytes) {
            // SAFETY: `out.bytes` is empty (no prior block).
            if let Err(err) = unsafe { out.bytes.try_grow_in(&alloc, bytes, true) } {
                out.free();
                return Err(err);
            }
        }
        if K > 0 {
            let checkpoints = values.div_ceil(K);
            if out.index.needs_to_grow(checkpoints) {
                // SAFETY: `out.index` is empty (no prior block).
                if let Err(err) = unsafe { out.index.try_grow_in(&alloc, checkpoints, true) } {
                    out.free();
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity(bytes: usize, values: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(bytes, values) {
            Ok(out) => out,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    #[inline(always)]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Appends `value` packed end-to-end; on allocation refusal nothing changes.
    pub fn try_push(&mut self, value: &T) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let size = value.packed_len();
        let checkpoint = K > 0 && self.len.is_multiple_of(K);
        if self.bytes.needs_to_grow(size) {
            // SAFETY: `using alloc` matches `self`'s owning allocator.
            unsafe { self.bytes.try_grow_in(&alloc, size, false)? };
        }
        if checkpoint && self.index.needs_to_grow(1) {
            // SAFETY: `using alloc` matches `self`'s owning allocator.
            unsafe { self.index.try_grow_in(&alloc, 1, false)? };
        }
        let start = self.bytes.len();
        if checkpoint {
            // SAFETY: `self.index` has room for 1 more element.
            unsafe { self.index.push_unchecked(start) };
        }
        // SAFETY: `self.bytes` has room for `size` more bytes.
        unsafe { self.bytes.extend_elem_unchecked(0u8, size) };
        value.pack(&mut self.bytes.as_mut_slice()[start..]);
        self.len += 1;
        Ok(())
    }

    #[inline]
    #[track_caller]
    pub fn push(&mut self, value: &T) using alloc: Alloc<'_> {
        if let Err(err) = self.try_push(value) {
            fail_in(err, &alloc);
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.bytes.truncate(0);
        self.index.truncate(0);
        self.len = 0;
    }

    #[inline]
    pub fn iter(&self) -> packed::Iter<'_, T> {
        packed::Iter::new(self.bytes.as_slice(), self.len)
    }

    pub fn seek(&self, at: usize) -> Option<packed::Iter<'_, T>> {
        if at > self.len {
            return None;
        }
        let (start, skip) = match K {
            0 => (0, at),
            _ => match self.index.as_slice().get(at / K) {
                Some(&start) => (start, at % K),
                None => (self.bytes.len(), 0),
            },
        };
        let first = at - skip;
        let mut iter = packed::Iter::new(&self.bytes.as_slice()[start..], self.len - first);
        for _ in 0..skip {
            let _ = iter.next();
        }
        Some(iter)
    }

    pub fn try_clone_in(&self) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut bytes = RawParts::<u8, usize>::new();
        if bytes.needs_to_grow(self.bytes.len()) {
            // SAFETY: `bytes` is empty.
            unsafe { bytes.try_grow_in(&alloc, self.bytes.len(), true)? };
        }
        // SAFETY: `bytes` has room for `self.bytes.len()` bytes.
        unsafe { bytes.extend_from_slice_unchecked(self.bytes.as_slice()) };

        let mut index = RawParts::<usize, usize>::new();
        if index.needs_to_grow(self.index.len()) {
            // SAFETY: `index` is empty.
            if let Err(err) = unsafe { index.try_grow_in(&alloc, self.index.len(), true) } {
                // SAFETY: `bytes` was allocated in `alloc` above.
                unsafe { bytes.free_in(&alloc) };
                return Err(err);
            }
        }
        // SAFETY: `index` has room for `self.index.len()` elements.
        unsafe { index.extend_from_slice_unchecked(self.index.as_slice()) };
        Ok(Self { bytes, index, len: self.len, _values: PhantomData })
    }

    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self.try_clone_in() {
            Ok(copy) => copy,
            Err(err) => fail_in(err, &alloc),
        }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { bytes: raw_b, index: raw_i, .. } = self;
        // SAFETY: both buffers were allocated in `alloc`.
        unsafe {
            raw_b.free_in(&alloc);
            raw_i.free_in(&alloc);
        }
    }

    /// Consumes the packed sequence without freeing (0 instructions — `u8` and `usize` need no drop).
    #[inline(always)]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { bytes: raw_b, index: raw_i, .. } = self;
        raw_b.drop_elements_only();
        raw_i.drop_elements_only();
    }
}

impl<'a, T: Pack, const K: usize> DropWith<Alloc<'a>> for Packed<T, K> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { bytes: raw_b, index: raw_i, .. } = self;
        // SAFETY: both buffers were allocated in `cx`.
        unsafe {
            raw_b.free_in(&cx);
            raw_i.free_in(&cx);
        }
    }
}

impl<'a, T: Pack, const K: usize> DropWith<Bump<'a>> for Packed<T, K> {
    #[inline(always)]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { bytes: raw_b, index: raw_i, .. } = self;
        raw_b.drop_elements_only();
        raw_i.drop_elements_only();
    }
}

impl<'a, T: Pack, const K: usize> DropWith<Arena<'a>> for Packed<T, K> {
    #[inline(always)]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { bytes: raw_b, index: raw_i, .. } = self;
        raw_b.drop_elements_only();
        raw_i.drop_elements_only();
    }
}

// =================================================================================================
// SharedSegs<T> & Appender<'a, T> — zero-stored-allocator lock-free doubling segmented vector
// =================================================================================================

/// Zero-stored-allocator append-only vector of doubling segments: one [`Appender`] pushes via
/// `using alloc: Alloc<'_>` while any thread reads below the published length lock-free.
/// Replaces [`crate::SharedSegs<T, A>`].
#[blaze::linear]
pub struct SharedSegs<T> {
    segs: [AtomicPtr<T>; segs::SEGMENTS],
    len: AtomicUsize,
    appending: AtomicBool,
    _owns: PhantomData<T>,
}

// SAFETY: values move in via `Appender` and are read as `&T` on any thread; dropped on consumption.
unsafe impl<T: Send> Send for SharedSegs<T> {}
// SAFETY: readers observe `&T` (`T: Sync`), appender inserts from its thread (`T: Send`), and
// every slot below `len` is written before the `Release` publish of `len`.
unsafe impl<T: Send + Sync> Sync for SharedSegs<T> {}

impl<T> SharedSegs<T> {
    /// Creates an empty `SharedSegs` with zero allocations.
    pub fn new() -> Self {
        Self {
            segs: core::array::from_fn(|_| AtomicPtr::new(ptr::null_mut())),
            len: AtomicUsize::new(0),
            appending: AtomicBool::new(false),
            _owns: PhantomData,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len.load(Acquire)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Acquires the unique [`Appender`] if none is currently live.
    pub fn appender(&self) -> Option<Appender<'_, T>> {
        match self.appending.compare_exchange(false, true, Acquire, Relaxed) {
            Ok(_) => Some(Appender { segs: self, len: self.len.load(Relaxed) }),
            Err(_) => None,
        }
    }

    /// Lock-free read of slot `i` if `i < self.len()`.
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len.load(Acquire) {
            return None;
        }
        let (s, at) = segs::locate(i);
        let seg = self.segs[s].load(Relaxed);
        assert!(!seg.is_null(), "cap::SharedSegs: published index has null segment");
        // SAFETY: `i < published len`, slot initialized before Release store and never mutated again.
        Some(unsafe { &*seg.add(at) })
    }

    /// Drops all published values and resets length to 0, freeing segments `1..` via `using alloc`
    /// while keeping segment `0` allocated for reuse.
    pub fn clear_keep_first(&mut self) using alloc: Alloc<'_> {
        let len = *self.len.get_mut();
        let mut left = len;
        for (s, slot) in self.segs.iter_mut().enumerate() {
            let seg = *slot.get_mut();
            if seg.is_null() {
                break;
            }
            let here = left.min(segs::segment_len(s));
            left -= here;
            if here > 0 {
                // SAFETY: `&mut self` guarantees exclusive access; `seg[..here]` are initialized.
                unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(seg, here)) };
            }
            if s > 0 {
                *slot.get_mut() = ptr::null_mut();
                if size_of::<T>() != 0
                    && let Ok(layout) = segs::segment_layout::<T>(s, 0)
                {
                    // SAFETY: segment `s` was allocated in `alloc` with `layout`.
                    unsafe { alloc.deallocate(NonNull::new_unchecked(seg.cast::<u8>()), layout) };
                }
            }
        }
        *self.len.get_mut() = 0;
    }

    /// Drops all published values and frees every allocated segment via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { segs: arr, len, .. } = self;
        let n = len.load(Relaxed);
        // SAFETY: `self` is consumed exclusively; first `n` slots hold initialized `T`s.
        unsafe { segs::drop_and_free(arr.iter().map(|p| p.load(Relaxed)), n, &alloc) };
    }

    /// Drops all published values without freeing segments (0 instructions when `!needs_drop::<T>()`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { segs: arr, len, .. } = self;
        let n = len.load(Relaxed);
        // SAFETY: `self` is consumed exclusively; first `n` slots hold initialized `T`s.
        unsafe { segs::drop_elements_only(arr.iter().map(|p| p.load(Relaxed)), n) };
    }
}

impl<'a, T> DropWith<Alloc<'a>> for SharedSegs<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { segs: arr, len, .. } = self;
        let n = len.load(Relaxed);
        // SAFETY: `self` is consumed exclusively; every segment was allocated in `cx`.
        unsafe { segs::drop_and_free(arr.iter().map(|p| p.load(Relaxed)), n, &cx) };
    }
}

impl<'a, T> DropWith<Bump<'a>> for SharedSegs<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { segs: arr, len, .. } = self;
        let n = len.load(Relaxed);
        // SAFETY: `self` is consumed exclusively; bump arena reclaims segments in O(1).
        unsafe { segs::drop_elements_only(arr.iter().map(|p| p.load(Relaxed)), n) };
    }
}

impl<'a, T> DropWith<Arena<'a>> for SharedSegs<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { segs: arr, len, .. } = self;
        let n = len.load(Relaxed);
        // SAFETY: `self` is consumed exclusively; arena reclaims segments in O(1).
        unsafe { segs::drop_elements_only(arr.iter().map(|p| p.load(Relaxed)), n) };
    }
}

/// Unique appender handle for [`SharedSegs<T>`]; releases exclusivity on drop.
pub struct Appender<'a, T> {
    segs: &'a SharedSegs<T>,
    len: usize,
}

impl<T> Appender<'_, T> {
    /// Appends and publishes `value`, allocating a new doubling segment from `using alloc` as needed.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<usize, Refused<T>> using alloc: Alloc<'_> {
        let i = self.len;
        let (s, at) = segs::locate(i);
        let mut seg = self.segs.segs[s].load(Relaxed);
        if seg.is_null() {
            seg = match segs::allocate_segment::<T, _>(&alloc, s, i) {
                Ok(ptr) => ptr.as_ptr(),
                Err(why) => return Err(Refused { value, why }),
            };
            self.segs.segs[s].store(seg, Relaxed);
        }
        // SAFETY: slot `at` in segment `s` is past the published length and exclusively ours.
        unsafe { seg.add(at).write(value) };
        self.len = i + 1;
        self.segs.len.store(self.len, Release);
        Ok(i)
    }

    /// [`Self::try_push`], panicking with [`AllocFailure`] on OOM.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, value: T) -> usize using alloc: Alloc<'_> {
        match self.try_push(value) {
            Ok(i) => i,
            Err(refused) => fail(refused.why),
        }
    }
}

impl<T> Drop for Appender<'_, T> {
    fn drop(&mut self) {
        self.segs.appending.store(false, Release);
    }
}

// =================================================================================================
// Lists<T> — flat CSR ragged rows
// =================================================================================================

/// Ragged rows stored as concatenated items and exclusive `u32` row ends.
///
/// The ends are non-decreasing and never exceed the number of initialized items.
/// An open row may append items beyond the last committed end.
#[blaze::linear]
#[blaze::holds]
pub struct Lists<T> {
    items: CompactVec<T>,
    ends: CompactVec<u32>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Lists<u64>>() == 32);

impl<T> Lists<T> {
    /// Creates an empty list of rows without allocating.
    #[inline]
    pub const fn new() -> Self {
        Self { items: CompactVec::new(), ends: CompactVec::new() }
    }

    /// Creates an empty list with room for `rows` rows and `items` total elements.
    pub fn try_with_capacity(rows: usize, items: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        let items = CompactVec::try_with_capacity(items)?;
        let guard = crate::LinearGuard::new(items, |items| items.drop_with(alloc));
        let ends = CompactVec::try_with_capacity(rows)?;
        Ok(Self { items: crate::LinearGuard::dismiss(guard), ends })
    }

    /// Creates an empty list with the requested capacity, panicking on overflow or OOM.
    #[track_caller]
    pub fn with_capacity(rows: usize, items: usize) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity(rows, items) {
            Ok(lists) => lists,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    /// Number of committed rows.
    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Number of items across committed rows.
    #[inline]
    pub fn items_len(&self) -> usize {
        self.ends.last().map_or(0, |&end| end as usize)
    }

    #[inline]
    pub fn items(&self) -> &[T] {
        &self.items.as_slice()[..self.items_len()]
    }

    #[inline]
    pub fn items_mut(#[blaze::consumes] &mut self) -> &mut [T] {
        let len = self.items_len();
        &mut self.items.as_mut_slice()[..len]
    }

    #[inline]
    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    /// Returns the row at `row`, if present.
    #[inline]
    pub fn get(&self, row: usize) -> Option<&[T]> {
        let end = *self.ends.get(row)? as usize;
        let start = if row == 0 { 0 } else { self.ends[row - 1] as usize };
        Some(&self.items.as_slice()[start..end])
    }

    /// Returns the row at `row`, panicking if the index is out of bounds.
    #[inline]
    #[track_caller]
    pub fn row(&self, row: usize) -> &[T] {
        match self.get(row) {
            Some(items) => items,
            None => out_of_bounds("Lists::row", row, self.len()),
        }
    }

    #[inline]
    pub fn iter(&self) -> crate::lists::Iter<'_, T> {
        crate::lists::Iter::over(self.items(), self.ends())
    }

    /// Appends a row from an iterator. The row is committed after all items have been appended.
    pub fn try_push_row(
        &mut self,
        items: impl IntoIterator<Item = T>,
    ) -> Result<usize, AllocFailure> using alloc: Alloc<'_> {
        self.ends.try_reserve(1)?;
        let row = self.open_row();
        row.lists.items.try_extend_from_iter(items)?;
        row.try_finish()
    }

    #[track_caller]
    pub fn push_row(&mut self, items: impl IntoIterator<Item = T>) -> usize using alloc: Alloc<'_> {
        match self.try_push_row(items) {
            Ok(row) => row,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    /// Appends a row cloned from a slice.
    pub fn try_push_slice(&mut self, items: &[T]) -> Result<usize, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        self.ends.try_reserve(1)?;
        let mut row = self.open_row();
        row.try_extend_from_slice(items)?;
        row.try_finish()
    }

    #[track_caller]
    pub fn push_slice(&mut self, items: &[T]) -> usize
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        match self.try_push_slice(items) {
            Ok(row) => row,
            Err(failure) => fail_in(failure, &alloc),
        }
    }

    /// Starts appending a row without allocating. Finish the row to publish it, or drop it
    /// to roll back the appended items.
    #[inline]
    pub fn open_row(#[blaze::consumes] &mut self) -> OpenRow<'_, T> {
        self.discard_unfinished_row();
        OpenRow { lists: self }
    }

    #[inline]
    fn discard_unfinished_row(&mut self) {
        let committed_len = self.items_len();
        self.items.truncate(committed_len);
    }

    /// Drops all items and clears all rows, retaining both backing buffers.
    pub fn clear(&mut self) {
        self.ends.clear();
        self.items.clear();
    }

    /// Drops all items and releases both backing buffers.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Tears down nested elements with the active allocator and releases both backing buffers.
    #[inline]
    #[blaze::consumes]
    pub fn free_elements_with<'a>(self)
    using alloc: Alloc<'a>
    where
        T: DropWith<Alloc<'a>>,
    {
        let Self { items, ends } = self;
        let _guard = crate::LinearGuard::new(ends, |ends| ends.drop_with(alloc));
        items.drop_with_alloc_elems(alloc);
    }
}

impl<'a, T> DropWith<Alloc<'a>> for Lists<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { items, ends } = self;
        let _guard = crate::LinearGuard::new(ends, |ends| ends.drop_with(cx));
        items.drop_with(cx);
    }
}

impl<'a, T> DropWith<Bump<'a>> for Lists<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { items, ends } = self;
        ends.drop_with(cx);
        items.drop_with(cx);
    }
}

impl<'a, T> DropWith<Arena<'a>> for Lists<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { items, ends } = self;
        ends.drop_with(cx);
        items.drop_with(cx);
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for Lists<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// An unfinished row. Dropping it rolls back any uncommitted items.
#[must_use]
pub struct OpenRow<'a, T> {
    lists: &'a mut Lists<T>,
}

impl<T> OpenRow<'_, T> {
    #[inline]
    pub fn len(&self) -> usize {
        self.lists.items.len() - self.lists.items_len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn try_push(
        #[blaze::consumes] &mut self,
        #[blaze::consumes] item: T,
    ) -> Result<(), Refused<T>> using alloc: Alloc<'_> {
        self.lists.items.try_push(item)
    }

    #[inline]
    #[track_caller]
    pub fn push(#[blaze::consumes] &mut self, #[blaze::consumes] item: T)
    using alloc: Alloc<'_>
    {
        self.lists.items.push(item);
    }

    #[inline]
    pub fn try_extend_from_slice(&mut self, items: &[T]) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        self.lists.items.try_extend_from_slice(items)
    }

    #[inline]
    #[track_caller]
    pub fn extend_from_slice(&mut self, items: &[T])
    using alloc: Alloc<'_>
    where
        T: Clone,
    {
        self.lists.items.extend_from_slice(items);
    }

    /// Commits the row and returns its index. Rolls it back if publishing the row end fails.
    #[inline]
    #[blaze::consumes]
    pub fn try_finish(self) -> Result<usize, AllocFailure> using alloc: Alloc<'_> {
        let row = self.lists.len();
        let end = self.lists.items.len() as u32;
        self.lists.ends.try_push(end).map_err(|refused| refused.why)?;
        Ok(row)
    }

    #[inline]
    #[track_caller]
    #[blaze::consumes]
    pub fn finish(self) -> usize using alloc: Alloc<'_> {
        match self.try_finish() {
            Ok(row) => row,
            Err(failure) => fail_in(failure, &alloc),
        }
    }
}

impl<T> Drop for OpenRow<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.lists.discard_unfinished_row();
    }
}

// =================================================================================================
// ByteCursor<'a> — zero-stored-allocator byte append cursor over `&'a mut cap::Vec<u8>`
// =================================================================================================

/// Safe, zero-pre-zeroing append cursor over a zero-stored-allocator [`Vec<u8>`].
/// Replaces [`crate::ByteCursor<'a, A>`].
pub struct ByteCursor<'a> {
    vec: &'a mut Vec<u8>,
}

impl<'a> ByteCursor<'a> {
    /// Opens a [`ByteCursor`] appending at the current end of `vec`.
    #[inline]
    pub fn new(vec: &'a mut Vec<u8>) -> Self {
        Self { vec }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.vec.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.vec.is_empty()
    }

    #[inline(always)]
    pub fn cap(&self) -> usize {
        self.vec.capacity()
    }

    #[inline(always)]
    pub fn spare(&self) -> usize {
        self.vec.capacity() - self.vec.len()
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[u8] {
        self.vec.as_slice()
    }

    #[inline(always)]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.vec.try_reserve(additional)
    }

    #[inline(always)]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.vec.reserve(additional);
    }

    /// Appends a single byte if at least 1 spare byte is available without allocating.
    #[inline(always)]
    pub fn push_within_cap(&mut self, byte: u8) -> bool {
        if self.vec.len() >= self.vec.capacity() {
            return false;
        }
        // SAFETY: `len < capacity` checked above.
        unsafe { self.vec.raw.push_unchecked(byte) };
        true
    }

    /// Appends a single byte, reserving from `using alloc: Alloc<'_>` if needed.
    #[inline(always)]
    pub fn try_push(&mut self, byte: u8) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.vec.try_push(byte).map_err(|r| r.why)
    }

    #[inline(always)]
    #[track_caller]
    pub fn push(&mut self, byte: u8) using alloc: Alloc<'_> {
        self.vec.push(byte);
    }

    /// Appends `bytes` if enough spare capacity is already reserved without allocating.
    #[inline(always)]
    pub fn write_array_within_cap<const N: usize>(&mut self, bytes: [u8; N]) -> bool {
        if N > self.spare() {
            return false;
        }
        // SAFETY: `N <= spare()` guarantees room for all `N` bytes.
        unsafe { self.vec.raw.extend_from_slice_unchecked(&bytes) };
        true
    }

    /// Appends all bytes of `src`, reserving from `using alloc: Alloc<'_>` if needed.
    #[inline(always)]
    pub fn try_write_slice(&mut self, src: &[u8]) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.vec.try_extend_from_slice(src)
    }

    #[inline(always)]
    #[track_caller]
    pub fn write_slice(&mut self, src: &[u8]) using alloc: Alloc<'_> {
        self.vec.extend_from_slice(src);
    }

    /// Appends `count` copies of `byte`, reserving from `using alloc: Alloc<'_>` if needed.
    #[inline]
    pub fn try_fill_bytes(&mut self, byte: u8, count: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if count == 0 {
            return Ok(());
        }
        self.vec.try_reserve(count)?;
        let pat = [byte; 64];
        let mut rem = count;
        while rem > 0 {
            let chunk = rem.min(pat.len());
            // SAFETY: reserved `count` bytes above.
            unsafe { self.vec.raw.extend_from_slice_unchecked(&pat[..chunk]) };
            rem -= chunk;
        }
        Ok(())
    }

    /// Copies an LZ77 back-reference of `match_len` bytes from `self.len() - offset` into spare
    /// capacity without allocating.
    #[inline]
    pub fn copy_match_within_cap(&mut self, offset: usize, match_len: usize) -> bool {
        if offset == 0 || offset > self.vec.len() || match_len > self.spare() {
            return false;
        }
        let mut remaining = match_len;
        while remaining > 0 {
            let cur_len = self.vec.len();
            let src_start = cur_len - offset;
            let step = remaining.min(offset);
            let base = self.vec.as_mut_ptr();
            // SAFETY: `src_start + step <= cur_len` and `cur_len + step <= cap`, disjoint regions.
            unsafe {
                ptr::copy_nonoverlapping(base.add(src_start), base.add(cur_len), step);
                self.vec.raw.len = cur_len + step;
            }
            remaining -= step;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use crate::{
        Alloc, DropWith, Erased, FixedVec, Inline, Provide,
        cap::{Box, CompactString, CompactVec, SmallString, SmallVec, String, Vec, VecIdx},
        testing::{Counting, every_failure, heap},
    };

    #[test]
    fn cap_flat_map_and_set_roundtrip() {
        use crate::cap::{FlatMap, FlatSet};

        assert_eq!(size_of::<FlatMap<u32, u32>>(), size_of::<CompactVec<(u32, u32)>>());
        assert_eq!(size_of::<FlatSet<u32>>(), size_of::<CompactVec<u32>>());

        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let entries = CompactVec::from_slice(&[(1, 10), (3, 30)]);
            let mut map = match FlatMap::from_sorted(entries) {
                Ok(map) => map,
                Err(error) => panic!("{error}"),
            };
            assert_eq!(map.try_insert(2, 20).unwrap(), None);
            assert_eq!(map.insert(2, 21), Some(20));
            *map.get_mut(&1).unwrap() += 1;
            assert_eq!(map.range(1..3).last(), Some((&2, &21)));
            map.retain(|key, value| {
                *value += 1;
                *key != 2
            });
            assert_eq!(map.as_slice(), &[(1, 12), (3, 31)]);
            assert_eq!(map.pop_first(), Some((1, 12)));
            map.into_vec().free();

            let mut set = FlatSet::with_capacity(2);
            assert!(set.try_insert(3).unwrap());
            assert!(set.insert(1));
            assert!(set.insert(2));
            assert!(!set.insert(2));
            assert_eq!(set.range(2..=3).next(), Some(&2));
            assert!(set.remove(&1));
            assert_eq!(set.pop_last(), Some(3));
            assert_eq!(set.as_slice(), &[2]);
            set.drop_with(handle);

            let entries = CompactVec::from_slice(&[(2, 20), (1, 10)]);
            match FlatMap::from_sorted(entries) {
                Err(error) => assert_eq!(error.at, 1),
                Ok(map) => {
                    map.free();
                    panic!("out-of-order map entries were accepted");
                }
            }
            let values = CompactVec::from_slice(&[1, 1]);
            match FlatSet::from_sorted(values) {
                Err(error) => assert_eq!(error.at, 1),
                Ok(set) => {
                    set.free();
                    panic!("duplicate set values were accepted");
                }
            }
        };
        counting.assert_empty();
    }

    #[test]
    fn cap_flat_map_and_set_bump_drop_elision() {
        use crate::cap::{FlatMap, FlatSet};

        let mut inline = Inline::<1024>::new();
        {
            let erased = Erased::new(&inline);
            let bump = erased.bump();
            let map = with alloc = erased.handle() {
                let mut map = FlatMap::new();
                assert_eq!(map.insert(3, 5), None);
                map
            };
            let set = with alloc = erased.handle() {
                match FlatSet::from_sorted(CompactVec::from_slice(&[2, 4])) {
                    Ok(set) => set,
                    Err(error) => panic!("{error}"),
                }
            };
            map.drop_with(bump);
            set.drop_with(bump);
        }
        inline.reset();
    }

    #[test]
    fn cap_packed_columns_keep_tails_clear_and_free_storage() {
        use crate::cap::{BitCol, SmallTagCol};

        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let mut bits = BitCol::from_elem(true, 130);
            assert_eq!(bits.words(), &[u64::MAX, u64::MAX, 3]);
            bits.truncate(65);
            bits.set(63, false);
            bits.reserve(64);
            assert!(bits.capacity() >= 129);
            bits.push(false);
            bits.push(true);
            assert!(bits.ones().eq((0..63).chain([64, 66])));
            assert_eq!(bits.count_ones(), 65);
            assert_eq!(bits.pop(), Some(true));
            assert_eq!(bits.get(66), None);
            bits.drop_with(handle);

            let mut tags = SmallTagCol::<2>::with_capacity(33);
            for i in 0..33 {
                tags.push((i % 4) as u8);
            }
            tags.set(32, 3);
            assert_eq!(tags.words()[1], 3);
            tags.reserve(33);
            assert!(tags.capacity() >= 66);
            tags.truncate(31);
            tags.push(0);
            assert_eq!(tags.get(31), Some(0));
            assert_eq!(tags.pop(), Some(0));
            tags.clear();
            assert!(tags.words().is_empty());
            tags.free();
        };
        counting.assert_empty();
    }

    #[test]
    fn cap_packed_columns_drop_in_bump() {
        use crate::cap::{BitCol, SmallTagCol};

        let mut inline = Inline::<1024>::new();
        {
            let erased = Erased::new(&inline);
            let (bits, tags) = with alloc = erased.handle() {
                let bits = BitCol::from_elem(false, 65);
                let mut tags = SmallTagCol::<4>::new();
                tags.push(15);
                (bits, tags)
            };
            bits.drop_with(erased.bump());
            tags.drop_with(erased.bump());
        }
        inline.reset();
    }

    #[test]
    fn cap_buckets_scatter_finish_and_abort() {
        use super::{BucketWriter, Buckets};
        use crate::BucketCounts;

        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let drops = core::cell::Cell::new(0);
        with alloc = erased.handle() {
            let mut buckets = Buckets::<_, 3>::from_tagged_slice(&[(2, 4), (0, 1), (2, 5)]);
            assert_eq!(buckets.ends(), &[1, 1, 3]);
            assert_eq!(buckets.iter().next_back(), Some(&[4, 5][..]));
            buckets.bucket_mut(2)[0] = 3;
            assert_eq!(buckets.as_slice(), &[1, 3, 5]);
            buckets.free();

            let mut writer = BucketWriter::begin(BucketCounts::from_array([1, 0, 2]));
            writer.push(2, 5);
            let mut writer = match writer.try_finish() {
                Err(writer) => writer,
                Ok(buckets) => {
                    buckets.free();
                    panic!("incomplete writer was sealed");
                }
            };
            writer.push(0, 1);
            writer.push(2, 6);
            assert!(writer.is_complete());
            let buckets = writer.finish();
            assert_eq!(buckets.bucket(2), &[5, 6]);
            buckets.free();

            let mut writer = BucketWriter::begin(BucketCounts::from_array([2, 2]));
            writer.push(0, CountDrop(&drops));
            writer.push(1, CountDrop(&drops));
            writer.abort();

            match BucketWriter::<u8, 2>::try_begin(BucketCounts::from_array([u32::MAX, 1])) {
                Err(crate::AllocFailure::CapacityOverflow { .. }) => {}
                Err(failure) => panic!("unexpected failure: {failure:?}"),
                Ok(writer) => {
                    writer.abort();
                    panic!("overflowing bucket counts were accepted");
                }
            }
        };
        assert_eq!(drops.get(), 2);
        counting.assert_empty();
    }

    #[test]
    fn cap_buckets_bump_drop_elision() {
        use super::{BucketWriter, Buckets};
        use crate::BucketCounts;

        let mut inline = Inline::<1024>::new();
        let drops = core::cell::Cell::new(0);
        {
            let erased = Erased::new(&inline);
            let bump = erased.bump();
            let (buckets, writer) = with alloc = erased.handle() {
                let buckets = Buckets::<_, 2>::from_tagged_slice(&[(1, 42u64)]);
                let mut writer = BucketWriter::begin(BucketCounts::from_array([1, 2]));
                writer.push(1, CountDrop(&drops));
                (buckets, writer)
            };
            buckets.drop_with(bump);
            writer.drop_with(bump);
        }
        assert_eq!(drops.get(), 1);
        inline.reset();
    }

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

    #[blaze::linear]
    struct CustomLinearHandle {
        id: u32,
        _meta: [u64; 3],
    }

    impl CustomLinearHandle {
        const fn new(id: u32) -> Self {
            Self { id, _meta: [0; 3] }
        }
    }

    struct HandleRegistry {
        closed: FixedVec<u32, 16>,
    }

    impl HandleRegistry {
        const fn new() -> Self {
            Self { closed: FixedVec::new() }
        }
    }

    impl<'c> DropWith<&'c mut HandleRegistry> for CustomLinearHandle {
        #[blaze::consumes]
        fn drop_with(self, cx: &'c mut HandleRegistry) {
            let Self { id, .. } = self;
            let _ = cx.closed.push(id);
        }
    }

    #[blaze::linear]
    struct LinearZst;

    impl<'c> DropWith<&'c mut u32> for LinearZst {
        #[blaze::consumes]
        fn drop_with(self, cx: &'c mut u32) {
            let Self = self;
            *cx += 1;
        }
    }

    #[blaze::linear]
    struct SharedLinearHandle {
        id: u32,
        _meta: [u64; 3],
    }

    impl SharedLinearHandle {
        const fn new(id: u32) -> Self {
            Self { id, _meta: [0; 3] }
        }
    }

    struct SharedLog {
        count: core::cell::Cell<u32>,
        weighted_order: core::cell::Cell<u32>,
    }

    impl SharedLog {
        const fn new() -> Self {
            Self { count: core::cell::Cell::new(0), weighted_order: core::cell::Cell::new(0) }
        }
    }

    impl<'c> DropWith<&'c SharedLog> for SharedLinearHandle {
        #[blaze::consumes]
        fn drop_with(self, cx: &'c SharedLog) {
            let Self { id, .. } = self;
            cx.count.set(cx.count.get() + 1);
            cx.weighted_order.set(cx.weighted_order.get() * 10 + id);
        }
    }

    fn build_nested_vec_u32() -> VecIdx<VecIdx<u32, usize>, usize> using alloc: Alloc<'_> {
        let mut outer: Vec<Vec<u32>> = Vec::with_capacity(4);
        for row in 0..4u32 {
            let mut inner: Vec<u32> = Vec::with_capacity(8);
            for col in 0..=row {
                inner.push(row * 10 + col);
            }
            outer.push(inner);
        }
        outer
    }

    fn build_nested_strings() -> CompactVec<String> using alloc: Alloc<'_> {
        let mut names: CompactVec<String> = CompactVec::with_capacity(3);
        names.push(String::from_str("alpha"));
        names.push(String::from_str("beta"));
        names.push(String::from_str("gamma"));
        names
    }

    fn build_nested_boxes() -> Vec<Box<u64>> using alloc: Alloc<'_> {
        let mut items: Vec<Box<u64>> = Vec::new();
        for k in 1..=3u64 {
            items.push(Box::new(k * 10));
        }
        items
    }

    fn run_nested_boxes_drop_with_alloc() -> u64 using alloc: Alloc<'_> {
        let boxed = build_nested_boxes();
        let sum = *boxed[0] + *boxed[1] + *boxed[2];
        boxed.drop_with_alloc_elems(alloc);
        sum
    }

    fn run_box_of_vec_drop_with_alloc_inner() -> u32 using alloc: Alloc<'_> {
        let inner = Vec::from_slice(&[3u32, 6, 9]);
        let b = Box::new(inner);
        let sum: u32 = b.iter().copied().sum();
        b.drop_with_alloc_inner(alloc);
        sum
    }

    fn run_fallible_nested_vec() -> Result<usize, crate::AllocFailure> using alloc: Alloc<'_> {
        let mut outer: Vec<Vec<u32>> = Vec::new();
        for row in 0..3u32 {
            let mut inner: Vec<u32> = Vec::new();
            for col in 0..4u32 {
                if let Err(r) = inner.try_push(row * 10 + col) {
                    inner.free();
                    outer.drop_with_alloc_elems(alloc);
                    return Err(r.why);
                }
            }
            if let Err(r) = outer.try_push(inner) {
                r.value.free();
                outer.drop_with_alloc_elems(alloc);
                return Err(r.why);
            }
        }
        let total = outer.len();
        outer.drop_with_alloc_elems(alloc);
        Ok(total)
    }

    fn run_nested_vec_alloc_elems() -> (usize, u32) using alloc: Alloc<'_> {
        let outer = build_nested_vec_u32();
        let outer_len = outer.len();
        let row3_sum: u32 = outer[3].iter().copied().sum();
        outer.drop_with_alloc_elems(alloc);
        (outer_len, row3_sum)
    }

    fn run_nested_strings_alloc_elems() -> bool using alloc: Alloc<'_> {
        let names = build_nested_strings();
        let second_ok = names[1].as_str() == "beta" && names.len() == 3;
        names.drop_with_alloc_elems(alloc);
        second_ok
    }

    fn run_custom_handles_drop_with_each_mut(registry: &mut HandleRegistry) -> usize using alloc: Alloc<'_> {
        let mut handles: Vec<CustomLinearHandle> = Vec::with_capacity(4);
        handles.push(CustomLinearHandle::new(10));
        handles.push(CustomLinearHandle::new(20));
        handles.push(CustomLinearHandle::new(30));
        let n = handles.len();
        handles.drop_with_each_mut(alloc, registry);
        n
    }

    fn run_custom_handles_free_with_each_mut(registry: &mut HandleRegistry) using alloc: Alloc<'_> {
        let mut handles: Vec<CustomLinearHandle> = Vec::with_capacity(4);
        handles.push(CustomLinearHandle::new(10));
        handles.push(CustomLinearHandle::new(20));
        handles.push(CustomLinearHandle::new(30));
        handles.free_with_each_mut(registry);
    }

    fn run_shared_handles_drop_with_each(log: &SharedLog) using alloc: Alloc<'_> {
        let mut handles: SmallVec<SharedLinearHandle> = SmallVec::new();
        handles.push(SharedLinearHandle::new(1));
        handles.push(SharedLinearHandle::new(2));
        handles.push(SharedLinearHandle::new(3));
        handles.drop_with_each(alloc, log);
    }

    fn run_empty_and_zst_linear_handles(empty_reg: &mut HandleRegistry, zst_drops: &mut u32) using alloc: Alloc<'_> {
        let empty: Vec<CustomLinearHandle> = Vec::new();
        empty.drop_with_each_mut(alloc, empty_reg);

        let mut zsts: Vec<LinearZst> = Vec::new();
        for _ in 0..3 {
            if let Err(r) = zsts.try_push(LinearZst) {
                r.value.drop_with(zst_drops);
            }
        }
        zsts.drop_with_each_mut(alloc, zst_drops);
    }

    fn run_bump_custom_handles(registry: &mut HandleRegistry) using alloc: Alloc<'_> {
        let mut handles: Vec<CustomLinearHandle> = Vec::with_capacity(4);
        handles.push(CustomLinearHandle::new(10));
        handles.push(CustomLinearHandle::new(20));
        handles.push(CustomLinearHandle::new(30));
        handles.drop_in_bump_each_mut(registry);
    }

    #[test]
    fn cap_nested_vec_and_string_drop_with_alloc_elems_zero_leaks() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);

        let (outer_len, row3_sum) = with alloc = erased.provide() {
            run_nested_vec_alloc_elems()
        };
        assert_eq!(outer_len, 4);
        assert_eq!(row3_sum, 30 + 31 + 32 + 33);
        counting.assert_empty();

        let second = with alloc = erased.provide() {
            run_nested_strings_alloc_elems()
        };
        assert!(second);
        counting.assert_empty();

        let (box_u64_sum, box_vec_sum) = with alloc = erased.provide() {
            (run_nested_boxes_drop_with_alloc(), run_box_of_vec_drop_with_alloc_inner())
        };
        assert_eq!(box_u64_sum, 60);
        assert_eq!(box_vec_sum, 3 + 6 + 9);
        counting.assert_empty();
    }

    #[test]
    fn cap_vec_custom_linear_handles_drop_with_each_lifo_zero_leaks() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);

        // Exclusive `&mut C` teardown via `drop_with_each_mut`.
        let mut registry = HandleRegistry::new();
        let n = with alloc = erased.provide() {
            run_custom_handles_drop_with_each_mut(&mut registry)
        };
        assert_eq!(n, 3);
        assert_eq!(registry.closed.as_slice(), &[30, 20, 10]);
        counting.assert_empty();

        // Same via `free_with_each_mut` using active `using alloc: Alloc<'_>`.
        let mut registry2 = HandleRegistry::new();
        with alloc = erased.provide() {
            run_custom_handles_free_with_each_mut(&mut registry2);
        };
        assert_eq!(registry2.closed.as_slice(), &[30, 20, 10]);
        counting.assert_empty();

        // Copyable `&C` teardown via `drop_with_each`.
        let log = SharedLog::new();
        with alloc = erased.provide() {
            run_shared_handles_drop_with_each(&log);
        };
        assert_eq!(log.count.get(), 3);
        assert_eq!(log.weighted_order.get(), 321);
        counting.assert_empty();

        // Empty and ZST linear elements tear down cleanly with zero allocations.
        let mut empty_reg = HandleRegistry::new();
        let mut zst_drops = 0u32;
        with alloc = erased.provide() {
            run_empty_and_zst_linear_handles(&mut empty_reg, &mut zst_drops);
        };
        assert!(empty_reg.closed.is_empty());
        assert_eq!(zst_drops, 3);
        counting.assert_empty();
    }

    #[test]
    fn cap_vec_bump_linear_handles_drop_in_bump_each_mut() {
        let mut inline = Inline::<512>::new();
        let mut registry = HandleRegistry::new();
        {
            let erased = Erased::new(&inline);
            with alloc = erased.handle() {
                run_bump_custom_handles(&mut registry);
            };
            assert!(inline.used() > 0);
        }
        assert_eq!(registry.closed.as_slice(), &[30, 20, 10]);
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    #[test]
    fn cap_nested_vec_every_allocation_failure_zero_leaks() {
        let base = heap().alloc();
        let events = every_failure(&base, |a| -> Result<(), crate::AllocFailure> {
            let erased = Erased::new(a);
            let rows = with alloc = erased.handle() {
                run_fallible_nested_vec()?
            };
            assert_eq!(rows, 3);
            Ok(())
        })
        .expect("every nested allocation failure must leave zero leaks");
        assert!(events >= 4);
    }

    // ---------------------------------------------------------------------------------------------
    // Wave 2 complete `cap` container tests (creation, growth, DropWith, BumpAlloc elision)
    // ---------------------------------------------------------------------------------------------

    struct CountDrop<'a>(&'a core::cell::Cell<u32>);

    impl Drop for CountDrop<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    #[test]
    fn cap_lists_open_and_committed_rows_leave_no_leaks() {
        use crate::cap::Lists;

        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut lists = Lists::with_capacity(2, 4);
            assert_eq!(lists.push_slice(&[1u32, 2]), 0);
            assert_eq!(lists.push_row([]), 1);
            {
                let mut row = lists.open_row();
                assert!(row.is_empty());
                row.try_push(3).unwrap();
                row.extend_from_slice(&[4, 5]);
                assert_eq!(row.len(), 3);
                assert_eq!(row.try_finish().unwrap(), 2);
            }
            {
                let mut unfinished = lists.open_row();
                unfinished.push(6);
            }
            assert_eq!(lists.ends(), &[2, 2, 5]);
            assert_eq!(lists.row(0), &[1, 2]);
            assert_eq!(lists.get(3), None);
            assert_eq!(lists.iter().next_back(), Some(&[3, 4, 5][..]));
            lists.items_mut()[0] = 9;
            assert_eq!(lists.items(), &[9, 2, 3, 4, 5]);
            lists.clear();
            assert!(lists.is_empty());
            assert!(lists.items().is_empty());
            lists.free();

            let mut nested = Lists::new();
            let mut row = nested.open_row();
            row.push(CompactVec::from_slice(&[7u32, 8]));
            assert_eq!(row.finish(), 0);
            nested.free_elements_with();
        };
        counting.assert_empty();
    }

    #[test]
    fn cap_lists_allocator_failure_preserves_committed_rows() {
        use crate::cap::Lists;

        let events = every_failure(&heap().alloc(), |allocator| {
            let erased = Erased::new(allocator);
            with alloc = erased.handle() {
                let mut lists = Lists::try_with_capacity(1, 1)?;
                lists.push_row([1u32]);
                let result = {
                    let mut row = lists.open_row();
                    match row.try_extend_from_slice(&[2, 3, 4]) {
                        Ok(()) => row.try_finish(),
                        Err(failure) => Err(failure),
                    }
                };
                assert_eq!(lists.row(0), &[1]);
                if result.is_err() {
                    assert_eq!(lists.items(), &[1]);
                    assert_eq!(lists.ends(), &[1]);
                }
                lists.free();
                result
            }
        })
        .expect("every allocation failure must leave zero leaks");
        assert!(events >= 4);
    }

    #[test]
    fn cap_lists_bump_drop_elision() {
        use crate::cap::Lists;

        let mut inline = Inline::<1024>::new();
        {
            let erased = Erased::new(&inline);
            let bump = erased.bump();
            let drops = core::cell::Cell::new(0);
            let (copy, dropping) = with alloc = erased.handle() {
                let mut copy = Lists::new();
                copy.push_slice(&[1u64, 2]);
                let mut dropping = Lists::new();
                dropping.push_row([CountDrop(&drops), CountDrop(&drops)]);
                (copy, dropping)
            };
            copy.drop_with(bump);
            assert_eq!(drops.get(), 0);
            dropping.drop_with(bump);
            assert_eq!(drops.get(), 2);
            assert!(inline.used() > 0);
        }
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    fn run_raw_buf_roundtrip() -> (usize, usize) using alloc: Alloc<'_> {
        let mut buf = crate::cap::RawBuf::<u64>::with_capacity(4);
        let cap0 = buf.capacity();
        buf.reserve(cap0, 12);
        let cap1 = buf.capacity();
        buf.shrink_to(8);
        let cap2 = buf.capacity();
        buf.free();
        (cap0, cap1.min(cap2) + (cap1 - cap2))
    }

    #[test]
    fn cap_raw_buf_growth_drop_with_and_bump_elision() {
        {
            let counting = Counting::new(heap().alloc());
            let erased = Erased::new(&counting);
            let handle = erased.handle();
            let (cap0, cap1) = with alloc = handle {
                run_raw_buf_roundtrip()
            };
            assert_eq!(cap0, 4);
            assert!(cap1 >= 16);
            counting.assert_empty();

            // DropWith<Alloc> frees all bytes.
            let buf = with alloc = handle {
                crate::cap::RawBuf::<u32>::with_capacity(16)
            };
            assert!(counting.live() > 0);
            buf.drop_with(handle);
            counting.assert_empty();
        }

        // BumpAlloc drop_with performs 0 deallocations.
        let mut inline = Inline::<512>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let b = with alloc = erased_bump.handle() {
                crate::cap::RawBuf::<u64>::with_capacity(8)
            };
            let used_before = inline.used();
            assert!(used_before >= 64);
            b.drop_with(bump);
            assert_eq!(inline.used(), used_before);
        }
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    fn run_soa_roundtrip() -> (usize, u64, u32) using alloc: Alloc<'_> {
        let mut soa = crate::cap::Soa::<(u64, u32, u8)>::with_capacity(2);
        for i in 0u64..32 {
            soa.push((i * 10, i as u32, (i % 7) as u8));
        }
        soa.insert_shift(0, (999, 77, 1));
        let popped = soa.remove_shift(0);
        assert_eq!(popped, (999, 77, 1));
        let col0_sum: u64 = soa.column::<0>().iter().copied().sum();
        let col1_last = *soa.column::<1>().last().unwrap();
        let cloned = soa.clone_in();
        assert_eq!(cloned.len(), soa.len());
        cloned.free();
        soa.shrink_to_fit();
        let len = soa.len();
        soa.free();
        (len, col0_sum, col1_last)
    }

    fn build_soa_drops<'a>(drops: &'a core::cell::Cell<u32>, n: u32) -> crate::cap::Soa<(u32, CountDrop<'a>)>
    using alloc: Alloc<'_>
    {
        let mut s = crate::cap::Soa::new();
        for i in 0..n {
            s.push((i, CountDrop(drops)));
        }
        s
    }

    #[test]
    fn cap_soa_growth_drop_with_and_bump_elision() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let (len, sum, last) = with alloc = handle {
            run_soa_roundtrip()
        };
        assert_eq!(len, 32);
        assert_eq!(sum, (0u64..32).map(|i| i * 10).sum::<u64>());
        assert_eq!(last, 31);
        counting.assert_empty();

        // DropWith<Alloc> runs destructors and frees slab.
        let drops = core::cell::Cell::new(0u32);
        let soa = with alloc = handle {
            build_soa_drops(&drops, 10)
        };
        assert_eq!(drops.get(), 0);
        assert!(counting.live() > 0);
        soa.drop_with(handle);
        assert_eq!(drops.get(), 10);
        counting.assert_empty();
    }

    #[test]
    fn cap_soa_bump_drop_elision() {
        let mut inline = Inline::<2048>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let copy_soa = with alloc = erased_bump.handle() {
                crate::cap::Soa::<(u64, u32)>::from_elem((7, 3), 16)
            };
            copy_soa.drop_with(bump);

            let drop_count = core::cell::Cell::new(0u32);
            let drop_soa = with alloc = erased_bump.handle() {
                build_soa_drops(&drop_count, 5)
            };
            drop_soa.drop_with(bump);
            assert_eq!(drop_count.get(), 5);
            assert!(inline.used() > 0);
        }
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    fn run_deque_roundtrip() -> (usize, i32, i32) using alloc: Alloc<'_> {
        let mut q = crate::cap::VecDeque::<i32>::with_capacity(2);
        for i in 0..20 {
            q.push_back(i);
            q.push_front(-i - 1);
        }
        let first = q.pop_front().unwrap();
        let last = q.pop_back().unwrap();
        assert_eq!(q.iter().count(), q.len());
        let len = q.len();
        q.free();
        (len, first, last)
    }

    fn build_deque_drops<'a>(drops: &'a core::cell::Cell<u32>, pairs: usize) -> crate::cap::VecDeque<CountDrop<'a>>
    using alloc: Alloc<'_>
    {
        let mut d = crate::cap::VecDeque::new();
        for _ in 0..pairs {
            d.push_back(CountDrop(drops));
            d.push_front(CountDrop(drops));
        }
        d
    }

    fn build_deque_u32(n: u32) -> crate::cap::VecDeque<u32> using alloc: Alloc<'_> {
        let mut d = crate::cap::VecDeque::new();
        d.extend(0..n);
        d
    }

    #[test]
    fn cap_vec_deque_growth_wrap_drop_with_and_bump_elision() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let (len, first, last) = with alloc = handle {
            run_deque_roundtrip()
        };
        assert_eq!(len, 38);
        assert_eq!(first, -20);
        assert_eq!(last, 19);
        counting.assert_empty();

        // DropWith<Alloc> frees all elements on wrapped ring.
        let drops = core::cell::Cell::new(0u32);
        let q = with alloc = handle {
            build_deque_drops(&drops, 6)
        };
        q.drop_with(handle);
        assert_eq!(drops.get(), 12);
        counting.assert_empty();
    }

    #[test]
    fn cap_vec_deque_bump_drop_elision() {
        let mut inline = Inline::<1024>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let q_copy = with alloc = erased_bump.handle() {
                build_deque_u32(32)
            };
            q_copy.drop_with(bump);

            let bump_drops = core::cell::Cell::new(0u32);
            let q_drop = with alloc = erased_bump.handle() {
                build_deque_drops(&bump_drops, 4)
            };
            q_drop.drop_with(bump);
            assert_eq!(bump_drops.get(), 8);
        }
        inline.reset();
    }

    fn run_btree_roundtrip() -> (usize, usize, u32) using alloc: Alloc<'_> {
        let mut map = crate::cap::BTreeMap::<u32, u32>::new();
        for i in (0..100u32).rev() {
            assert_eq!(map.insert(i, i * 10), None);
        }
        assert_eq!(map.first_key_value(), Some((&0, &0)));
        assert_eq!(map.last_key_value(), Some((&99, &990)));
        assert_eq!(map.get(&42), Some(&420));
        let removed = map.remove(&42).unwrap();
        let range_count = map.range(10..20).count();
        assert_eq!(range_count, 10);
        let cloned = map.clone_in();
        assert_eq!(cloned.len(), map.len());
        cloned.free();
        let map_len = map.len();
        map.free();

        let mut set = crate::cap::BTreeSet::<u32>::new();
        for i in 0..50u32 {
            assert!(set.insert(i * 2));
        }
        assert!(!set.insert(10));
        assert!(set.contains(&10));
        assert!(set.remove(&10));
        let set_len = set.len();
        set.free();
        (map_len, set_len, removed)
    }

    fn build_btree_u64(n: u32) -> crate::cap::BTreeMap<u32, u64> using alloc: Alloc<'_> {
        let mut m = crate::cap::BTreeMap::new();
        for i in 0..n {
            m.insert(i, i as u64);
        }
        m
    }

    fn build_btree_drops<'a>(drops: &'a core::cell::Cell<u32>, n: u32) -> crate::cap::BTreeMap<u32, CountDrop<'a>>
    using alloc: Alloc<'_>
    {
        let mut m = crate::cap::BTreeMap::new();
        for i in 0..n {
            m.insert(i, CountDrop(drops));
        }
        m
    }

    #[test]
    fn cap_btree_map_and_set_growth_drop_with_and_bump_elision() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let (map_len, set_len, removed) = with alloc = handle {
            run_btree_roundtrip()
        };
        assert_eq!(map_len, 99);
        assert_eq!(set_len, 49);
        assert_eq!(removed, 420);
        counting.assert_empty();

        // DropWith<Alloc> frees all nodes and runs value destructors.
        let drops = core::cell::Cell::new(0u32);
        let map = with alloc = handle {
            build_btree_drops(&drops, 40)
        };
        assert!(counting.live() > 0);
        map.drop_with(handle);
        assert_eq!(drops.get(), 40);
        counting.assert_empty();
    }

    #[test]
    fn cap_btree_bump_drop_elision() {
        let mut inline = Inline::<16384>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let m_copy = with alloc = erased_bump.handle() {
                build_btree_u64(32)
            };
            m_copy.drop_with(bump);

            let bump_drops = core::cell::Cell::new(0u32);
            let m_drop = with alloc = erased_bump.handle() {
                build_btree_drops(&bump_drops, 20)
            };
            m_drop.drop_with(bump);
            assert_eq!(bump_drops.get(), 20);
        }
        inline.reset();
    }

    fn run_arc_rc_thin_roundtrip(
        arc_drops: &core::cell::Cell<u32>,
        rc_drops: &core::cell::Cell<u32>,
    ) -> bool using alloc: Alloc<'_> {
        let mut ok = true;
        // Arc<T>
        let mut a = crate::cap::Arc::new(42u64);
        ok &= a.strong_count() == 1;
        *a.get_mut().unwrap() = 99;
        let b = a.share();
        ok &= a.strong_count() == 2;
        ok &= a.get_mut().is_none();
        *a.make_mut() = 123;
        ok &= *a == 123 && *b == 99;
        let unwrapped = match a.try_unwrap() {
            Ok(v) => v,
            Err(a) => {
                a.free();
                0
            }
        };
        ok &= unwrapped == 123;
        b.free();

        let d1 = crate::cap::Arc::new(CountDrop(arc_drops));
        let d2 = d1.share();
        d1.free();
        ok &= arc_drops.get() == 0;
        d2.free();
        ok &= arc_drops.get() == 1;

        // Rc<T>
        let mut r1 = crate::cap::Rc::new(7u32);
        let r2 = r1.share();
        ok &= r1.strong_count() == 2;
        *r1.make_mut() = 8;
        ok &= *r1 == 8 && *r2 == 7;
        r1.free();
        r2.free();

        let rd = crate::cap::Rc::new(CountDrop(rc_drops));
        rd.free();
        ok &= rc_drops.get() == 1;

        // ThinArc<H, T>, ThinArcSlice<T>, ThinStr
        let ta = crate::cap::ThinArc::from_header_and_slice(11u32, &[1u64, 2, 3, 4]);
        ok &= *ta.header() == 11 && ta.slice() == [1, 2, 3, 4];
        let ta2 = ta.share();
        ok &= ta.strong_count() == 2;
        ta.free();
        ok &= ta2.strong_count() == 1;
        ta2.free();

        let ts: crate::cap::ThinArcSlice<u16> =
            crate::cap::ThinArcSlice::from_header_and_slice((), &[9, 8, 7]);
        ok &= ts.slice() == [9, 8, 7];
        ts.free();

        let empty = crate::cap::ThinStr::empty();
        ok &= empty.is_empty() && empty.is_immortal();
        empty.free();

        let s1 = crate::cap::ThinStr::from_str("blaze-cap");
        ok &= s1.as_str() == "blaze-cap";
        let s2 = s1.share();
        s1.free();
        s2.free();
        ok
    }

    #[test]
    fn cap_arc_rc_thin_arc_and_thin_str_drop_with_and_bump() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let arc_drops = core::cell::Cell::new(0u32);
        let rc_drops = core::cell::Cell::new(0u32);
        let ok = with alloc = handle {
            run_arc_rc_thin_roundtrip(&arc_drops, &rc_drops)
        };
        assert!(ok);
        counting.assert_empty();

        // Explicit DropWith<Alloc> on each handle type.
        let a = with alloc = handle { crate::cap::Arc::new(10u64) };
        a.drop_with(handle);
        let r = with alloc = handle { crate::cap::Rc::new(20u64) };
        r.drop_with(handle);
        let t = with alloc = handle { crate::cap::ThinArc::from_header_and_slice(1u8, &[2u8, 3]) };
        t.drop_with(handle);
        let s = with alloc = handle { crate::cap::ThinStr::from_str("drop-with") };
        s.drop_with(handle);
        counting.assert_empty();
    }

    #[test]
    fn cap_arc_rc_thin_bump_drop_elision() {
        let mut inline = Inline::<1024>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let a = with alloc = erased_bump.handle() { crate::cap::Arc::new(5u64) };
            a.drop_with(bump);
            let r = with alloc = erased_bump.handle() { crate::cap::Rc::new(6u64) };
            r.drop_with(bump);
            let t = with alloc = erased_bump.handle() {
                crate::cap::ThinArc::from_header_and_slice(1u8, &[2u8, 3, 4])
            };
            t.drop_with(bump);
            let s = with alloc = erased_bump.handle() { crate::cap::ThinStr::from_str("arena-str") };
            s.drop_with(bump);
        }
        inline.reset();
    }

    fn run_heap4_packed_segs_cursor_roundtrip() using alloc: Alloc<'_> {
        // Heap4<T>
        let mut h = crate::cap::Heap4::<u32>::new();
        for &x in &[40u32, 10, 30, 5, 25, 15, 35, 20] {
            h.push(x);
        }
        assert_eq!(h.peek(), Some(&5));
        let mut out = Vec::<u32>::new();
        while let Some(v) = h.pop() {
            out.push(v);
        }
        assert_eq!(out.as_slice(), &[5, 10, 15, 20, 25, 30, 35, 40]);
        out.free();
        h.free();

        // Packed<T, K>
        let mut p = crate::cap::Packed::<u32, 4>::with_capacity(64, 16);
        for i in 0..16u32 {
            p.push(&(i * 3));
        }
        assert_eq!(p.len(), 16);
        assert_eq!(p.byte_len(), 64);
        let from_10: u32 = p.seek(10).unwrap().next().unwrap();
        assert_eq!(from_10, 30);
        let copy = p.clone_in();
        assert_eq!(copy.as_bytes(), p.as_bytes());
        copy.free();
        p.free();

        // SharedSegs<T> + Appender
        let mut segs = crate::cap::SharedSegs::<u32>::new();
        {
            let mut app = segs.appender().unwrap();
            assert!(segs.appender().is_none());
            for i in 0..40u32 {
                let idx = app.push(i * 5);
                assert_eq!(idx, i as usize);
            }
        }
        assert_eq!(segs.len(), 40);
        for i in 0..40usize {
            assert_eq!(segs.get(i), Some(&((i as u32) * 5)));
        }
        segs.clear_keep_first();
        assert!(segs.is_empty());
        segs.free();

        // ByteCursor over cap::Vec<u8>
        let mut buf = Vec::<u8>::with_capacity(4);
        {
            let mut cur = crate::cap::ByteCursor::new(&mut buf);
            cur.write_slice(b"abc");
            cur.reserve(16);
            assert!(cur.push_within_cap(b'd'));
            assert!(cur.copy_match_within_cap(4, 8));
            cur.try_fill_bytes(b'!', 3).unwrap();
        }
        assert_eq!(buf.as_slice(), b"abcdabcdabcd!!!");
        buf.free();
    }

    fn build_heap_sample() -> crate::cap::Heap4<u32> using alloc: Alloc<'_> {
        let mut h = crate::cap::Heap4::new();
        h.push(3);
        h.push(1);
        h.push(2);
        h
    }

    fn build_packed_sample() -> crate::cap::Packed<u16, 2> using alloc: Alloc<'_> {
        let mut p = crate::cap::Packed::new();
        p.push(&7);
        p.push(&9);
        p
    }

    fn build_segs_sample() -> crate::cap::SharedSegs<u64> using alloc: Alloc<'_> {
        let s = crate::cap::SharedSegs::new();
        if let Some(mut app) = s.appender() {
            app.push(100);
            app.push(200);
        }
        s
    }

    #[test]
    fn cap_heap4_packed_shared_segs_and_byte_cursor() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();

        with alloc = handle {
            run_heap4_packed_segs_cursor_roundtrip();
        };
        counting.assert_empty();

        // Explicit DropWith<Alloc> on Heap4, Packed, SharedSegs.
        let h = with alloc = handle { build_heap_sample() };
        let p = with alloc = handle { build_packed_sample() };
        let s = with alloc = handle { build_segs_sample() };
        h.drop_with(handle);
        p.drop_with(handle);
        s.drop_with(handle);
        counting.assert_empty();
    }

    #[test]
    fn cap_heap4_packed_shared_segs_bump_drop_elision() {
        let mut inline = Inline::<4096>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            let h = with alloc = erased_bump.handle() { build_heap_sample() };
            h.drop_with(bump);
            let p = with alloc = erased_bump.handle() { build_packed_sample() };
            p.drop_with(bump);
            let s = with alloc = erased_bump.handle() { build_segs_sample() };
            s.drop_with(bump);
        }
        inline.reset();
    }
}
