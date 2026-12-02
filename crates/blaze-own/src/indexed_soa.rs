//! Zero-cost `#![no_std]` length-branded indexing over [`Soa`](crate::Soa) and parallel columns.
//!
//! Uses an invariant lifetime brand `'id` (GhostCell / `indexing`-crate style, matching
//! [`Brand<'id>`](crate::Brand)) to prove statically that a [`BrandedIdx<'id>`] is strictly
//! smaller than the shared length `L` of every [`BrandedCol<'a, 'id, T>`] and
//! [`BrandedColMut<'a, 'id, T>`] bound in the same [`with_shared_len`] scope:
//!
//! - Lengths are verified **once** up front when binding sibling slices (`bind_slice` /
//!   `bind_slice_mut` / [`with_soa_cols!`]).
//! - Every subsequent element load or store (`col[i]`, `col.get(i)`, `col.get_mut(i)`) is **100%
//!   bounds-check-free** and needs zero `usize::try_from` conversions.
//! - Mixing an index from one scope with a column from another scope is rejected at compile time
//!   because `'id` is invariant (`PhantomData<fn(&'id ()) -> &'id ()>`).
//!
//! # Example
//!
//! ```
//! use blaze_own::with_soa_cols;
//!
//! let dom_tin = [1u32, 2, 3, 4];
//! let dom_tout = [8u32, 7, 6, 5];
//! let mut idom = [0u32; 4];
//! let rpo_num = [0u32, 1, 2, 3];
//!
//! let sum = with_soa_cols!(
//!     |len|
//!     dom_tin = &dom_tin,
//!     dom_tout = &dom_tout,
//!     mut idom = &mut idom,
//!     rpo_num = &rpo_num
//!     => {
//!         let mut acc = 0u32;
//!         for i in len.iter() {
//!             let v = dom_tin[i].wrapping_add(dom_tout[i]).wrapping_add(rpo_num[i]);
//!             idom[i] = v;
//!             acc = acc.wrapping_add(v);
//!         }
//!         acc
//!     }
//! );
//! assert_eq!(sum, Ok(42));
//! assert_eq!(idom, [9, 10, 11, 12]);
//! ```

use core::alloc::Allocator;
use core::{
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    iter::{FusedIterator, TrustedLen},
    marker::PhantomData,
    mem::{align_of, size_of},
    ops::{Index, IndexMut},
    ptr::NonNull,
    slice,
};

use crate::{
    BitCol, FrameBitCol, FrameSoa, FrameVecIdx, LenIdx, Soa, UnmanagedBitCol, UnmanagedSoa,
    UnmanagedVecIdx, Vec,
    blaze_int::Cast,
    soa::{ColumnAt, Columns, col_start_in, starts_in},
};

/// Invariant phantom marker ensuring two `'id` lifetimes from distinct scopes never unify.
type InvariantBrand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

/// Maximum length supported by 32-bit [`BrandedIdx`] (`u32::MAX` elements).
///
/// Every valid index in `0..len` satisfies `idx < u32::MAX`, so [`BrandedRange`] never overflows
/// `u32` even at `len == MAX_BRANDED_LEN`.
pub const MAX_BRANDED_LEN: usize = Cast::<u32, usize>::widen(u32::MAX);

/// Failure returned when binding a column whose length disagrees with the scope's [`BrandedLen`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LenMismatch {
    pub expected: usize,
    pub actual: usize,
}

impl fmt::Display for LenMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "branded column length mismatch: expected {} elements, got {}",
            self.expected, self.actual
        )
    }
}

impl core::error::Error for LenMismatch {}

/// Failure returned by [`try_with_shared_len`] when a length exceeds [`MAX_BRANDED_LEN`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LenOverflow {
    pub len: usize,
    pub max: usize,
}

impl fmt::Display for LenOverflow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "branded length {} exceeds maximum 32-bit index bound {}", self.len, self.max)
    }
}

impl core::error::Error for LenOverflow {}

/// Compact 4-byte index statically proven to satisfy `0 <= self.raw() < len('id)`.
///
/// Because `'id` is invariant, a `BrandedIdx<'id>` can only index [`BrandedCol<'a, 'id, T>`] or
/// [`BrandedColMut<'a, 'id, T>`] bound to the exact same [`BrandedLen<'id>`] scope.
///
/// # Compile-time brand isolation
///
/// ```compile_fail
/// use blaze_own::indexed_soa::with_shared_len;
///
/// let a = [10u32, 20, 30];
/// let b = [100u32, 200];
/// with_shared_len(a.len(), |len_a| {
///     if let Some(idx_a) = len_a.check(2) {
///         with_shared_len(b.len(), |len_b| {
///             if let Ok(col_b) = len_b.bind_slice(&b) {
///                 // Must fail to compile: `idx_a` carries `'id1` while `col_b` carries `'id2`.
///                 let _ = col_b[idx_a];
///             }
///         });
///     }
/// });
/// ```
///
/// ```compile_fail
/// use blaze_own::indexed_soa::{BrandedIdx, with_shared_len};
///
/// // Must fail to compile: a `BrandedIdx<'id>` cannot escape its generative scope.
/// let _escaped: BrandedIdx<'_> = with_shared_len(4, |len| {
///     match len.first() {
///         Some(idx) => idx,
///         None => unreachable!(),
///     }
/// });
/// ```
#[repr(transparent)]
pub struct BrandedIdx<'id>(u32, InvariantBrand<'id>);

const _: () = {
    assert!(size_of::<BrandedIdx<'_>>() == 4);
    assert!(align_of::<BrandedIdx<'_>>() == 4);
};

impl Copy for BrandedIdx<'_> {}

impl Clone for BrandedIdx<'_> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl PartialEq for BrandedIdx<'_> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for BrandedIdx<'_> {}

impl PartialOrd for BrandedIdx<'_> {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BrandedIdx<'_> {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0)
    }
}

impl Hash for BrandedIdx<'_> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl fmt::Debug for BrandedIdx<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("BrandedIdx").field(&self.0).finish()
    }
}

impl<'id> BrandedIdx<'id> {
    /// Underlying `u32` index (`0 <= self.raw() < len('id)`).
    #[inline(always)]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Widens the `u32` index to `usize` losslessly (zero runtime checks).
    #[inline(always)]
    pub const fn as_usize(self) -> usize {
        Cast::<u32, usize>::widen(self.0)
    }
}

/// Exact-size double-ended iterator over every [`BrandedIdx<'id>`] in `0..len('id)`.
pub struct BrandedRange<'id> {
    cur: u32,
    end: u32,
    _brand: InvariantBrand<'id>,
}

impl Copy for BrandedRange<'_> {}

impl Clone for BrandedRange<'_> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl PartialEq for BrandedRange<'_> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.cur == other.cur && self.end == other.end
    }
}

impl Eq for BrandedRange<'_> {}

impl fmt::Debug for BrandedRange<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BrandedRange")
            .field("cur", &self.cur)
            .field("end", &self.end)
            .finish()
    }
}

impl<'id> BrandedRange<'id> {
    /// Number of remaining branded indices in this range.
    #[inline(always)]
    pub const fn remaining(&self) -> usize {
        Cast::<u32, usize>::widen(self.end - self.cur)
    }
}

impl<'id> Iterator for BrandedRange<'id> {
    type Item = BrandedIdx<'id>;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.cur < self.end {
            let idx = self.cur;
            self.cur += 1;
            Some(BrandedIdx(idx, PhantomData))
        } else {
            None
        }
    }

    #[inline(always)]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.remaining();
        (rem, Some(rem))
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let Ok(step) = u32::try_from(n) else {
            self.cur = self.end;
            return None;
        };
        if step >= self.end - self.cur {
            self.cur = self.end;
            return None;
        }
        let idx = self.cur + step;
        self.cur = idx + 1;
        Some(BrandedIdx(idx, PhantomData))
    }
}

impl<'id> DoubleEndedIterator for BrandedRange<'id> {
    #[inline(always)]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.cur < self.end {
            self.end -= 1;
            Some(BrandedIdx(self.end, PhantomData))
        } else {
            None
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let Ok(step) = u32::try_from(n) else {
            self.end = self.cur;
            return None;
        };
        if step >= self.end - self.cur {
            self.end = self.cur;
            return None;
        }
        self.end -= step + 1;
        Some(BrandedIdx(self.end, PhantomData))
    }
}

impl ExactSizeIterator for BrandedRange<'_> {
    #[inline(always)]
    fn len(&self) -> usize {
        self.remaining()
    }
}

impl FusedIterator for BrandedRange<'_> {}

// SAFETY: `size_hint` reports `(self.end - self.cur, Some(self.end - self.cur))`, the exact
// number of elements remaining until `next()` returns `None`.
unsafe impl TrustedLen for BrandedRange<'_> {}

/// Shared-length capability branded by an invariant lifetime `'id`.
///
/// Constructible only inside [`with_shared_len`] or [`try_with_shared_len`], where
/// `self.0 <= MAX_BRANDED_LEN` is established once for the entire scope.
pub struct BrandedLen<'id>(usize, InvariantBrand<'id>);

const _: () = {
    assert!(size_of::<BrandedLen<'_>>() == size_of::<usize>());
};

impl Copy for BrandedLen<'_> {}

impl Clone for BrandedLen<'_> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl PartialEq for BrandedLen<'_> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for BrandedLen<'_> {}

impl fmt::Debug for BrandedLen<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("BrandedLen").field(&self.0).finish()
    }
}

impl<'id> BrandedLen<'id> {
    /// The shared length `L` of every column bound to this brand.
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.0
    }

    /// Returns `true` iff `self.len() == 0`.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.0 == 0
    }

    /// Iterates over every valid [`BrandedIdx<'id>`] in `0..self.len()`.
    #[inline(always)]
    pub const fn iter(&self) -> BrandedRange<'id> {
        let end = match Cast::<usize, u32>::narrow(self.0) {
            Ok(n) => n,
            Err(_) => u32::MAX,
        };
        BrandedRange { cur: 0, end, _brand: PhantomData }
    }

    /// Validates a raw `u32` index once, returning `Some(BrandedIdx<'id>)` iff `raw < self.len()`.
    #[inline(always)]
    pub const fn check(&self, raw: u32) -> Option<BrandedIdx<'id>> {
        if Cast::<u32, usize>::widen(raw) < self.0 {
            Some(BrandedIdx(raw, PhantomData))
        } else {
            None
        }
    }

    /// Validates a raw `usize` index once, returning `Some(BrandedIdx<'id>)` iff `raw < self.len()`.
    #[inline(always)]
    pub const fn check_usize(&self, raw: usize) -> Option<BrandedIdx<'id>> {
        if raw < self.0 {
            // `raw < self.0 <= MAX_BRANDED_LEN == u32::MAX as usize`, so narrowing is exact.
            match Cast::<usize, u32>::narrow(raw) {
                Ok(idx) => Some(BrandedIdx(idx, PhantomData)),
                Err(_) => None,
            }
        } else {
            None
        }
    }

    /// First valid index (`0`), or `None` if `self.is_empty()`.
    #[inline(always)]
    pub const fn first(&self) -> Option<BrandedIdx<'id>> {
        self.check(0)
    }

    /// Last valid index (`len - 1`), or `None` if `self.is_empty()`.
    #[inline(always)]
    pub const fn last(&self) -> Option<BrandedIdx<'id>> {
        if self.0 == 0 {
            None
        } else {
            self.check_usize(self.0 - 1)
        }
    }

    /// Verifies `slice.len() == self.len()` **once** and returns a bounds-check-free
    /// [`BrandedCol<'a, 'id, T>`].
    #[inline]
    pub fn bind_slice<'a, T>(&self, slice: &'a [T]) -> Result<BrandedCol<'a, 'id, T>, LenMismatch> {
        if slice.len() == self.0 {
            Ok(BrandedCol(slice, PhantomData))
        } else {
            Err(LenMismatch { expected: self.0, actual: slice.len() })
        }
    }

    /// Verifies `slice.len() == self.len()` **once** and returns a bounds-check-free mutable
    /// [`BrandedColMut<'a, 'id, T>`].
    #[inline]
    pub fn bind_slice_mut<'a, T>(
        &self,
        slice: &'a mut [T],
    ) -> Result<BrandedColMut<'a, 'id, T>, LenMismatch> {
        if slice.len() == self.0 {
            Ok(BrandedColMut(slice, PhantomData))
        } else {
            Err(LenMismatch { expected: self.0, actual: slice.len() })
        }
    }

    /// Verifies `soa.len() == self.len()` **once** and returns an allocator-free [`BrandedSoa`]
    /// whose columns all project to [`BrandedCol`] with **zero** further length checks.
    ///
    /// Works identically with [`UnmanagedSoa`], [`FrameSoa`], and legacy [`Soa`].
    #[inline]
    pub fn bind_soa<'a, S: SoaView>(
        &self,
        soa: &'a S,
    ) -> Result<BrandedSoa<'a, 'id, S::Columns>, LenMismatch> {
        let (base, len, cap) = soa.soa_raw_parts();
        if len == self.0 {
            Ok(BrandedSoa { base, len, cap, _borrow: PhantomData, _brand: PhantomData })
        } else {
            Err(LenMismatch { expected: self.0, actual: len })
        }
    }

    /// Verifies `soa.len() == self.len()` **once** and returns an allocator-free [`BrandedSoaMut`]
    /// whose columns all project to [`BrandedCol`] / [`BrandedColMut`] with **zero** further
    /// length checks.
    ///
    /// Works identically with [`UnmanagedSoa`], [`FrameSoa`], and legacy [`Soa`].
    #[inline]
    pub fn bind_soa_mut<'a, S: SoaViewMut>(
        &self,
        #[blaze::consumes] soa: &'a mut S,
    ) -> Result<BrandedSoaMut<'a, 'id, S::Columns>, LenMismatch> {
        let (base, len, cap) = soa.soa_raw_parts_mut();
        if len == self.0 {
            Ok(BrandedSoaMut { base, len, cap, _borrow: PhantomData, _brand: PhantomData })
        } else {
            Err(LenMismatch { expected: self.0, actual: len })
        }
    }

    /// Verifies `col.len() == self.len()` **once** and returns a bounds-check-free
    /// [`BrandedBitCol<'a, 'id>`].
    ///
    /// Works identically with [`UnmanagedBitCol`], [`FrameBitCol`], and legacy [`BitCol`].
    #[inline]
    pub fn bind_bit_col<'a, B: BitColView>(
        &self,
        col: &'a B,
    ) -> Result<BrandedBitCol<'a, 'id>, LenMismatch> {
        let len = col.bit_col_len();
        let words = col.bit_col_words();
        if len == self.0 && words.len() >= self.0.div_ceil(64) {
            Ok(BrandedBitCol { words, len: self.0, _brand: PhantomData })
        } else {
            Err(LenMismatch { expected: self.0, actual: len })
        }
    }

    /// Verifies `col.len() == self.len()` **once** and returns an allocator-free bounds-check-free
    /// mutable [`BrandedBitColMut<'a, 'id>`].
    ///
    /// Works identically with [`UnmanagedBitCol`], [`FrameBitCol`], and legacy [`BitCol`].
    #[inline]
    pub fn bind_bit_col_mut<'a, B: BitColViewMut>(
        &self,
        #[blaze::consumes] col: &'a mut B,
    ) -> Result<BrandedBitColMut<'a, 'id>, LenMismatch> {
        let len = col.bit_col_len();
        let words = col.bit_col_words_mut();
        if len == self.0 && words.len() >= self.0.div_ceil(64) {
            Ok(BrandedBitColMut { words, len: self.0, _brand: PhantomData })
        } else {
            Err(LenMismatch { expected: self.0, actual: len })
        }
    }
}

/// Immutable slice column whose length is statically proven equal to `len('id)`.
///
/// Indexing via `col[idx]` or `col.get(idx)` performs **zero** runtime bounds checks.
pub struct BrandedCol<'a, 'id, T>(&'a [T], InvariantBrand<'id>);

const _: () = {
    assert!(size_of::<BrandedCol<'_, '_, u32>>() == size_of::<&[u32]>());
};

impl<T> Copy for BrandedCol<'_, '_, T> {}

impl<T> Clone for BrandedCol<'_, '_, T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: PartialEq> PartialEq for BrandedCol<'_, '_, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq> Eq for BrandedCol<'_, '_, T> {}

impl<T: fmt::Debug> fmt::Debug for BrandedCol<'_, '_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<'a, 'id, T> BrandedCol<'a, 'id, T> {
    /// Column length (guaranteed equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` iff this column has zero elements.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Underlying slice view.
    #[inline(always)]
    pub const fn as_slice(&self) -> &'a [T] {
        self.0
    }

    /// Bounds-check-free element lookup at `idx`.
    #[inline(always)]
    pub fn get(&self, idx: BrandedIdx<'id>) -> &'a T {
        // SAFETY: `'id` is invariant (`PhantomData<fn(&'id ()) -> &'id ()>`), so `idx` and `self`
        // were produced inside the same `with_shared_len` / `try_with_shared_len` / `with_soa_branded`
        // scope with a single fixed length `L`. `BrandedIdx<'id>` is only constructed after proving
        // `idx.as_usize() < L`, and `BrandedCol<'a, 'id, T>` is only constructed after proving
        // `self.0.len() == L`. Therefore `idx.as_usize() < self.0.len()` holds unconditionally.
        unsafe { self.0.get_unchecked(idx.as_usize()) }
    }

    /// Iterates over elements by reference.
    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'a, T> {
        self.0.iter()
    }
}

impl<'a, 'id, T> Index<BrandedIdx<'id>> for BrandedCol<'a, 'id, T> {
    type Output = T;

    #[inline(always)]
    fn index(&self, idx: BrandedIdx<'id>) -> &T {
        self.get(idx)
    }
}

/// Mutable slice column whose length is statically proven equal to `len('id)`.
///
/// Indexing via `col[idx]`, `col.get(idx)`, or `col.get_mut(idx)` performs **zero** runtime
/// bounds checks.
pub struct BrandedColMut<'a, 'id, T>(&'a mut [T], InvariantBrand<'id>);

const _: () = {
    assert!(size_of::<BrandedColMut<'_, '_, u32>>() == size_of::<&mut [u32]>());
};

impl<T: PartialEq> PartialEq for BrandedColMut<'_, '_, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq> Eq for BrandedColMut<'_, '_, T> {}

impl<T: fmt::Debug> fmt::Debug for BrandedColMut<'_, '_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<'a, 'id, T> BrandedColMut<'a, 'id, T> {
    /// Column length (guaranteed equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` iff this column has zero elements.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Underlying immutable slice view.
    #[inline(always)]
    pub const fn as_slice(&self) -> &[T] {
        self.0
    }

    /// Underlying mutable slice view.
    #[inline(always)]
    pub const fn as_mut_slice(&mut self) -> &mut [T] {
        self.0
    }

    /// Reborrows this mutable column as an immutable [`BrandedCol`] with the exact same `'id`.
    #[inline(always)]
    pub const fn as_ref_col(&self) -> BrandedCol<'_, 'id, T> {
        BrandedCol(self.0, PhantomData)
    }

    /// Bounds-check-free shared element lookup at `idx`.
    #[inline(always)]
    pub fn get(&self, idx: BrandedIdx<'id>) -> &T {
        // SAFETY: `'id` is invariant (`PhantomData<fn(&'id ()) -> &'id ()>`), so `idx` and `self`
        // were produced inside the same scope of fixed length `L`. `BrandedIdx<'id>` proves
        // `idx.as_usize() < L` and `BrandedColMut` proves `self.0.len() == L`, hence
        // `idx.as_usize() < self.0.len()`.
        unsafe { self.0.get_unchecked(idx.as_usize()) }
    }

    /// Bounds-check-free exclusive element lookup at `idx`.
    #[inline(always)]
    pub fn get_mut(&mut self, idx: BrandedIdx<'id>) -> &mut T {
        // SAFETY: `'id` is invariant (`PhantomData<fn(&'id ()) -> &'id ()>`), so `idx` and `self`
        // were produced inside the same scope of fixed length `L`. `BrandedIdx<'id>` proves
        // `idx.as_usize() < L` and `BrandedColMut` proves `self.0.len() == L`, hence
        // `idx.as_usize() < self.0.len()`. `&mut self` guarantees exclusive access.
        unsafe { self.0.get_unchecked_mut(idx.as_usize()) }
    }

    /// Bounds-check-free simultaneous mutable borrow of two distinct elements `a` and `b`,
    /// returning `None` if `a == b`.
    #[inline]
    pub fn get_disjoint_mut(
        &mut self,
        a: BrandedIdx<'id>,
        b: BrandedIdx<'id>,
    ) -> Option<(&mut T, &mut T)> {
        if a == b {
            return None;
        }
        let base = self.0.as_mut_ptr();
        // SAFETY: `a.as_usize() < self.0.len()` by invariant brand `'id`.
        let ptr_a = unsafe { base.add(a.as_usize()) };
        // SAFETY: `b.as_usize() < self.0.len()` by invariant brand `'id`.
        let ptr_b = unsafe { base.add(b.as_usize()) };
        // SAFETY: `a != b` so `ptr_a` and `ptr_b` point to distinct, initialized elements owned
        // exclusively through `&mut self`.
        let ref_a = unsafe { &mut *ptr_a };
        // SAFETY: distinct from `ptr_a` (`a != b`) and valid within `self.0`.
        let ref_b = unsafe { &mut *ptr_b };
        Some((ref_a, ref_b))
    }

    /// Iterates over elements by shared reference.
    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.0.iter()
    }

    /// Iterates over elements by mutable reference.
    #[inline]
    pub fn iter_mut(&mut self) -> core::slice::IterMut<'_, T> {
        self.0.iter_mut()
    }
}

impl<'a, 'id, T> Index<BrandedIdx<'id>> for BrandedColMut<'a, 'id, T> {
    type Output = T;

    #[inline(always)]
    fn index(&self, idx: BrandedIdx<'id>) -> &T {
        self.get(idx)
    }
}

impl<'a, 'id, T> IndexMut<BrandedIdx<'id>> for BrandedColMut<'a, 'id, T> {
    #[inline(always)]
    fn index_mut(&mut self, idx: BrandedIdx<'id>) -> &mut T {
        self.get_mut(idx)
    }
}

mod sealed_branded {
    pub trait Sealed {}
}

/// Maps a [`Columns`] tuple `(T0, T1, ...)` to its tuples of length-branded column views
/// `(BrandedCol<'a, 'id, T0>, ...)` and `(BrandedColMut<'a, 'id, T0>, ...)`.
pub trait BrandedColumns: Columns + sealed_branded::Sealed {
    /// Tuple of immutable [`BrandedCol`] handles, one per column.
    type Cols<'a, 'id>
    where
        Self: 'a;

    /// Tuple of disjoint mutable [`BrandedColMut`] handles, one per column.
    type ColsMut<'a, 'id>
    where
        Self: 'a;

    /// Wraps a tuple of column slices whose lengths are already proven equal to `len('id)`.
    ///
    /// # Safety
    ///
    /// Every slice in `slices` must have length equal to `len('id)`.
    #[doc(hidden)]
    unsafe fn wrap_slices<'a, 'id>(slices: Self::Slices<'a>) -> Self::Cols<'a, 'id>
    where
        Self: 'a;

    /// Wraps a tuple of disjoint mutable column slices whose lengths are already proven equal to
    /// `len('id)`.
    ///
    /// # Safety
    ///
    /// Every slice in `slices` must have length equal to `len('id)`.
    #[doc(hidden)]
    unsafe fn wrap_slices_mut<'a, 'id>(slices: Self::SlicesMut<'a>) -> Self::ColsMut<'a, 'id>
    where
        Self: 'a;
}

macro_rules! branded_tuple_columns {
    ($($i:tt $t:ident),+) => {
        impl<$($t),+> sealed_branded::Sealed for ($($t,)+) {}

        impl<$($t),+> BrandedColumns for ($($t,)+) {
            type Cols<'a, 'id> = ($(BrandedCol<'a, 'id, $t>,)+)
            where
                Self: 'a;

            type ColsMut<'a, 'id> = ($(BrandedColMut<'a, 'id, $t>,)+)
            where
                Self: 'a;

            #[inline(always)]
            unsafe fn wrap_slices<'a, 'id>(slices: Self::Slices<'a>) -> Self::Cols<'a, 'id>
            where
                Self: 'a,
            {
                ($(BrandedCol(slices.$i, PhantomData),)+)
            }

            #[inline(always)]
            unsafe fn wrap_slices_mut<'a, 'id>(slices: Self::SlicesMut<'a>) -> Self::ColsMut<'a, 'id>
            where
                Self: 'a,
            {
                ($(BrandedColMut(slices.$i, PhantomData),)+)
            }
        }
    };
}

branded_tuple_columns!(0 T0);
branded_tuple_columns!(0 T0, 1 T1);
branded_tuple_columns!(0 T0, 1 T1, 2 T2);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10);
branded_tuple_columns!(0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10, 11 T11);

/// Sealed view over any single-slab SoA container ([`UnmanagedSoa`], [`FrameSoa`], [`Soa`]) so
/// [`BrandedSoa`], [`BrandedSoaMut`], [`with_soa_branded`], and [`with_soa_branded_mut`] are
/// completely allocator-free and work identically across every SoA tier.
pub trait SoaView: sealed_branded::Sealed {
    type Columns: Columns;

    #[doc(hidden)]
    fn soa_raw_parts(&self) -> (NonNull<u8>, usize, usize);
}

/// Mutable sealed view over any single-slab SoA container ([`UnmanagedSoa`], [`FrameSoa`], [`Soa`]).
pub trait SoaViewMut: SoaView {
    #[doc(hidden)]
    fn soa_raw_parts_mut(&mut self) -> (NonNull<u8>, usize, usize);
}

impl<C: Columns, A: Allocator> sealed_branded::Sealed for Soa<C, A> {}
impl<C: Columns, A: Allocator> SoaView for Soa<C, A> {
    type Columns = C;

    #[inline(always)]
    fn soa_raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}
impl<C: Columns, A: Allocator> SoaViewMut for Soa<C, A> {
    #[inline(always)]
    fn soa_raw_parts_mut(&mut self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}

impl<C: Columns> sealed_branded::Sealed for UnmanagedSoa<'_, C> {}
impl<C: Columns> SoaView for UnmanagedSoa<'_, C> {
    type Columns = C;

    #[inline(always)]
    fn soa_raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}
impl<C: Columns> SoaViewMut for UnmanagedSoa<'_, C> {
    #[inline(always)]
    fn soa_raw_parts_mut(&mut self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}

impl<C: Columns> sealed_branded::Sealed for FrameSoa<'_, C> {}
impl<C: Columns> SoaView for FrameSoa<'_, C> {
    type Columns = C;

    #[inline(always)]
    fn soa_raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}
impl<C: Columns> SoaViewMut for FrameSoa<'_, C> {
    #[inline(always)]
    fn soa_raw_parts_mut(&mut self) -> (NonNull<u8>, usize, usize) {
        self.raw_parts()
    }
}

/// Sealed view over any bit-packed column ([`UnmanagedBitCol`], [`FrameBitCol`], [`BitCol`]).
pub trait BitColView: sealed_branded::Sealed {
    #[doc(hidden)]
    fn bit_col_len(&self) -> usize;
    #[doc(hidden)]
    fn bit_col_words(&self) -> &[u64];
}

/// Mutable sealed view over any bit-packed column ([`UnmanagedBitCol`], [`FrameBitCol`], [`BitCol`]).
pub trait BitColViewMut: BitColView {
    #[doc(hidden)]
    fn bit_col_words_mut(&mut self) -> &mut [u64];
}

impl<A: Allocator> sealed_branded::Sealed for BitCol<A> {}
impl<A: Allocator> BitColView for BitCol<A> {
    #[inline(always)]
    fn bit_col_len(&self) -> usize {
        self.len()
    }
    #[inline(always)]
    fn bit_col_words(&self) -> &[u64] {
        self.words()
    }
}
impl<A: Allocator> BitColViewMut for BitCol<A> {
    #[inline(always)]
    fn bit_col_words_mut(&mut self) -> &mut [u64] {
        self.words_mut()
    }
}

impl sealed_branded::Sealed for UnmanagedBitCol<'_> {}
impl BitColView for UnmanagedBitCol<'_> {
    #[inline(always)]
    fn bit_col_len(&self) -> usize {
        self.len()
    }
    #[inline(always)]
    fn bit_col_words(&self) -> &[u64] {
        self.words()
    }
}
impl BitColViewMut for UnmanagedBitCol<'_> {
    #[inline(always)]
    fn bit_col_words_mut(&mut self) -> &mut [u64] {
        self.words_mut()
    }
}

impl sealed_branded::Sealed for FrameBitCol<'_> {}
impl BitColView for FrameBitCol<'_> {
    #[inline(always)]
    fn bit_col_len(&self) -> usize {
        self.len()
    }
    #[inline(always)]
    fn bit_col_words(&self) -> &[u64] {
        self.words()
    }
}
impl BitColViewMut for FrameBitCol<'_> {
    #[inline(always)]
    fn bit_col_words_mut(&mut self) -> &mut [u64] {
        self.words_mut()
    }
}

/// Allocator-free borrowed SoA table bound to a [`BrandedLen<'id>`].
///
/// Works identically over [`UnmanagedSoa`], [`FrameSoa`], and [`Soa`]. Every column shares
/// `len('id)` by construction, so [`BrandedSoa::col`] and [`BrandedSoa::columns`] project columns
/// to [`BrandedCol<'a, 'id, T>`] with **zero** runtime length checks.
pub struct BrandedSoa<'a, 'id, C: Columns> {
    base: NonNull<u8>,
    len: usize,
    cap: usize,
    _borrow: PhantomData<&'a C>,
    _brand: InvariantBrand<'id>,
}

impl<C: Columns> Copy for BrandedSoa<'_, '_, C> {}

impl<C: Columns> Clone for BrandedSoa<'_, '_, C> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, 'id, C: Columns> BrandedSoa<'a, 'id, C> {
    /// Row count of the underlying SoA (equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff the underlying SoA is empty.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Projects column `I` as a bounds-check-free [`BrandedCol<'a, 'id, T>`] with zero runtime checks.
    #[inline(always)]
    pub fn col<const I: usize>(&self) -> BrandedCol<'a, 'id, <C as ColumnAt<I>>::T>
    where
        C: ColumnAt<I>,
    {
        // SAFETY: `self.base` is borrowed immutably for `'a` from a valid SoA slab with `self.len`
        // initialized rows and capacity `self.cap`; column `I` starts aligned at `col_start_in`.
        let s = unsafe {
            slice::from_raw_parts(
                col_start_in::<C>(self.base, self.cap, I).cast::<<C as ColumnAt<I>>::T>(),
                self.len,
            )
        };
        BrandedCol(s, PhantomData)
    }

    /// Projects every column at once as a tuple of bounds-check-free [`BrandedCol<'a, 'id, T_i>`]s.
    #[inline(always)]
    pub fn columns(&self) -> C::Cols<'a, 'id>
    where
        C: BrandedColumns,
    {
        // SAFETY: every column slice in `0..self.len` is live for `'a` and has length `len('id)`.
        unsafe { C::wrap_slices(C::slices(starts_in::<C>(self.base, self.cap), self.len)) }
    }
}

/// Allocator-free mutably borrowed SoA table bound to a [`BrandedLen<'id>`].
///
/// Works identically over [`UnmanagedSoa`], [`FrameSoa`], and [`Soa`]. Every column shares
/// `len('id)` by construction, and length cannot change while borrowed through `BrandedSoaMut`,
/// so [`BrandedSoaMut::col`], [`BrandedSoaMut::col_mut`], [`BrandedSoaMut::columns`], and
/// [`BrandedSoaMut::columns_mut`] project to bounds-check-free [`BrandedCol`] / [`BrandedColMut`]
/// handles with **zero** runtime length checks.
pub struct BrandedSoaMut<'a, 'id, C: Columns> {
    base: NonNull<u8>,
    len: usize,
    cap: usize,
    _borrow: PhantomData<&'a mut C>,
    _brand: InvariantBrand<'id>,
}

impl<'a, 'id, C: Columns> BrandedSoaMut<'a, 'id, C> {
    /// Row count of the underlying SoA (equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff the underlying SoA is empty.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Reborrows this mutable SoA as an immutable [`BrandedSoa`] with the exact same `'id`.
    #[inline(always)]
    pub const fn as_ref_soa(&self) -> BrandedSoa<'_, 'id, C> {
        BrandedSoa {
            base: self.base,
            len: self.len,
            cap: self.cap,
            _borrow: PhantomData,
            _brand: PhantomData,
        }
    }

    /// Projects column `I` as a bounds-check-free [`BrandedCol<'_, 'id, T>`].
    #[inline(always)]
    pub fn col<const I: usize>(&self) -> BrandedCol<'_, 'id, <C as ColumnAt<I>>::T>
    where
        C: ColumnAt<I>,
    {
        self.as_ref_soa().col::<I>()
    }

    /// Projects column `I` as a bounds-check-free mutable [`BrandedColMut<'_, 'id, T>`].
    #[inline(always)]
    pub fn col_mut<const I: usize>(&mut self) -> BrandedColMut<'_, 'id, <C as ColumnAt<I>>::T>
    where
        C: ColumnAt<I>,
    {
        // SAFETY: `&mut self` grants exclusive access to the slab for this borrow; column `I`
        // holds `self.len` initialized elements at aligned start `col_start_in`.
        let s = unsafe {
            slice::from_raw_parts_mut(
                col_start_in::<C>(self.base, self.cap, I).cast::<<C as ColumnAt<I>>::T>(),
                self.len,
            )
        };
        BrandedColMut(s, PhantomData)
    }

    /// Projects every column at once as a tuple of bounds-check-free [`BrandedCol<'_, 'id, T_i>`]s.
    #[inline(always)]
    pub fn columns(&self) -> C::Cols<'_, 'id>
    where
        C: BrandedColumns,
    {
        self.as_ref_soa().columns()
    }

    /// Projects every column at once as a tuple of simultaneous disjoint mutable
    /// [`BrandedColMut<'_, 'id, T_i>`]s.
    #[inline(always)]
    pub fn columns_mut(&mut self) -> C::ColsMut<'_, 'id>
    where
        C: BrandedColumns,
    {
        // SAFETY: `&mut self` grants exclusive access; every non-ZST column is disjoint in the
        // single slab and has length `self.len == len('id)`.
        unsafe { C::wrap_slices_mut(C::slices_mut(starts_in::<C>(self.base, self.cap), self.len)) }
    }

    /// Consumes this handle and splits the underlying SoA into a tuple of disjoint mutable
    /// [`BrandedColMut<'a, 'id, T_i>`]s carrying the full borrow lifetime `'a`.
    #[inline(always)]
    pub fn into_columns_mut(self) -> C::ColsMut<'a, 'id>
    where
        C: BrandedColumns,
    {
        // SAFETY: `self` exclusively owns the `&'a mut` borrow of the slab; every non-ZST column
        // is disjoint and has length `self.len == len('id)`.
        unsafe { C::wrap_slices_mut(C::slices_mut(starts_in::<C>(self.base, self.cap), self.len)) }
    }
}

/// Iterator over the ascending [`BrandedIdx<'id>`] positions of set (`true`) bits in a
/// [`BrandedBitCol`] or [`BrandedBitColMut`].
pub struct BrandedOnesIter<'a, 'id> {
    words: &'a [u64],
    next_word: usize,
    current: u64,
    len: usize,
    _brand: InvariantBrand<'id>,
}

impl Copy for BrandedOnesIter<'_, '_> {}

impl Clone for BrandedOnesIter<'_, '_> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl fmt::Debug for BrandedOnesIter<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BrandedOnesIter")
            .field("next_word", &self.next_word)
            .field("len", &self.len)
            .finish()
    }
}

impl<'id> Iterator for BrandedOnesIter<'_, 'id> {
    type Item = BrandedIdx<'id>;

    #[inline]
    fn next(&mut self) -> Option<BrandedIdx<'id>> {
        while self.current == 0 {
            let &word = self.words.get(self.next_word)?;
            self.current = word;
            self.next_word += 1;
        }
        let tz = Cast::<u32, usize>::widen(self.current.trailing_zeros());
        self.current &= self.current - 1;
        let idx = ((self.next_word - 1) << 6) | tz;
        if idx < self.len {
            Cast::<usize, u32>::narrow(idx).ok().map(|raw| BrandedIdx(raw, PhantomData))
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let lower = Cast::<u32, usize>::widen(self.current.count_ones());
        let rem_words = self.words.len().saturating_sub(self.next_word);
        let upper = lower.saturating_add(rem_words.saturating_mul(64));
        (lower, Some(upper))
    }
}

impl FusedIterator for BrandedOnesIter<'_, '_> {}

/// Immutable bit-packed boolean column whose length is statically proven equal to `len('id)`.
///
/// [`BrandedBitCol::get`] performs **zero** runtime bounds checks.
pub struct BrandedBitCol<'a, 'id> {
    words: &'a [u64],
    len: usize,
    _brand: InvariantBrand<'id>,
}

impl Copy for BrandedBitCol<'_, '_> {}

impl Clone for BrandedBitCol<'_, '_> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl PartialEq for BrandedBitCol<'_, '_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.words == other.words
    }
}

impl Eq for BrandedBitCol<'_, '_> {}

impl fmt::Debug for BrandedBitCol<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BrandedBitCol")
            .field("len", &self.len)
            .field("ones", &self.count_ones())
            .finish()
    }
}

impl<'a, 'id> BrandedBitCol<'a, 'id> {
    /// Bit count (guaranteed equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff this bit column has zero bits.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Underlying packed `u64` words.
    #[inline(always)]
    pub const fn words(&self) -> &'a [u64] {
        self.words
    }

    /// Bounds-check-free bit lookup at `idx`.
    #[inline(always)]
    pub fn get(&self, idx: BrandedIdx<'id>) -> bool {
        let i = idx.as_usize();
        let word_idx = i >> 6;
        // SAFETY: `'id` is invariant, so `idx` and `self` share fixed length `L == self.len`.
        // `BrandedIdx<'id>` proves `i < L`, so `word_idx = i >> 6 < L.div_ceil(64) <= self.words.len()`
        // (verified once in `BrandedLen::bind_bit_col`).
        let word = unsafe { *self.words.get_unchecked(word_idx) };
        ((word >> (i & 63)) & 1) != 0
    }

    /// Counts set (`true`) bits at 64 rows per instruction via `u64::count_ones`.
    #[inline]
    pub fn count_ones(&self) -> usize {
        let mut total = 0usize;
        for &w in self.words {
            total += Cast::<u32, usize>::widen(w.count_ones());
        }
        total
    }

    /// Counts clear (`false`) bits at 64 rows per instruction.
    #[inline]
    pub fn count_zeros(&self) -> usize {
        self.len - self.count_ones()
    }

    /// Iterates over the [`BrandedIdx<'id>`] positions of all set (`true`) bits in ascending order.
    #[inline]
    pub const fn iter_ones(&self) -> BrandedOnesIter<'a, 'id> {
        BrandedOnesIter {
            words: self.words,
            next_word: 0,
            current: 0,
            len: self.len,
            _brand: PhantomData,
        }
    }
}

/// Allocator-free mutable bit-packed boolean column whose length is statically proven equal to
/// `len('id)`.
///
/// Works identically over [`UnmanagedBitCol`], [`FrameBitCol`], and [`BitCol`].
/// [`BrandedBitColMut::get`] and [`BrandedBitColMut::set`] perform **zero** runtime bounds checks.
pub struct BrandedBitColMut<'a, 'id> {
    words: &'a mut [u64],
    len: usize,
    _brand: InvariantBrand<'id>,
}

impl PartialEq for BrandedBitColMut<'_, '_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.words == other.words
    }
}

impl Eq for BrandedBitColMut<'_, '_> {}

impl fmt::Debug for BrandedBitColMut<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BrandedBitColMut")
            .field("len", &self.len)
            .field("ones", &self.count_ones())
            .finish()
    }
}

impl<'a, 'id> BrandedBitColMut<'a, 'id> {
    /// Bit count (guaranteed equal to `len('id)`).
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff this bit column has zero bits.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Underlying packed `u64` words.
    #[inline(always)]
    pub const fn words(&self) -> &[u64] {
        self.words
    }

    /// Reborrows this mutable bit column as an immutable [`BrandedBitCol`] with the exact same `'id`.
    #[inline(always)]
    pub const fn as_ref_col(&self) -> BrandedBitCol<'_, 'id> {
        BrandedBitCol { words: self.words, len: self.len, _brand: PhantomData }
    }

    /// Bounds-check-free bit lookup at `idx`.
    #[inline(always)]
    pub fn get(&self, idx: BrandedIdx<'id>) -> bool {
        let i = idx.as_usize();
        let word_idx = i >> 6;
        // SAFETY: `'id` is invariant and `BrandedBitColMut` never changes length. `BrandedIdx<'id>`
        // proves `i < self.len`, and `bind_bit_col_mut` verified
        // `self.words.len() >= self.len.div_ceil(64)`, so `word_idx < self.words.len()`.
        let word = unsafe { *self.words.get_unchecked(word_idx) };
        ((word >> (i & 63)) & 1) != 0
    }

    /// Bounds-check-free bit update at `idx`.
    #[inline(always)]
    pub fn set(&mut self, idx: BrandedIdx<'id>, val: bool) {
        let i = idx.as_usize();
        let word_idx = i >> 6;
        let mask = 1u64 << (i & 63);
        // SAFETY: `'id` proves `i < self.len`, and `bind_bit_col_mut` verified
        // `self.words.len() >= self.len.div_ceil(64)`, so `word_idx < self.words.len()`.
        let word = unsafe { self.words.get_unchecked_mut(word_idx) };
        if val {
            *word |= mask;
        } else {
            *word &= !mask;
        }
    }

    /// Counts set (`true`) bits at 64 rows per instruction via `u64::count_ones`.
    #[inline]
    pub fn count_ones(&self) -> usize {
        self.as_ref_col().count_ones()
    }

    /// Counts clear (`false`) bits at 64 rows per instruction.
    #[inline]
    pub fn count_zeros(&self) -> usize {
        self.len - self.count_ones()
    }

    /// Iterates over the [`BrandedIdx<'id>`] positions of all set (`true`) bits in ascending order.
    #[inline]
    pub const fn iter_ones(&self) -> BrandedOnesIter<'_, 'id> {
        BrandedOnesIter {
            words: self.words,
            next_word: 0,
            current: 0,
            len: self.len,
            _brand: PhantomData,
        }
    }
}

/// Enters a generative length-branded scope for `len`, returning `Err(LenOverflow)` if
/// `len > MAX_BRANDED_LEN`.
#[inline]
pub fn try_with_shared_len<R>(
    len: usize,
    f: impl for<'id> FnOnce(BrandedLen<'id>) -> R,
) -> Result<R, LenOverflow> {
    if len > MAX_BRANDED_LEN {
        return Err(LenOverflow { len, max: MAX_BRANDED_LEN });
    }
    Ok(f(BrandedLen(len, PhantomData)))
}

/// Enters a generative length-branded scope with a fresh invariant [`BrandedLen<'id>`].
///
/// Panics if `len > MAX_BRANDED_LEN` (`u32::MAX` elements); use [`try_with_shared_len`] when
/// `len` comes from untrusted input.
#[inline]
#[track_caller]
pub fn with_shared_len<R>(len: usize, f: impl for<'id> FnOnce(BrandedLen<'id>) -> R) -> R {
    match try_with_shared_len(len, f) {
        Ok(result) => result,
        Err(overflow) => panic!("{overflow}"),
    }
}

/// Enters a length-branded scope directly over any SoA table ([`UnmanagedSoa`], [`FrameSoa`], or
/// [`Soa`]), giving both [`BrandedLen<'id>`] and [`BrandedSoa<'_, 'id, S::Columns>`] with zero
/// length-mismatch checks on any column projection.
#[inline]
#[track_caller]
pub fn with_soa_branded<S: SoaView, R>(
    soa: &S,
    f: impl for<'id> FnOnce(BrandedLen<'id>, BrandedSoa<'_, 'id, S::Columns>) -> R,
) -> R {
    let (base, len_val, cap) = soa.soa_raw_parts();
    with_shared_len(len_val, |len| {
        let branded = BrandedSoa { base, len: len_val, cap, _borrow: PhantomData, _brand: PhantomData };
        f(len, branded)
    })
}

/// Enters a length-branded scope directly over any mutable SoA table ([`UnmanagedSoa`],
/// [`FrameSoa`], or [`Soa`]), giving both [`BrandedLen<'id>`] and
/// [`BrandedSoaMut<'_, 'id, S::Columns>`] with zero length-mismatch checks on any column
/// projection or simultaneous [`BrandedSoaMut::columns_mut`] borrow.
#[inline]
#[track_caller]
pub fn with_soa_branded_mut<S: SoaViewMut, R>(
    #[blaze::consumes] soa: &mut S,
    f: impl for<'id> FnOnce(BrandedLen<'id>, BrandedSoaMut<'_, 'id, S::Columns>) -> R,
) -> R {
    let (base, len_val, cap) = soa.soa_raw_parts_mut();
    with_shared_len(len_val, |len| {
        let branded =
            BrandedSoaMut { base, len: len_val, cap, _borrow: PhantomData, _brand: PhantomData };
        f(len, branded)
    })
}

/// Uniform binding adapter used by [`with_soa_cols!`] to bind immutable slices, mutable slices,
/// [`Vec`], [`FrameVec`](crate::FrameVec), [`UnmanagedVec`](crate::UnmanagedVec), arrays, [`Soa`],
/// [`BitCol`], and [`soa!`]-generated tables without recursive macro dispatch.
pub trait BindCol<'id>: Sized {
    /// The resulting branded column handle (`BrandedCol`, `BrandedColMut`, `BrandedSoa`,
    /// `BrandedSoaMut`, `BrandedBitCol`, or `BrandedBitColMut`).
    type Output;

    /// Length of this column before binding.
    fn col_len(&self) -> usize;

    /// Verifies `self.col_len() == len.len()` once and returns the branded handle.
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch>;
}

impl<'a, 'id, T> BindCol<'id> for &'a [T] {
    type Output = BrandedCol<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice(self)
    }
}

impl<'a, 'id, T> BindCol<'id> for &'a mut [T] {
    type Output = BrandedColMut<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice_mut(self)
    }
}

impl<'a, 'id, T, const N: usize> BindCol<'id> for &'a [T; N] {
    type Output = BrandedCol<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        N
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice(self.as_slice())
    }
}

impl<'a, 'id, T, const N: usize> BindCol<'id> for &'a mut [T; N] {
    type Output = BrandedColMut<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        N
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice_mut(self.as_mut_slice())
    }
}

impl<'a, 'id, T, A: Allocator> BindCol<'id> for &'a Vec<T, A> {
    type Output = BrandedCol<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        Vec::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice(self.as_slice())
    }
}

impl<'a, 'id, T, A: Allocator> BindCol<'id> for &'a mut Vec<T, A> {
    type Output = BrandedColMut<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        Vec::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice_mut(self.as_mut_slice())
    }
}

impl<'a, 'f, 'id, T, I: LenIdx> BindCol<'id> for &'a FrameVecIdx<'f, T, I> {
    type Output = BrandedCol<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameVecIdx::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice(self.as_slice())
    }
}

impl<'a, 'f, 'id, T, I: LenIdx> BindCol<'id> for &'a mut FrameVecIdx<'f, T, I> {
    type Output = BrandedColMut<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameVecIdx::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice_mut(self.as_mut_slice())
    }
}

impl<'a, 'f, 'id, T, I: LenIdx> BindCol<'id> for &'a UnmanagedVecIdx<'f, T, I> {
    type Output = BrandedCol<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedVecIdx::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice(self.as_slice())
    }
}

impl<'a, 'f, 'id, T, I: LenIdx> BindCol<'id> for &'a mut UnmanagedVecIdx<'f, T, I> {
    type Output = BrandedColMut<'a, 'id, T>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedVecIdx::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_slice_mut(self.as_mut_slice())
    }
}

impl<'a, 'id, C: Columns, A: Allocator> BindCol<'id> for &'a Soa<C, A> {
    type Output = BrandedSoa<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        Soa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa(self)
    }
}

impl<'a, 'id, C: Columns, A: Allocator> BindCol<'id> for &'a mut Soa<C, A> {
    type Output = BrandedSoaMut<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        Soa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa_mut(self)
    }
}

impl<'a, 'alloc, 'id, C: Columns> BindCol<'id> for &'a UnmanagedSoa<'alloc, C> {
    type Output = BrandedSoa<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedSoa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa(self)
    }
}

impl<'a, 'alloc, 'id, C: Columns> BindCol<'id> for &'a mut UnmanagedSoa<'alloc, C> {
    type Output = BrandedSoaMut<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedSoa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa_mut(self)
    }
}

impl<'a, 'frame, 'id, C: Columns> BindCol<'id> for &'a FrameSoa<'frame, C> {
    type Output = BrandedSoa<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameSoa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa(self)
    }
}

impl<'a, 'frame, 'id, C: Columns> BindCol<'id> for &'a mut FrameSoa<'frame, C> {
    type Output = BrandedSoaMut<'a, 'id, C>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameSoa::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_soa_mut(self)
    }
}

impl<'a, 'id, A: Allocator> BindCol<'id> for &'a BitCol<A> {
    type Output = BrandedBitCol<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        BitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col(self)
    }
}

impl<'a, 'id, A: Allocator> BindCol<'id> for &'a mut BitCol<A> {
    type Output = BrandedBitColMut<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        BitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col_mut(self)
    }
}

impl<'a, 'alloc, 'id> BindCol<'id> for &'a UnmanagedBitCol<'alloc> {
    type Output = BrandedBitCol<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedBitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col(self)
    }
}

impl<'a, 'alloc, 'id> BindCol<'id> for &'a mut UnmanagedBitCol<'alloc> {
    type Output = BrandedBitColMut<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        UnmanagedBitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col_mut(self)
    }
}

impl<'a, 'frame, 'id> BindCol<'id> for &'a FrameBitCol<'frame> {
    type Output = BrandedBitCol<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameBitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col(self)
    }
}

impl<'a, 'frame, 'id> BindCol<'id> for &'a mut FrameBitCol<'frame> {
    type Output = BrandedBitColMut<'a, 'id>;

    #[inline(always)]
    fn col_len(&self) -> usize {
        FrameBitCol::len(self)
    }

    #[inline(always)]
    fn bind_to(self, len: BrandedLen<'id>) -> Result<Self::Output, LenMismatch> {
        len.bind_bit_col_mut(self)
    }
}

/// Binds multiple parallel columns (e.g. `dom_tin`, `dom_tout`, `idom`, `rpo_num`) under **one**
/// shared-length brand so `for i in len.iter()` indexes every column with **zero** bounds checks
/// and **zero** `usize::try_from` conversions.
///
/// Returns `Result<T, LenMismatch>`: if any column's length disagrees with the shared length, the
/// body is not entered and the exact mismatch is returned.
///
/// Two forms are supported:
/// - Explicit length: `with_soa_cols!(len = n; a = &xs, mut b = &mut ys => { ... })`
/// - Inferred length (taken from the first column): `with_soa_cols!(|len| a = &xs, mut b = &mut ys => { ... })`
#[macro_export]
macro_rules! with_soa_cols {
    (
        $len:ident = $len_expr:expr;
        $( $col:pat_param = $expr:expr ),+ $(,)?
        => $body:expr
    ) => {{
        $crate::indexed_soa::with_shared_len(
            $len_expr,
            |$len| -> ::core::result::Result<_, $crate::indexed_soa::LenMismatch> {
                $(
                    let $col = $crate::indexed_soa::BindCol::bind_to($expr, $len)?;
                )+
                ::core::result::Result::Ok($body)
            },
        )
    }};
    (
        |$len:ident|
        $first_col:pat_param = $first_expr:expr
        $(, $col:pat_param = $expr:expr )* $(,)?
        => $body:expr
    ) => {{
        let __blaze_first_col = $first_expr;
        let __blaze_shared_len = $crate::indexed_soa::BindCol::col_len(&__blaze_first_col);
        $crate::indexed_soa::with_shared_len(
            __blaze_shared_len,
            |$len| -> ::core::result::Result<_, $crate::indexed_soa::LenMismatch> {
                let $first_col = $crate::indexed_soa::BindCol::bind_to(__blaze_first_col, $len)?;
                $(
                    let $col = $crate::indexed_soa::BindCol::bind_to($expr, $len)?;
                )*
                ::core::result::Result::Ok($body)
            },
        )
    }};
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Inline, Soa, Vec};

    #[test]
    fn bind_verifies_exact_lengths_and_rejects_mismatches() {
        let a = [10u32, 20, 30, 40];
        let b = [1u32, 2, 3];
        let mut c = [0u32; 5];

        with_shared_len(a.len(), |len| {
            assert_eq!(len.len(), 4);
            assert!(!len.is_empty());

            let col_a = match len.bind_slice(&a) {
                Ok(col) => col,
                Err(err) => panic!("matching slice length must bind: {err}"),
            };
            assert_eq!(col_a.len(), 4);

            assert_eq!(
                len.bind_slice(&b),
                Err(LenMismatch { expected: 4, actual: 3 })
            );
            assert_eq!(
                len.bind_slice_mut(&mut c),
                Err(LenMismatch { expected: 4, actual: 5 })
            );
        });

        // Macro form also rejects any mismatched sibling column before entering body.
        let mut body_ran = false;
        let mismatch = with_soa_cols!(
            |len|
            col_a = &a,
            col_b = &b
            => {
                body_ran = true;
                len.len()
            }
        );
        assert_eq!(mismatch, Err(LenMismatch { expected: 4, actual: 3 }));
        assert!(!body_ran);
    }

    #[test]
    fn zero_panic_full_traversal_and_mutation_with_soa_cols_macro() {
        let arena = Inline::<1024>::new();
        let mut dom_tin = Vec::with_capacity_in(6, &arena);
        let mut dom_tout = Vec::with_capacity_in(6, &arena);
        let mut idom = Vec::with_capacity_in(6, &arena);
        let mut rpo_num = Vec::with_capacity_in(6, &arena);

        for k in 0u32..6 {
            dom_tin.push(k * 10);
            dom_tout.push(100 + k);
            idom.push(0);
            rpo_num.push(k + 1);
        }

        // Explicit-length form with mixed immutable and mutable `blaze_own::Vec` columns.
        let total = with_soa_cols!(
            len = dom_tin.len();
            tin = &dom_tin,
            tout = &dom_tout,
            mut dom = &mut idom,
            rpo = &rpo_num
            => {
                let mut sum = 0u32;
                for i in len.iter() {
                    let v = tin[i] + tout[i] + rpo[i];
                    dom[i] = v;
                    sum += v;
                }
                // Reverse traversal and direct `check` / `first` / `last` access.
                let mut rev_count = 0usize;
                for i in len.iter().rev() {
                    let _ = dom[i];
                    rev_count += 1;
                }
                assert_eq!(rev_count, 6);
                assert_eq!(len.check(6), None);
                assert_eq!(len.check_usize(6), None);
                if let (Some(first), Some(last)) = (len.first(), len.last()) {
                    assert_eq!(first.raw(), 0);
                    assert_eq!(last.raw(), 5);
                    if let Some((a_mut, b_mut)) = dom.get_disjoint_mut(first, last) {
                        core::mem::swap(a_mut, b_mut);
                    }
                    assert!(dom.get_disjoint_mut(first, first).is_none());
                }
                sum
            }
        );

        // Before swap: [101, 113, 125, 137, 149, 161]; sum = 786.
        // After swapping index 0 and index 5: [161, 113, 125, 137, 149, 101].
        assert_eq!(total, Ok(786));
        assert_eq!(idom.as_slice(), &[161, 113, 125, 137, 149, 101]);
    }

    #[test]
    fn empty_length_and_range_exact_size_and_nth() {
        let empty: [u32; 0] = [];
        with_shared_len(0, |len| {
            assert!(len.is_empty());
            assert_eq!(len.first(), None);
            assert_eq!(len.last(), None);
            assert_eq!(len.check(0), None);
            assert_eq!(len.iter().len(), 0);
            assert_eq!(len.iter().next(), None);
            assert_eq!(len.iter().next_back(), None);
            assert!(len.bind_slice(&empty).is_ok());
        });

        with_shared_len(10, |len| {
            let mut it = len.iter();
            assert_eq!(it.len(), 10);
            assert_eq!(it.nth(3).map(BrandedIdx::raw), Some(3));
            assert_eq!(it.len(), 6);
            assert_eq!(it.nth_back(2).map(BrandedIdx::raw), Some(7));
            assert_eq!(it.len(), 3);
            assert_eq!(it.nth(99), None);
            assert_eq!(it.len(), 0);
        });
    }

    #[test]
    fn soa_container_branded_column_projections_require_no_per_column_checks() {
        let arena = Inline::<1024>::new();
        let mut soa: Soa<(u32, u64, u16), _> = Soa::with_capacity_in(4, &arena);
        soa.push((10, 100, 1));
        soa.push((20, 200, 2));
        soa.push((30, 300, 3));
        soa.push((40, 400, 4));

        let weighted = with_soa_branded(&soa, |len, cols| {
            let c0 = cols.col::<0>();
            let c1 = cols.col::<1>();
            let c2 = cols.col::<2>();
            let mut acc = 0u64;
            for i in len.iter() {
                acc += u64::from(c0[i]) + c1[i] + u64::from(c2[i]);
            }
            acc
        });
        assert_eq!(weighted, (10 + 20 + 30 + 40) + (100 + 200 + 300 + 400) + (1 + 2 + 3 + 4));
    }

    #[test]
    fn try_with_shared_len_rejects_overflow_on_64bit() {
        #[cfg(target_pointer_width = "64")]
        {
            let too_big = MAX_BRANDED_LEN + 1;
            let res = try_with_shared_len(too_big, |len| len.len());
            assert_eq!(res, Err(LenOverflow { len: too_big, max: MAX_BRANDED_LEN }));
        }
        let ok = try_with_shared_len(3, |len| len.len());
        assert_eq!(ok, Ok(3));
    }

    #[test]
    fn lifetime_brand_isolation_across_nested_scopes() {
        // Two nested scopes carry distinct invariant `'id` lifetimes that can each index their own
        // columns independently without interfering; cross-indexing is rejected at compile time
        // (verified by the `compile_fail` doctests on `BrandedIdx`).
        let outer = [10u32, 20, 30, 40];
        let inner = [1u32, 2];

        let pairs = with_shared_len(outer.len(), |len_outer| {
            let col_outer = match len_outer.bind_slice(&outer) {
                Ok(c) => c,
                Err(e) => panic!("{e}"),
            };
            with_shared_len(inner.len(), |len_inner| {
                let col_inner = match len_inner.bind_slice(&inner) {
                    Ok(c) => c,
                    Err(e) => panic!("{e}"),
                };
                let mut sum = 0u32;
                for i in len_outer.iter() {
                    for j in len_inner.iter() {
                        sum += col_outer[i] * col_inner[j];
                    }
                }
                sum
            })
        });
        assert_eq!(pairs, (10 + 20 + 30 + 40) * (1 + 2));
    }

    #[test]
    fn with_soa_branded_mut_supports_col_col_mut_and_simultaneous_columns_mut() {
        let arena = Inline::<1024>::new();
        let mut soa: Soa<(u32, u64, u16), _> = Soa::from_elem_in((1, 10, 100), 5, &arena);

        let total = with_soa_branded_mut(&mut soa, |len, mut cols| {
            // Single column mutation via `col_mut` and read via `col`.
            {
                let mut c0 = cols.col_mut::<0>();
                for i in len.iter() {
                    c0[i] = i.raw() + 1;
                }
            }
            assert_eq!(cols.col::<0>().as_slice(), &[1, 2, 3, 4, 5]);

            // Simultaneous disjoint mutable borrow of all columns.
            let (mut c0, mut c1, mut c2) = cols.columns_mut();
            let mut acc = 0u64;
            for i in len.iter() {
                c1[i] += u64::from(c0[i]) * 10;
                c2[i] = c2[i].wrapping_add(u16::try_from(c0[i]).unwrap_or(0));
                c0[i] *= 2;
                acc += c1[i];
            }
            acc
        });

        // c1: [20, 30, 40, 50, 60] => sum = 200
        assert_eq!(total, 200);
        assert_eq!(soa.column::<0>(), &[2, 4, 6, 8, 10]);
        assert_eq!(soa.column::<1>(), &[20, 30, 40, 50, 60]);
        assert_eq!(soa.column::<2>(), &[101, 102, 103, 104, 105]);

        // `with_soa_cols!` binds `&mut Soa` directly and `columns()` projects immutable tuples.
        let check = with_soa_cols!(
            |len|
            mut s = &mut soa
            => {
                let (c0, c1, c2) = s.columns();
                let mut sum = 0u64;
                for i in len.iter() {
                    sum += u64::from(c0[i]) + c1[i] + u64::from(c2[i]);
                }
                sum
            }
        );
        assert_eq!(check, Ok(30 + 200 + 515));
    }

    #[test]
    fn branded_bit_col_and_mut_across_word_boundaries() {
        for &n in &[0usize, 1, 63, 64, 65, 130] {
            let arena = Inline::<2048>::new();
            let mut flags = BitCol::from_elem_in(false, n, &arena);
            let mut vals = Vec::from_elem_in(0u32, n, &arena);

            let set_count = with_soa_cols!(
                |len|
                mut bits = &mut flags,
                mut vs = &mut vals
                => {
                    for i in len.iter() {
                        let is_even = (i.raw() & 1) == 0;
                        bits.set(i, is_even);
                        if bits.get(i) {
                            vs[i] = i.raw() + 1;
                        }
                    }
                    let ro = bits.as_ref_col();
                    assert_eq!(ro.count_ones(), n.div_ceil(2));
                    assert_eq!(ro.count_zeros(), n / 2);

                    let mut visited = 0usize;
                    for i in bits.iter_ones() {
                        assert_eq!(i.raw() & 1, 0);
                        assert_eq!(vs[i], i.raw() + 1);
                        visited += 1;
                    }
                    visited
                }
            );
            assert_eq!(set_count, Ok(n.div_ceil(2)));

            // Immutable `&BitCol` binding via `with_soa_cols!`.
            let read_back = with_soa_cols!(
                |len|
                bits = &flags,
                vs = &vals
                => {
                    let mut sum = 0u64;
                    for i in bits.iter_ones() {
                        assert!(bits.get(i));
                        sum += u64::from(vs[i]);
                    }
                    for i in len.iter() {
                        assert_eq!(bits.get(i), (i.raw() & 1) == 0);
                    }
                    sum
                }
            );
            let expected_sum: u64 = (0..n).filter(|i| i % 2 == 0).map(|i| (i as u64) + 1).sum();
            assert_eq!(read_back, Ok(expected_sum));
        }

        // Length mismatch rejects `&BitCol` and `&mut BitCol`.
        let arena = Inline::<256>::new();
        let mut short_bits = BitCol::from_elem_in(true, 3, &arena);
        let vals = [1u32, 2, 3, 4];
        let mismatch_ro = with_soa_cols!(|len| _v = &vals, _b = &short_bits => len.len());
        assert_eq!(mismatch_ro, Err(LenMismatch { expected: 4, actual: 3 }));
        let mismatch_rw = with_soa_cols!(|len| _v = &vals, mut _b = &mut short_bits => len.len());
        assert_eq!(mismatch_rw, Err(LenMismatch { expected: 4, actual: 3 }));
    }
}
