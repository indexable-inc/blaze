//! Branded, linear, zero-stored-allocator flat CSR ragged lists: [`UnmanagedLists<'id, T>`].
//!
//! Replaces `Vec<Vec<T>>` with two flat arrays (`items: UnmanagedVecIdx<'id, T, u32>` +
//! `ends: UnmanagedVecIdx<'id, u32, u32>`, **32 bytes total**, zero stored allocator, `NonNull` niche
//! preserved). Shares [`crate::lists::Iter`] with [`crate::cap::Lists`].
//!
//! Zero `unsafe` code; all allocation lives inside [`UnmanagedVecIdx`].

use core::{alloc::Allocator, fmt, mem::DropGuard};

use crate::{
    blaze_int::idx,
    brand::{BrandedAlloc, DropWith, LinearGuard},
    error::{AllocFailure, fail_in},
    indexed_vec::UnmanagedVecIdx,
    lists::Iter,
    vec::out_of_bounds,
};

const LISTS_WHAT: &str = "UnmanagedLists items (row ends are u32: at most u32::MAX items)";

#[inline]
fn end_of(len: usize, additional: usize) -> Result<u32, AllocFailure> {
    let overflow = || AllocFailure::CapacityOverflow { what: LISTS_WHAT, len, additional };
    let end = len.checked_add(additional).ok_or_else(overflow)?;
    u32::try_from(end).map_err(|_| overflow())
}

/// Branded, linear, zero-stored-allocator ragged lists (**32 bytes**, `Option<Self>` = **32 bytes**).
///
/// Stores every item end to end in `items` and each row's exclusive `u32` end offset in `ends`
/// (4 bytes per row). Consume via [`UnmanagedLists::free`] or [`DropWith::drop_with`] with the
/// matching `&BrandedAlloc<'id, A>`.
///
/// # Invariants
///
/// - `ends` is non-decreasing. Appends roll back uncommitted items on error or unwind,
///   so the last end (or zero for an empty list) equals the item count.
#[blaze::linear]
pub struct UnmanagedLists<'id, T> {
    items: UnmanagedVecIdx<'id, T, u32>,
    ends: UnmanagedVecIdx<'id, u32, u32>,
}

impl<'id, T> UnmanagedLists<'id, T> {
    /// Creates an empty `UnmanagedLists` with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { items: UnmanagedVecIdx::new(), ends: UnmanagedVecIdx::new() }
    }

    /// Creates an empty `UnmanagedLists` with room for `rows` rows and `items` total elements.
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        rows: usize,
        items: usize,
    ) -> Result<Self, AllocFailure> {
        let items_vec = UnmanagedVecIdx::<T, u32>::try_with_capacity_in(alloc, items)?;
        let items_guard = LinearGuard::new(items_vec, |v| v.free(alloc));
        let ends = UnmanagedVecIdx::<u32, u32>::try_with_capacity_in(alloc, rows)?;
        Ok(Self { items: LinearGuard::dismiss(items_guard), ends })
    }

    /// [`UnmanagedLists::try_with_capacity_in`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        rows: usize,
        items: usize,
    ) -> Self {
        match Self::try_with_capacity_in(alloc, rows, items) {
            Ok(lists) => lists,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Number of rows (lists).
    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    /// Returns `true` iff there are zero rows.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Total number of elements across all rows.
    #[inline]
    pub fn items_len(&self) -> usize {
        self.items.len()
    }

    /// All elements concatenated in row order.
    #[inline]
    pub fn items(&self) -> &[T] {
        self.items.as_slice()
    }

    /// Mutable view of all elements concatenated in row order (row boundaries stay fixed).
    #[inline]
    pub fn items_mut(#[blaze::consumes] &mut self) -> &mut [T] {
        self.items.as_mut_slice()
    }

    /// Exclusive `u32` end offsets of each row inside [`UnmanagedLists::items`].
    #[inline]
    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    #[inline]
    fn start(&self, row: usize) -> usize {
        self.ends.get(..row).and_then(|ends| ends.last()).map_or(0, |&end| idx(end))
    }

    /// Row `row`'s elements, or `None` if `row >= self.len()`.
    #[inline]
    pub fn get(&self, row: usize) -> Option<&[T]> {
        let end = idx(*self.ends.get(row)?);
        self.items.as_slice().get(self.start(row)..end)
    }

    /// Mutable view of row `row`'s elements, or `None` if `row >= self.len()`.
    #[inline]
    pub fn get_mut(#[blaze::consumes] &mut self, row: usize) -> Option<&mut [T]> {
        let end = idx(*self.ends.get(row)?);
        let start = self.start(row);
        self.items.as_mut_slice().get_mut(start..end)
    }

    /// Row `row`'s elements.
    ///
    /// # Panics
    ///
    /// Panics if `row >= self.len()`.
    #[track_caller]
    #[inline]
    pub fn row(&self, row: usize) -> &[T] {
        match self.get(row) {
            Some(items) => items,
            None => out_of_bounds("UnmanagedLists::row", row, self.len()),
        }
    }

    /// Mutable view of row `row`'s elements.
    ///
    /// # Panics
    ///
    /// Panics if `row >= self.len()`.
    #[track_caller]
    #[inline]
    pub fn row_mut(#[blaze::consumes] &mut self, row: usize) -> &mut [T] {
        let len = self.len();
        match self.get_mut(row) {
            Some(items) => items,
            None => out_of_bounds("UnmanagedLists::row_mut", row, len),
        }
    }

    /// Appends a row cloned from `slice`, returning its row index; leaves `self` unchanged on
    /// allocation failure, `u32` end overflow or a panic during cloning.
    pub fn try_push_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        slice: &[T],
    ) -> Result<usize, AllocFailure>
    where
        T: Clone,
    {
        let start = self.items.len();
        let end = end_of(start, slice.len())?;
        self.ends.try_reserve(alloc, 1)?;
        // The vector commits each successful clone. Roll back the whole row on unwind.
        let mut cut = DropGuard::new(&mut self.items, |items| items.truncate(start));
        cut.try_extend_from_slice(alloc, slice)?;
        let row = self.ends.len();
        self.ends.try_push(alloc, end).map_err(|refused| refused.why)?;
        let _ = DropGuard::dismiss(cut);
        Ok(row)
    }

    /// [`UnmanagedLists::try_push_slice`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn push_slice<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, slice: &[T]) -> usize
    where
        T: Clone,
    {
        match self.try_push_slice(alloc, slice) {
            Ok(row) => row,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Appends a row from `items`, returning its row index. On allocation/overflow failure or an
    /// iterator panic, already-pushed items of the incomplete row are truncated and dropped,
    /// leaving `self` unchanged.
    pub fn try_push_row<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        items: impl IntoIterator<Item = T>,
    ) -> Result<usize, AllocFailure> {
        self.ends.try_reserve(alloc, 1)?;
        let iter = items.into_iter();
        let (lower, _) = iter.size_hint();
        let start = self.items.len();
        end_of(start, lower)?;
        if lower > 0 {
            self.items.try_reserve(alloc, lower)?;
        }
        let max_items = idx(u32::MAX);
        let mut cut = DropGuard::new(&mut self.items, |items| items.truncate(start));
        for item in iter {
            if cut.len() >= max_items {
                return Err(AllocFailure::CapacityOverflow {
                    what: LISTS_WHAT,
                    len: start,
                    additional: cut.len().saturating_sub(start).saturating_add(1),
                });
            }
            if let Err(refused) = cut.try_push(alloc, item) {
                return Err(refused.why);
            }
        }
        let end = end_of(cut.len(), 0)?;
        let row = self.ends.len();
        self.ends.try_push(alloc, end).map_err(|refused| refused.why)?;
        let _ = DropGuard::dismiss(cut);
        Ok(row)
    }

    /// [`UnmanagedLists::try_push_row`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn push_row<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        items: impl IntoIterator<Item = T>,
    ) -> usize {
        match self.try_push_row(alloc, items) {
            Ok(row) => row,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Removes the last row and drops its elements; returns `false` if empty.
    pub fn pop_row(&mut self) -> bool {
        if self.ends.pop().is_none() {
            return false;
        }
        let start = self.ends.last().map_or(0, |&end| idx(end));
        self.items.truncate(start);
        true
    }

    /// Clears all rows and drops their elements while retaining allocated buffers.
    pub fn clear(&mut self) {
        // A panicking item destructor must leave no rows pointing into the cleared buffer.
        self.ends.clear();
        self.items.clear();
    }

    /// Iterates over all rows as `&[T]` slices in push order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, T> {
        Iter::over(self.items(), self.ends.as_slice())
    }

    /// Consumes the lists, dropping all elements and freeing both backing buffers in `alloc`
    /// (panic-safe: `ends` is still freed even if an element's `Drop` unwinds).
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { items, ends } = self;
        let _guard = LinearGuard::new(ends, |e| e.free(alloc));
        items.free(alloc);
    }
}

impl<'a, 'id, T, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for UnmanagedLists<'id, T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<'a, T> IntoIterator for &'a UnmanagedLists<'_, T> {
    type Item = &'a [T];
    type IntoIter = Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

impl<T: fmt::Debug> fmt::Debug for UnmanagedLists<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T: PartialEq> PartialEq<UnmanagedLists<'_, T>> for UnmanagedLists<'_, T> {
    #[inline]
    fn eq(&self, other: &UnmanagedLists<'_, T>) -> bool {
        self.ends.as_slice() == other.ends.as_slice() && self.items() == other.items()
    }
}

impl<T: Eq> Eq for UnmanagedLists<'_, T> {}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<UnmanagedLists<'_, u64>>() == 32);
    assert!(core::mem::size_of::<Option<UnmanagedLists<'_, u64>>>() == 32);
};
