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
/// (4 bytes per row). Consume via [`UnmanagedLists::free`], [`UnmanagedLists::free_elements_with`],
/// or [`DropWith::drop_with`] with the matching `&BrandedAlloc<'id, A>`.
///
/// # Invariants
///
/// - `ends` is non-decreasing. Only the prefix through the last end is committed, even
///   if the caller forgets an open row.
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
        self.start(self.len())
    }

    /// All elements concatenated in row order.
    #[inline]
    pub fn items(&self) -> &[T] {
        let len = self.items_len();
        self.items.as_slice().get(..len)
            .unwrap_or_else(|| out_of_bounds("UnmanagedLists::items", len, self.items.len()))
    }

    /// Mutable view of all elements concatenated in row order (row boundaries stay fixed).
    #[inline]
    pub fn items_mut(#[blaze::consumes] &mut self) -> &mut [T] {
        let len = self.items_len();
        let total = self.items.len();
        self.items.as_mut_slice().get_mut(..len)
            .unwrap_or_else(|| out_of_bounds("UnmanagedLists::items_mut", len, total))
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

    fn discard_unfinished_row(&mut self) {
        let len = self.items_len();
        self.items.truncate(len);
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
        self.discard_unfinished_row();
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
        self.discard_unfinished_row();
        self.ends.try_reserve(alloc, 1)?;
        let iter = items.into_iter();
        let (lower, _) = iter.size_hint();
        let start = self.items.len();
        let _ = end_of(start, lower)?;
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

    /// Opens a row at the end, filled via [`UnmanagedOpenRow::push`] and closed on drop (or
    /// [`UnmanagedOpenRow::finish`]). Reserves room for the row's end up front so closing cannot
    /// fail; also works for nested `#[blaze::linear]` element types without passing them through
    /// `IntoIterator`.
    pub fn try_open_row<'a, A: Allocator>(
        #[blaze::consumes] &'a mut self,
        alloc: &'a BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedOpenRow<'a, 'id, T, A>, AllocFailure> {
        self.discard_unfinished_row();
        self.ends.try_reserve(alloc, 1)?;
        Ok(UnmanagedOpenRow { lists: self, alloc })
    }

    /// [`UnmanagedLists::try_open_row`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn open_row<'a, A: Allocator>(
        #[blaze::consumes] &'a mut self,
        alloc: &'a BrandedAlloc<'id, A>,
    ) -> UnmanagedOpenRow<'a, 'id, T, A> {
        match self.try_open_row(alloc) {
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

    /// Tears down every nested linear/unmanaged element via `f(elem, alloc)` and clears all rows,
    /// keeping the backing buffers allocated for reuse.
    pub fn clear_elements_with<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        f: impl FnMut(T, &BrandedAlloc<'id, A>),
    ) {
        self.ends.clear();
        self.items.clear_elements_with(alloc, f);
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

    /// Consumes the lists, tearing down every nested linear/unmanaged element via
    /// [`DropWith::drop_with`] and freeing both backing buffers in `alloc` (panic-safe).
    #[blaze::consumes]
    pub fn free_elements_with<'a, A: Allocator>(self, alloc: &'a BrandedAlloc<'id, A>)
    where
        T: DropWith<&'a BrandedAlloc<'id, A>>,
    {
        let Self { items, ends } = self;
        let _guard = LinearGuard::new(ends, |e| e.free(alloc));
        items.free_elements_with(alloc);
    }
}

/// A row being filled at the end of an [`UnmanagedLists`]; closed (its end recorded) on drop or
/// [`UnmanagedOpenRow::finish`].
pub struct UnmanagedOpenRow<'a, 'id, T, A: Allocator> {
    lists: &'a mut UnmanagedLists<'id, T>,
    alloc: &'a BrandedAlloc<'id, A>,
}

impl<'a, 'id, T, A: Allocator> UnmanagedOpenRow<'a, 'id, T, A> {
    /// The index this row will have once closed.
    #[inline]
    pub fn index(&self) -> usize {
        self.lists.ends.len()
    }

    /// Elements pushed into this open row so far.
    #[inline]
    pub fn items(&self) -> &[T] {
        let start = self.lists.items_len();
        self.lists.items.as_slice().get(start..)
            .unwrap_or_else(|| out_of_bounds("UnmanagedOpenRow::items", start, self.lists.items.len()))
    }

    /// Appends one element to the open row, returning the element on allocation/overflow failure.
    pub fn try_push(
        #[blaze::consumes] &mut self,
        #[blaze::consumes] item: T,
    ) -> Result<(), crate::Refused<T>> {
        if let Err(why) = end_of(self.lists.items.len(), 1) {
            return Err(crate::Refused { value: item, why });
        }
        self.lists.items.try_push(self.alloc, item)
    }

    /// Appends one element to the open row, panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn push(#[blaze::consumes] &mut self, #[blaze::consumes] item: T) {
        if let Err(failure) = end_of(self.lists.items.len(), 1) {
            fail_in(failure, self.alloc.alloc());
        }
        self.lists.items.push(self.alloc, item);
    }

    /// Closes the row and returns its row index.
    #[inline]
    pub fn finish(#[blaze::consumes] self) -> usize {
        let row = self.index();
        drop(self);
        row
    }
}

impl<T, A: Allocator> Drop for UnmanagedOpenRow<'_, '_, T, A> {
    fn drop(&mut self) {
        // The item vector uses a u32 length and opening the row reserved one end.
        let end = end_of(self.lists.items.len(), 0).unwrap_or_else(|failure| fail_in(failure, self.alloc.alloc()));
        self.lists.ends.push(self.alloc, end);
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
