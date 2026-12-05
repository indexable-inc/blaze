//! Shared slice-backed CSR row iterator for [`crate::FrameLists`] and [`crate::UnmanagedLists`].

use core::iter::FusedIterator;

use crate::Int;

/// The rows of a flat CSR list (`FrameLists` or `UnmanagedLists`), in order.
pub struct Iter<'a, T> {
    items: &'a [T],
    ends: &'a [u32],
    start: usize,
}

impl<'a, T> Iter<'a, T> {
    /// The rows of `items` cut at `ends` (non-decreasing, none past `items.len()`: the
    /// invariant `next` relies on).
    #[inline]
    pub(crate) fn over(items: &'a [T], ends: &'a [u32]) -> Iter<'a, T> {
        debug_assert!(ends.last().is_none_or(|&end| end.widen_to::<usize>() <= items.len()));
        Iter { items, ends, start: 0 }
    }
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        let (&end, rest) = self.ends.split_first()?;
        self.ends = rest;
        let end_usize = end.widen_to::<usize>();
        // SAFETY: the ends are non-decreasing from `start` and none passes `items.len()`
        // (the invariant of `FrameLists::ends` / `UnmanagedLists::ends`), so the range is in
        // bounds; no check per row.
        let row = unsafe { self.items.get_unchecked(self.start..end_usize) };
        self.start = end_usize;
        Some(row)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.ends.len(), Some(self.ends.len()))
    }
}

impl<'a, T> DoubleEndedIterator for Iter<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        let (&end, rest) = self.ends.split_last()?;
        self.ends = rest;
        let start = rest.last().map_or(self.start, |prev| prev.widen_to::<usize>());
        self.items.get(start..end.widen_to::<usize>())
    }
}

impl<T> ExactSizeIterator for Iter<'_, T> {}

impl<T> FusedIterator for Iter<'_, T> {}

// SAFETY: `size_hint` is the ends left, one row each.
unsafe impl<T> core::iter::TrustedLen for Iter<'_, T> {}
