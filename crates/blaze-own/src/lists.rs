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
    /// The rows of `items` cut at non-decreasing offsets no greater than `items.len()`.
    #[inline]
    pub(crate) fn over(items: &'a [T], ends: &'a [u32]) -> Iter<'a, T> {
        debug_assert!(ends.last().map_or(true, |&end| end.widen_to::<usize>() <= items.len()));
        Iter { items, ends, start: 0 }
    }
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        let (&end, rest) = self.ends.split_first()?;
        let end_usize = end.widen_to::<usize>();
        let row = self.items.get(self.start..end_usize)
            .unwrap_or_else(|| crate::vec::out_of_bounds("Lists row", end_usize, self.items.len()));
        self.ends = rest;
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
        let start = rest.last().map_or(self.start, |prev| prev.widen_to::<usize>());
        let end = end.widen_to::<usize>();
        let row = self.items.get(start..end)
            .unwrap_or_else(|| crate::vec::out_of_bounds("Lists row", end, self.items.len()));
        self.ends = rest;
        Some(row)
    }
}

impl<T> ExactSizeIterator for Iter<'_, T> {}

impl<T> FusedIterator for Iter<'_, T> {}

// SAFETY: both directions consume exactly one end per row, including empty
// rows. Only an empty ends slice returns None, and size_hint counts the ends.
unsafe impl<T> core::iter::TrustedLen for Iter<'_, T> {}

#[cfg(test)]
#[test]
fn mixed_ends_count_empty_rows() {
    let mut rows = Iter::over(&[1, 2, 3], &[0, 2, 2, 3, 3]);
    assert_eq!(rows.len(), 5);
    assert_eq!(rows.next(), Some(&[][..]));
    assert_eq!(rows.next_back(), Some(&[][..]));
    assert_eq!(rows.next(), Some(&[1, 2][..]));
    assert_eq!(rows.next_back(), Some(&[3][..]));
    assert_eq!(rows.size_hint(), (1, Some(1)));
    assert_eq!(rows.next_back(), Some(&[][..]));
    assert_eq!(rows.len(), 0);
    assert_eq!(rows.next(), None);
    assert_eq!(rows.next_back(), None);
}
