//! Sorted-slice helpers and iterators for [`crate::cap::FlatMap`].
//! [`crate::cap::FlatSet`] also reports [`NotSorted`] for invalid input.

use core::{
    borrow::Borrow,
    fmt,
    ops::{Bound, RangeBounds},
    slice,
};

/// Entries given to `from_sorted` that were not strictly increasing by key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotSorted {
    /// The first index whose key is not greater than the one before.
    pub at: usize,
}

impl fmt::Display for NotSorted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the key at {} is not greater than the key before it", self.at)
    }
}

impl core::error::Error for NotSorted {}

/// Where `key` is among `entries` (strictly increasing by key), or where it would go.
#[inline]
pub(crate) fn search<K: Borrow<Q>, Q: Ord + ?Sized, V>(entries: &[(K, V)], key: &Q) -> Result<usize, usize> {
    entries.binary_search_by(|(k, _)| k.borrow().cmp(key))
}

/// The indices of `entries` (strictly increasing by key) whose keys are in `range`: two
/// searches. Empty, never inverted, for a range that ends before it starts.
pub(crate) fn range_of<K: Borrow<Q>, Q: Ord + ?Sized, V, R: RangeBounds<Q>>(
    entries: &[(K, V)],
    range: R,
) -> core::ops::Range<usize> {
    let start = match range.start_bound() {
        Bound::Included(q) => entries.partition_point(|(k, _)| k.borrow() < q),
        Bound::Excluded(q) => entries.partition_point(|(k, _)| k.borrow() <= q),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(q) => entries.partition_point(|(k, _)| k.borrow() <= q),
        Bound::Excluded(q) => entries.partition_point(|(k, _)| k.borrow() < q),
        Bound::Unbounded => entries.len(),
    };
    start..end.max(start)
}

/// The first index of `entries` whose key is not greater than the one before it: what makes
/// them not strictly increasing.
pub(crate) fn first_unsorted<K: Ord, V>(entries: &[(K, V)]) -> Option<NotSorted> {
    entries.iter().zip(entries.iter().skip(1)).position(|(a, b)| a.0 >= b.0).map(|at| NotSorted { at: at + 1 })
}

/// A sorted map's entries by reference, in key order.
#[derive(Clone)]
pub struct Iter<'a, K, V> {
    entries: slice::Iter<'a, (K, V)>,
}

impl<'a, K, V> Iter<'a, K, V> {
    #[inline]
    pub(crate) fn over(entries: &'a [(K, V)]) -> Iter<'a, K, V> {
        Iter { entries: entries.iter() }
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<(&'a K, &'a V)> {
        self.entries.next().map(|(k, v)| (k, v))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.entries.size_hint()
    }
}

impl<K, V> DoubleEndedIterator for Iter<'_, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.entries.next_back().map(|(k, v)| (k, v))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}

/// A sorted map's entries, values mutable, in key order. Keys stay shared: changing one could
/// break the order.
pub struct IterMut<'a, K, V> {
    entries: slice::IterMut<'a, (K, V)>,
}

impl<'a, K, V> IterMut<'a, K, V> {
    #[inline]
    pub(crate) fn over(entries: &'a mut [(K, V)]) -> IterMut<'a, K, V> {
        IterMut { entries: entries.iter_mut() }
    }
}

impl<'a, K, V> Iterator for IterMut<'a, K, V> {
    type Item = (&'a K, &'a mut V);

    fn next(&mut self) -> Option<(&'a K, &'a mut V)> {
        self.entries.next().map(|(k, v)| (&*k, v))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.entries.size_hint()
    }
}

impl<K, V> DoubleEndedIterator for IterMut<'_, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.entries.next_back().map(|(k, v)| (&*k, v))
    }
}

impl<K, V> ExactSizeIterator for IterMut<'_, K, V> {}
