//! Bounds-checked slice operations.
#![forbid(unsafe_code)]

use core::fmt;

/// A slice copy requires exactly as many elements as the destination holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LenMismatch {
    /// Destination length in elements.
    pub expected: usize,
    /// Source length in elements.
    pub actual: usize,
}

impl fmt::Display for LenMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "slice copy expected {} elements, got {}", self.expected, self.actual)
    }
}

impl core::error::Error for LenMismatch {}

/// Fallible splits, copies and half-open ranges.
pub trait SliceSafeExt<T> {
    /// Split at any boundary, including zero and the slice length.
    fn try_split(&self, mid: usize) -> Option<(&[T], &[T])>;

    /// Borrow both disjoint halves if `mid` is in bounds.
    fn try_split_mut(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])>;

    /// Copy all elements or leave the destination unchanged on a length mismatch.
    fn try_copy_from(&mut self, src: &[T]) -> Result<(), LenMismatch>
    where
        T: Copy;

    /// Borrow `start..end` if ordered and in bounds.
    fn try_subslice(&self, start: usize, end: usize) -> Option<&[T]>;

    /// Mutably borrow `start..end` if ordered and in bounds.
    fn try_subslice_mut(&mut self, start: usize, end: usize) -> Option<&mut [T]>;
}

impl<T> SliceSafeExt<T> for [T] {
    fn try_split(&self, mid: usize) -> Option<(&[T], &[T])> {
        if mid <= self.len() {
            Some(self.split_at(mid))
        } else {
            None
        }
    }

    fn try_split_mut(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])> {
        if mid <= self.len() {
            Some(self.split_at_mut(mid))
        } else {
            None
        }
    }

    fn try_copy_from(&mut self, src: &[T]) -> Result<(), LenMismatch>
    where
        T: Copy,
    {
        if self.len() != src.len() {
            return Err(LenMismatch { expected: self.len(), actual: src.len() });
        }
        self.copy_from_slice(src);
        Ok(())
    }

    fn try_subslice(&self, start: usize, end: usize) -> Option<&[T]> {
        if start <= end {
            self.get(start..end)
        } else {
            None
        }
    }

    fn try_subslice_mut(&mut self, start: usize, end: usize) -> Option<&mut [T]> {
        if start <= end {
            self.get_mut(start..end)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{LenMismatch, SliceSafeExt};

    #[test]
    fn splits_accept_both_edges_and_reject_past_end() {
        let mut bytes = *b"abc";
        for mid in 0..=bytes.len() {
            let (left, right) = b"abc".split_at(mid);
            assert_eq!(bytes.try_split(mid), Some((left, right)));
            let (a, b) = bytes.try_split_mut(mid).expect("in bounds");
            assert_eq!(a, left);
            assert_eq!(b, right);
        }
        for mid in [4, usize::MAX] {
            assert!(bytes.try_split(mid).is_none());
            assert!(bytes.try_split_mut(mid).is_none());
        }
    }

    #[test]
    fn copy_requires_exact_length_before_writing() {
        let mut bytes = *b"abc";
        for src in [&b"xy"[..], &b"wxyz"[..]] {
            let mismatch = LenMismatch { expected: 3, actual: src.len() };
            assert_eq!(bytes.try_copy_from(src), Err(mismatch));
            assert_eq!(&bytes, b"abc");
        }
        assert_eq!(bytes.try_copy_from(b"xyz"), Ok(()));
        assert_eq!(&bytes, b"xyz");
    }

    #[test]
    fn subslices_check_order_and_bounds_before_mutation() {
        let mut bytes = *b"abc";
        for (start, end) in [(2, 1), (0, 4), (usize::MAX, usize::MAX)] {
            assert!(bytes.try_subslice(start, end).is_none());
            assert!(bytes.try_subslice_mut(start, end).is_none());
        }
        assert_eq!(bytes.try_subslice(3, 3), Some(&b""[..]));
        assert_eq!(bytes.try_subslice(1, 3), Some(&b"bc"[..]));
        let tail = bytes.try_subslice_mut(1, 3).expect("valid suffix");
        assert_eq!(tail.try_copy_from(b"xy"), Ok(()));
        assert_eq!(&bytes, b"axy");
    }
}
