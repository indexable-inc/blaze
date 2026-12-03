//! Exact-length lockstep slice iterators (`bstd::iter`):
//!
//! - [`try_zip_exact`] / [`zip_exact`] -> [`ZipExact`] over `(&'a [A], &'b [B])`
//! - [`try_zip_exact_mut`] / [`zip_exact_mut`] -> [`ZipExactMut`] over `(&'a mut [A], &'b mut [B])`
//! - [`try_zip_exact_mut_left`] / [`zip_exact_mut_left`] -> [`ZipExactMutLeft`] over
//!   `(&'a mut [A], &'b [B])`
//! - [`LengthMismatch`] typed error naming both `left` and `right` lengths
//!
//! Unlike `core::iter::Iterator::zip` (which silently truncates to `min(a.len(), b.len())`) and
//! unlike manual indexed loops (`for i in 0..a.len() { .. a[i] .. b[i] .. }`, which pay
//! per-element bounds checks and inhibit auto-vectorization), every constructor here checks
//! `left.len() == right.len()` **once upfront** and then advances both slices in lockstep via
//! `split_first` / `split_last` with zero `unsafe`, zero heap allocation, and zero per-element
//! bounds checks.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;
use core::iter::FusedIterator;

/// Typed error returned by [`try_zip_exact`], [`try_zip_exact_mut`], and
/// [`try_zip_exact_mut_left`] when the two slices do not have the same length.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LengthMismatch {
    /// Length of the left slice.
    pub left: usize,
    /// Length of the right slice.
    pub right: usize,
}

impl fmt::Display for LengthMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "slice length mismatch in zip_exact: left has {} elements, right has {} elements",
            self.left, self.right
        )
    }
}

impl core::error::Error for LengthMismatch {}

// ---------------------------------------------------------------------------
// ZipExact (&'a [A], &'b [B])
// ---------------------------------------------------------------------------

/// Lockstep iterator over two equal-length shared slices (`(&'a A, &'b B)`).
///
/// Constructed via [`try_zip_exact`] or [`zip_exact`], which check `left.len() == right.len()`
/// once upfront so iteration never truncates silently and never performs per-element bounds
/// checks.
#[derive(Debug)]
pub struct ZipExact<'a, 'b, A, B> {
    left: &'a [A],
    right: &'b [B],
}

impl<A, B> Clone for ZipExact<'_, '_, A, B> {
    #[inline]
    fn clone(&self) -> Self {
        Self { left: self.left, right: self.right }
    }
}

impl<'a, 'b, A, B> ZipExact<'a, 'b, A, B> {
    /// Returns the remaining unyielded slices.
    #[inline]
    #[must_use]
    pub const fn as_slices(&self) -> (&'a [A], &'b [B]) {
        (self.left, self.right)
    }

    /// Returns the exact number of remaining element pairs.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.left.len()
    }

    /// Returns `true` when no element pairs remain.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.left.is_empty()
    }
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExact`] iterator,
/// or `Err(LengthMismatch { left, right })` if their lengths differ.
#[inline]
pub const fn try_zip_exact<'a, 'b, A, B>(
    left: &'a [A],
    right: &'b [B],
) -> Result<ZipExact<'a, 'b, A, B>, LengthMismatch> {
    if left.len() != right.len() {
        return Err(LengthMismatch { left: left.len(), right: right.len() });
    }
    Ok(ZipExact { left, right })
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExact`] iterator.
///
/// # Panics
///
/// Panics loudly naming both `left` and `right` lengths if `left.len() != right.len()`.
#[inline]
#[track_caller]
#[must_use]
pub fn zip_exact<'a, 'b, A, B>(left: &'a [A], right: &'b [B]) -> ZipExact<'a, 'b, A, B> {
    match try_zip_exact(left, right) {
        Ok(iter) => iter,
        Err(err) => panic!("{err}"),
    }
}

impl<'a, 'b, A, B> Iterator for ZipExact<'a, 'b, A, B> {
    type Item = (&'a A, &'b B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let (a, left_rest) = self.left.split_first()?;
        let (b, right_rest) = self.right.split_first()?;
        self.left = left_rest;
        self.right = right_rest;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.left.len();
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.left.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let Some((_, left_tail)) = self.left.split_at_checked(n) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        let Some((_, right_tail)) = self.right.split_at_checked(n) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        self.left = left_tail;
        self.right = right_tail;
        self.next()
    }

    #[inline]
    fn fold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> DoubleEndedIterator for ZipExact<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        let (a, left_init) = self.left.split_last()?;
        let (b, right_init) = self.right.split_last()?;
        self.left = left_init;
        self.right = right_init;
        Some((a, b))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let Some(keep) = self.left.len().checked_sub(n) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        let Some((left_head, _)) = self.left.split_at_checked(keep) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        let Some((right_head, _)) = self.right.split_at_checked(keep) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        self.left = left_head;
        self.right = right_head;
        self.next_back()
    }

    #[inline]
    fn rfold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next_back() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> ExactSizeIterator for ZipExact<'_, '_, A, B> {
    #[inline]
    fn len(&self) -> usize {
        self.left.len()
    }
}

impl<A, B> FusedIterator for ZipExact<'_, '_, A, B> {}

// ---------------------------------------------------------------------------
// ZipExactMut (&'a mut [A], &'b mut [B])
// ---------------------------------------------------------------------------

/// Lockstep mutable iterator over two equal-length exclusive slices (`(&'a mut A, &'b mut B)`).
///
/// Constructed via [`try_zip_exact_mut`] or [`zip_exact_mut`], checking `left.len() == right.len()`
/// once upfront with zero `unsafe` and zero per-element bounds checks.
#[derive(Debug)]
pub struct ZipExactMut<'a, 'b, A, B> {
    left: &'a mut [A],
    right: &'b mut [B],
}

impl<A, B> ZipExactMut<'_, '_, A, B> {
    /// Borrows the remaining unyielded slices immutably.
    #[inline]
    #[must_use]
    pub const fn as_slices(&self) -> (&[A], &[B]) {
        (self.left, self.right)
    }

    /// Returns the exact number of remaining element pairs.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.left.len()
    }

    /// Returns `true` when no element pairs remain.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.left.is_empty()
    }
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExactMut`]
/// iterator, or `Err(LengthMismatch { left, right })` if their lengths differ.
#[inline]
pub fn try_zip_exact_mut<'a, 'b, A, B>(
    left: &'a mut [A],
    right: &'b mut [B],
) -> Result<ZipExactMut<'a, 'b, A, B>, LengthMismatch> {
    if left.len() != right.len() {
        return Err(LengthMismatch { left: left.len(), right: right.len() });
    }
    Ok(ZipExactMut { left, right })
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExactMut`]
/// iterator.
///
/// # Panics
///
/// Panics loudly naming both `left` and `right` lengths if `left.len() != right.len()`.
#[inline]
#[track_caller]
#[must_use]
pub fn zip_exact_mut<'a, 'b, A, B>(
    left: &'a mut [A],
    right: &'b mut [B],
) -> ZipExactMut<'a, 'b, A, B> {
    match try_zip_exact_mut(left, right) {
        Ok(iter) => iter,
        Err(err) => panic!("{err}"),
    }
}

impl<'a, 'b, A, B> Iterator for ZipExactMut<'a, 'b, A, B> {
    type Item = (&'a mut A, &'b mut B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left_rest) = left.split_first_mut()?;
        let (b, right_rest) = right.split_first_mut()?;
        self.left = left_rest;
        self.right = right_rest;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.left.len();
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.left.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (_, left_tail) = left.split_at_mut_checked(n)?;
        let (_, right_tail) = right.split_at_mut_checked(n)?;
        self.left = left_tail;
        self.right = right_tail;
        self.next()
    }

    #[inline]
    fn fold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> DoubleEndedIterator for ZipExactMut<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left_init) = left.split_last_mut()?;
        let (b, right_init) = right.split_last_mut()?;
        self.left = left_init;
        self.right = right_init;
        Some((a, b))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let keep = left.len().checked_sub(n)?;
        let (left_head, _) = left.split_at_mut_checked(keep)?;
        let (right_head, _) = right.split_at_mut_checked(keep)?;
        self.left = left_head;
        self.right = right_head;
        self.next_back()
    }

    #[inline]
    fn rfold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next_back() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> ExactSizeIterator for ZipExactMut<'_, '_, A, B> {
    #[inline]
    fn len(&self) -> usize {
        self.left.len()
    }
}

impl<A, B> FusedIterator for ZipExactMut<'_, '_, A, B> {}

// ---------------------------------------------------------------------------
// ZipExactMutLeft (&'a mut [A], &'b [B])
// ---------------------------------------------------------------------------

/// Lockstep iterator over an exclusive destination slice and a shared source slice
/// (`(&'a mut A, &'b B)`), replacing `for i in 0..dst.len() { dst[i] = f(src[i]); }`.
///
/// Constructed via [`try_zip_exact_mut_left`] or [`zip_exact_mut_left`], checking
/// `left.len() == right.len()` once upfront with zero `unsafe` and zero per-element bounds checks.
#[derive(Debug)]
pub struct ZipExactMutLeft<'a, 'b, A, B> {
    left: &'a mut [A],
    right: &'b [B],
}

impl<A, B> ZipExactMutLeft<'_, '_, A, B> {
    /// Borrows the remaining unyielded slices immutably.
    #[inline]
    #[must_use]
    pub const fn as_slices(&self) -> (&[A], &[B]) {
        (self.left, self.right)
    }

    /// Returns the exact number of remaining element pairs.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.left.len()
    }

    /// Returns `true` when no element pairs remain.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.left.is_empty()
    }
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExactMutLeft`]
/// iterator, or `Err(LengthMismatch { left, right })` if their lengths differ.
#[inline]
pub fn try_zip_exact_mut_left<'a, 'b, A, B>(
    left: &'a mut [A],
    right: &'b [B],
) -> Result<ZipExactMutLeft<'a, 'b, A, B>, LengthMismatch> {
    if left.len() != right.len() {
        return Err(LengthMismatch { left: left.len(), right: right.len() });
    }
    Ok(ZipExactMutLeft { left, right })
}

/// Verifies `left.len() == right.len()` once upfront and returns a lockstep [`ZipExactMutLeft`]
/// iterator.
///
/// # Panics
///
/// Panics loudly naming both `left` and `right` lengths if `left.len() != right.len()`.
#[inline]
#[track_caller]
#[must_use]
pub fn zip_exact_mut_left<'a, 'b, A, B>(
    left: &'a mut [A],
    right: &'b [B],
) -> ZipExactMutLeft<'a, 'b, A, B> {
    match try_zip_exact_mut_left(left, right) {
        Ok(iter) => iter,
        Err(err) => panic!("{err}"),
    }
}

impl<'a, 'b, A, B> Iterator for ZipExactMutLeft<'a, 'b, A, B> {
    type Item = (&'a mut A, &'b B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left_rest) = left.split_first_mut()?;
        let (b, right_rest) = right.split_first()?;
        self.left = left_rest;
        self.right = right_rest;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.left.len();
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.left.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (_, left_tail) = left.split_at_mut_checked(n)?;
        let (_, right_tail) = right.split_at_checked(n)?;
        self.left = left_tail;
        self.right = right_tail;
        self.next()
    }

    #[inline]
    fn fold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> DoubleEndedIterator for ZipExactMutLeft<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left_init) = left.split_last_mut()?;
        let (b, right_init) = right.split_last()?;
        self.left = left_init;
        self.right = right_init;
        Some((a, b))
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let keep = left.len().checked_sub(n)?;
        let (left_head, _) = left.split_at_mut_checked(keep)?;
        let (right_head, _) = right.split_at_checked(keep)?;
        self.left = left_head;
        self.right = right_head;
        self.next_back()
    }

    #[inline]
    fn rfold<Acc, F>(mut self, mut init: Acc, mut f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        while let Some(pair) = self.next_back() {
            init = f(init, pair);
        }
        init
    }
}

impl<A, B> ExactSizeIterator for ZipExactMutLeft<'_, '_, A, B> {
    #[inline]
    fn len(&self) -> usize {
        self.left.len()
    }
}

impl<A, B> FusedIterator for ZipExactMutLeft<'_, '_, A, B> {}

#[cfg(test)]
mod tests {
    use super::{
        LengthMismatch, try_zip_exact, try_zip_exact_mut, try_zip_exact_mut_left, zip_exact,
        zip_exact_mut, zip_exact_mut_left,
    };

    #[test]
    fn zip_exact_equal_lengths_forward_exact_size_and_fused() {
        let a = [10u32, 20, 30, 40];
        let b = [b'a', b'b', b'c', b'd'];

        let mut it = try_zip_exact(&a, &b).expect("equal lengths succeed");
        assert_eq!(ExactSizeIterator::len(&it), 4);
        assert_eq!(it.size_hint(), (4, Some(4)));
        assert!(!it.is_empty());

        assert_eq!(it.next(), Some((&10, &b'a')));
        assert_eq!(ExactSizeIterator::len(&it), 3);
        assert_eq!(it.as_slices(), (&a[1..], &b[1..]));

        let cloned = it.clone();
        assert_eq!(cloned.count(), 3);

        assert_eq!(it.next(), Some((&20, &b'b')));
        assert_eq!(it.next(), Some((&30, &b'c')));
        assert_eq!(it.next(), Some((&40, &b'd')));
        assert_eq!(ExactSizeIterator::len(&it), 0);
        assert!(it.is_empty());
        assert_eq!(it.next(), None);
        // Fused: repeated calls stay None.
        assert_eq!(it.next(), None);
        assert_eq!(it.next_back(), None);
    }

    #[test]
    fn zip_exact_empty_slices() {
        let a: [u32; 0] = [];
        let b: [&str; 0] = [];
        let mut it = try_zip_exact(&a, &b).expect("both empty succeed");
        assert_eq!(ExactSizeIterator::len(&it), 0);
        assert_eq!(it.size_hint(), (0, Some(0)));
        assert!(it.is_empty());
        assert_eq!(it.next(), None);
        assert_eq!(it.next_back(), None);
    }

    #[test]
    fn zip_exact_mismatch_returns_typed_error_and_formats_lengths() {
        let short = [1u8, 2];
        let long = [10u16, 20, 30, 40];

        let err_lt = try_zip_exact(&short, &long).expect_err("2 != 4");
        assert_eq!(err_lt, LengthMismatch { left: 2, right: 4 });

        let err_gt = try_zip_exact(&long, &short).expect_err("4 != 2");
        assert_eq!(err_gt, LengthMismatch { left: 4, right: 2 });

        let alloc = blaze_own::testing::heap().alloc();
        let rendered = crate::mem::format_in!(alloc, "{err_lt}");
        assert!(rendered.as_str().contains("left has 2 elements"));
        assert!(rendered.as_str().contains("right has 4 elements"));

        // Verify `core::error::Error` impl is usable as a trait object.
        let _: &dyn core::error::Error = &err_lt;
    }

    #[test]
    #[should_panic(expected = "left has 2 elements, right has 3 elements")]
    fn zip_exact_panics_loudly_on_mismatch() {
        let a = [1u32, 2];
        let b = [1u32, 2, 3];
        let _ = zip_exact(&a, &b);
    }

    #[test]
    fn zip_exact_double_ended_nth_and_fold() {
        let a = [1u32, 2, 3, 4, 5];
        let b = [10u32, 20, 30, 40, 50];

        let mut it = zip_exact(&a, &b);
        assert_eq!(it.next_back(), Some((&5, &50)));
        assert_eq!(ExactSizeIterator::len(&it), 4);
        assert_eq!(it.next(), Some((&1, &10)));
        assert_eq!(ExactSizeIterator::len(&it), 3);
        assert_eq!(it.next_back(), Some((&4, &40)));
        assert_eq!(it.next_back(), Some((&3, &30)));
        assert_eq!(it.next(), Some((&2, &20)));
        assert_eq!(it.next(), None);
        assert_eq!(it.next_back(), None);

        // `nth` and `nth_back` advance in O(1) and clear both slices when out of range.
        let mut it2 = zip_exact(&a, &b);
        assert_eq!(it2.nth(2), Some((&3, &30)));
        assert_eq!(ExactSizeIterator::len(&it2), 2);
        assert_eq!(it2.nth_back(1), Some((&4, &40)));
        assert_eq!(ExactSizeIterator::len(&it2), 0);
        assert_eq!(it2.nth(0), None);

        let mut it3 = zip_exact(&a, &b);
        assert_eq!(it3.nth(99), None);
        assert!(it3.is_empty());

        let mut it4 = zip_exact(&a, &b);
        assert_eq!(it4.nth_back(99), None);
        assert!(it4.is_empty());

        // `fold`, `rfold`, and `last`.
        let dot = zip_exact(&a, &b).fold(0u32, |acc, (&x, &y)| acc + x * y);
        assert_eq!(dot, 550);
        let rev_sum = zip_exact(&a, &b).rfold(0u32, |acc, (&x, &y)| acc * 10 + x + (y / 10));
        assert_eq!(rev_sum, 54321 * 2);
        assert_eq!(zip_exact(&a, &b).last(), Some((&5, &50)));
    }

    #[test]
    fn zip_exact_supports_zst_and_non_clone_elements() {
        #[derive(Debug, PartialEq, Eq)]
        struct NoClone(u32);

        let zsts = [(); 3];
        let vals = [NoClone(7), NoClone(8), NoClone(9)];
        let mut it = zip_exact(&zsts, &vals);
        assert_eq!(ExactSizeIterator::len(&it), 3);
        assert_eq!(it.next(), Some((&(), &NoClone(7))));
        assert_eq!(it.next_back(), Some((&(), &NoClone(9))));
        assert_eq!(it.next(), Some((&(), &NoClone(8))));
        assert_eq!(it.next(), None);
    }

    #[test]
    fn zip_exact_mut_forward_back_and_mismatch() {
        let mut a = [1u32, 2, 3, 4];
        let mut b = [10u32, 20, 30, 40];

        {
            let mut it = try_zip_exact_mut(&mut a, &mut b).expect("equal lengths");
            assert_eq!(ExactSizeIterator::len(&it), 4);
            assert_eq!(it.size_hint(), (4, Some(4)));
            if let Some((x, y)) = it.next() {
                core::mem::swap(x, y);
            }
            if let Some((x, y)) = it.next_back() {
                *x += *y;
                *y = 0;
            }
            assert_eq!(ExactSizeIterator::len(&it), 2);
            for (x, y) in it {
                *x *= 2;
                *y += 1;
            }
        }
        assert_eq!(a, [10, 4, 6, 44]);
        assert_eq!(b, [1, 21, 31, 0]);

        let mut short = [1u32];
        let err = try_zip_exact_mut(&mut short, &mut b).expect_err("1 != 4");
        assert_eq!(err, LengthMismatch { left: 1, right: 4 });
    }

    #[test]
    #[should_panic(expected = "left has 3 elements, right has 1 elements")]
    fn zip_exact_mut_panics_on_mismatch() {
        let mut a = [1u32, 2, 3];
        let mut b = [9u32];
        let _ = zip_exact_mut(&mut a, &mut b);
    }

    #[test]
    fn zip_exact_mut_left_forward_back_nth_and_mismatch() {
        let mut dst = [0u32; 4];
        let src = [3u32, 5, 7, 11];

        for (d, &s) in zip_exact_mut_left(&mut dst, &src) {
            *d = s * s;
        }
        assert_eq!(dst, [9, 25, 49, 121]);

        {
            let mut it = try_zip_exact_mut_left(&mut dst, &src).expect("equal lengths");
            assert_eq!(ExactSizeIterator::len(&it), 4);
            if let Some((d, &s)) = it.nth(1) {
                *d += s;
            }
            if let Some((d, &s)) = it.nth_back(0) {
                *d -= s;
            }
            assert_eq!(ExactSizeIterator::len(&it), 1);
            assert_eq!(it.last().map(|(d, &s)| (*d, s)), Some((49, 7)));
        }
        assert_eq!(dst, [9, 30, 49, 110]);

        let err = try_zip_exact_mut_left(&mut dst[..2], &src).expect_err("2 != 4");
        assert_eq!(err, LengthMismatch { left: 2, right: 4 });
    }

    #[test]
    #[should_panic(expected = "left has 0 elements, right has 2 elements")]
    fn zip_exact_mut_left_panics_on_mismatch() {
        let mut dst: [u32; 0] = [];
        let src = [1u32, 2];
        let _ = zip_exact_mut_left(&mut dst, &src);
    }
}
