//! [Generator steps](from_step), [associative reduction](reduce_assoc), and exact-length
//! lockstep iterators.
//!
//! - [`try_zip_exact_iter`] reports the first unmatched item in a stream via [`ZipExactIterError`]
//! - [`try_zip_exact`] / [`zip_exact`] -> [`ZipExact`] over `(&'a [A], &'b [B])`
//! - [`try_zip_exact_mut`] / [`zip_exact_mut`] -> [`ZipExactMut`] over `(&'a mut [A], &'b mut [B])`
//! - [`try_zip_exact_mut_left`] / [`zip_exact_mut_left`] -> [`ZipExactMutLeft`] over
//!   `(&'a mut [A], &'b [B])`
//! - [`LengthMismatch`] typed error naming both `left` and `right` lengths
//!
//! Slice constructors check lengths before yielding any pairs. Use [`try_zip_exact`] for
//! a recoverable [`ZipExactError`]. Existing callers that require equal lengths as an
//! invariant can keep using [`zip_exact`], which panics on mismatch.

#![forbid(unsafe_code)]
#![deny(blaze::std_use)]
#![blaze::sans_io]

use core::fmt;
use core::iter::FusedIterator;

mod items;
pub use items::Items;

/// One synchronous generator step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GenStep<T> {
    /// Produce a value and suspend until the next call.
    Yield(T),
    /// End the sequence permanently.
    Done,
}

/// A fused iterator over the steps of a generator. See [`from_step`].
#[must_use = "generators only advance when iterated"]
pub struct GenIter<F> {
    step: Option<F>,
}

impl<F> fmt::Debug for GenIter<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GenIter").field("done", &self.step.is_none()).finish()
    }
}

/// Adapt a state machine's step closure to an iterator. The closure owns or borrows
/// the machine and is dropped on the first [`GenStep::Done`].
#[inline]
pub fn from_step<T, F: FnMut() -> GenStep<T>>(step: F) -> GenIter<F> {
    GenIter { step: Some(step) }
}

impl<T, F: FnMut() -> GenStep<T>> Iterator for GenIter<F> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        let step = self.step.as_mut()?;
        match step() {
            GenStep::Yield(item) => Some(item),
            GenStep::Done => {
                self.step = None;
                None
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, if self.step.is_none() { Some(0) } else { None })
    }
}

impl<T, F: FnMut() -> GenStep<T>> FusedIterator for GenIter<F> {}

/// Reduce in input order, returning `None` for empty input and a singleton unchanged.
/// The caller supplies an associative operation so grouping may change without
/// changing the result. Commutativity is unnecessary.
#[inline]
pub fn reduce_assoc<I, F>(items: I, combine: F) -> Option<I::Item>
where
    I: IntoIterator,
    F: FnMut(I::Item, I::Item) -> I::Item,
{
    items.into_iter().reduce(combine)
}

/// The first side to end while the other still had an item.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZipExactIterError {
    /// The right iterator yielded an unmatched item.
    LeftExhausted,
    /// The left iterator yielded an unmatched item.
    RightExhausted,
}

impl fmt::Display for ZipExactIterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::LeftExhausted => "left iterator ended before right",
            Self::RightExhausted => "right iterator ended before left",
        })
    }
}

impl core::error::Error for ZipExactIterError {}

/// A streaming exact zip. See [`try_zip_exact_iter`].
#[derive(Debug)]
#[must_use = "length mismatches are only detected during iteration"]
pub struct ZipExactIter<I, J> {
    inputs: Option<(I, J)>,
}

/// Pair streams of unknown length, including [`GenIter`]s, without buffering.
/// Each step polls both inputs once. The first unmatched item is consumed and
/// discarded, yielding one terminal error without draining the longer stream.
/// Consume the iterator to completion to verify equal lengths.
#[inline]
pub fn try_zip_exact_iter<I: IntoIterator, J: IntoIterator>(
    left: I,
    right: J,
) -> ZipExactIter<I::IntoIter, J::IntoIter> {
    ZipExactIter { inputs: Some((left.into_iter(), right.into_iter())) }
}

impl<I: Iterator, J: Iterator> Iterator for ZipExactIter<I, J> {
    type Item = Result<(I::Item, J::Item), ZipExactIterError>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let (left, right) = self.inputs.as_mut()?;
        let end = match (left.next(), right.next()) {
            (Some(a), Some(b)) => return Some(Ok((a, b))),
            (Some(_), None) => Some(Err(ZipExactIterError::RightExhausted)),
            (None, Some(_)) => Some(Err(ZipExactIterError::LeftExhausted)),
            (None, None) => None,
        };
        self.inputs = None;
        end
    }
}

impl<I: Iterator, J: Iterator> FusedIterator for ZipExactIter<I, J> {}

/// Error shared by all fallible exact slice zip constructors.
pub use self::LengthMismatch as ZipExactError;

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
) -> Result<ZipExact<'a, 'b, A, B>, ZipExactError> {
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

impl<'a, 'b, A, B> Iterator for ZipExact<'a, 'b, A, B> {
    type Item = (&'a A, &'b B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        // Preserve the end pointers when probing an exhausted shared iterator.
        if n > self.len() {
            self.left = &[];
            self.right = &[];
            return None;
        }
        self.left = self.left.get(n..)?;
        self.right = self.right.get(n..)?;
        let (a, left) = self.left.split_first()?;
        let (b, right) = self.right.split_first()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.len(), Some(self.len()))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

impl<A, B> DoubleEndedIterator for ZipExact<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let Some(keep) = self.len().checked_sub(n) else {
            self.left = &[];
            self.right = &[];
            return None;
        };
        self.left = self.left.get(..keep)?;
        self.right = self.right.get(..keep)?;
        let (a, left) = self.left.split_last()?;
        let (b, right) = self.right.split_last()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }
}

impl<A, B> ExactSizeIterator for ZipExact<'_, '_, A, B> {}
impl<A, B> FusedIterator for ZipExact<'_, '_, A, B> {}

impl<'a, 'b, A, B> Iterator for ZipExactMut<'a, 'b, A, B> {
    type Item = (&'a mut A, &'b mut B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left) = left.get_mut(n..)?.split_first_mut()?;
        let (b, right) = right.get_mut(n..)?.split_first_mut()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.len(), Some(self.len()))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

impl<A, B> DoubleEndedIterator for ZipExactMut<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let keep = left.len().checked_sub(n)?;
        let (a, left) = left.get_mut(..keep)?.split_last_mut()?;
        let (b, right) = right.get_mut(..keep)?.split_last_mut()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }
}

impl<A, B> ExactSizeIterator for ZipExactMut<'_, '_, A, B> {}
impl<A, B> FusedIterator for ZipExactMut<'_, '_, A, B> {}

impl<'a, 'b, A, B> Iterator for ZipExactMutLeft<'a, 'b, A, B> {
    type Item = (&'a mut A, &'b B);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let (a, left) = left.get_mut(n..)?.split_first_mut()?;
        let (b, right) = right.get(n..)?.split_first()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.len(), Some(self.len()))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

impl<A, B> DoubleEndedIterator for ZipExactMutLeft<'_, '_, A, B> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let left = core::mem::take(&mut self.left);
        let right = core::mem::take(&mut self.right);
        let keep = left.len().checked_sub(n)?;
        let (a, left) = left.get_mut(..keep)?.split_last_mut()?;
        let (b, right) = right.get(..keep)?.split_last()?;
        self.left = left;
        self.right = right;
        Some((a, b))
    }
}

impl<A, B> ExactSizeIterator for ZipExactMutLeft<'_, '_, A, B> {}
impl<A, B> FusedIterator for ZipExactMutLeft<'_, '_, A, B> {}

#[cfg(test)]
mod tests {
    use core::fmt::Write;

    use crate::test::expect_err;
    use crate::text::FixedString;

    use super::{
        GenStep, LengthMismatch, ZipExactError, ZipExactIterError, from_step, reduce_assoc,
        try_zip_exact, try_zip_exact_iter, try_zip_exact_mut, try_zip_exact_mut_left, zip_exact,
        zip_exact_mut, zip_exact_mut_left,
    };

    #[test]
    fn generator_is_lazy_and_never_steps_past_done() {
        let calls = core::cell::Cell::new(0u8);
        let mut iter = from_step(|| {
            let n = calls.get();
            calls.set(n + 1);
            if n == 2 { GenStep::Done } else { GenStep::Yield(n) }
        });
        let _: &dyn core::iter::FusedIterator<Item = u8> = &iter;
        assert_eq!(calls.get(), 0);
        assert_eq!(iter.next(), Some(0));
        assert_eq!(iter.next(), Some(1));
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next(), None);
        assert_eq!(iter.size_hint(), (0, Some(0)));
        assert_eq!(calls.get(), 3);
    }

    #[test]
    fn empty_generator_stays_empty() {
        let mut iter = from_step(|| GenStep::<u8>::Done);
        let _: &dyn core::fmt::Debug = &iter;
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn streaming_zip_stops_after_one_unmatched_item() {
        let calls = core::cell::Cell::new(0u8);
        let left = from_step(|| {
            calls.set(calls.get() + 1);
            GenStep::Yield(calls.get())
        });
        let mut item = Some(9u8);
        let right = from_step(|| item.take().map_or(GenStep::Done, GenStep::Yield));
        let mut pairs = try_zip_exact_iter(left, right);
        assert_eq!(calls.get(), 0);
        assert_eq!(pairs.next(), Some(Ok((1, 9))));
        assert_eq!(pairs.next(), Some(Err(ZipExactIterError::RightExhausted)));
        assert_eq!(pairs.next(), None);
        assert_eq!(pairs.next(), None);
        assert_eq!(calls.get(), 2);

        let mut short = try_zip_exact_iter([0u8; 0], [1u8]);
        assert_eq!(short.next(), Some(Err(ZipExactIterError::LeftExhausted)));
        assert_eq!(short.next(), None);
    }

    #[test]
    fn streaming_zip_ends_cleanly_for_equal_lengths() {
        let mut pairs = try_zip_exact_iter([1u8], [2u8]);
        let _: &dyn core::iter::FusedIterator<Item = Result<(u8, u8), ZipExactIterError>> = &pairs;
        assert_eq!(pairs.next(), Some(Ok((1, 2))));
        assert_eq!(pairs.next(), None);
        assert_eq!(pairs.next(), None);
    }

    #[test]
    fn associative_reduction_handles_empty_singleton_and_grouped_inputs() {
        assert_eq!(reduce_assoc([], u32::wrapping_add), None);
        assert_eq!(reduce_assoc([7u32], |_, _| panic!("singleton combined")), Some(7));
        let sum = reduce_assoc([1, 2, 3, 4, 5], u32::wrapping_add);
        assert_eq!(sum, Some(15));
        assert_eq!(sum, reduce_assoc([3, 7, 5], u32::wrapping_add));
        // Left projection is associative and sensitive to input order.
        assert_eq!(reduce_assoc([1, 2, 3], |first, _| first), Some(1));
    }

    #[test]
    fn zip_exact_equal_lengths_forward_exact_size_and_fused() -> Result<(), ZipExactError> {
        let a = [10u32, 20, 30, 40];
        let b = [b'a', b'b', b'c', b'd'];

        let mut it = try_zip_exact(&a, &b)?;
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
        Ok(())
    }

    #[test]
    fn zip_exact_empty_slices() -> Result<(), ZipExactError> {
        let a: [u32; 0] = [];
        let b: [&str; 0] = [];
        let mut it = try_zip_exact(&a, &b)?;
        assert_eq!(ExactSizeIterator::len(&it), 0);
        assert_eq!(it.size_hint(), (0, Some(0)));
        assert!(it.is_empty());
        assert_eq!(it.next(), None);
        assert_eq!(it.next_back(), None);
        Ok(())
    }

    #[test]
    fn zip_exact_mismatch_returns_typed_error_and_formats_lengths() {
        let short = [1u8, 2];
        let long = [10u16, 20, 30, 40];

        let err_lt = expect_err(try_zip_exact(&short, &long));
        assert_eq!(err_lt, ZipExactError { left: 2, right: 4 });

        let err_gt = expect_err(try_zip_exact(&long, &short));
        assert_eq!(err_gt, ZipExactError { left: 4, right: 2 });

        let mut rendered = FixedString::<96>::new();
        assert_eq!(write!(&mut rendered, "{err_lt}"), Ok(()));
        assert_eq!(
            rendered.as_str(),
            "slice length mismatch in zip_exact: left has 2 elements, right has 4 elements"
        );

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
    fn zip_exact_mut_forward_back_and_mismatch() -> Result<(), LengthMismatch> {
        let mut a = [1u32, 2, 3, 4];
        let mut b = [10u32, 20, 30, 40];

        {
            let mut it = try_zip_exact_mut(&mut a, &mut b)?;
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
        let err = expect_err(try_zip_exact_mut(&mut short, &mut b));
        assert_eq!(err, LengthMismatch { left: 1, right: 4 });
        Ok(())
    }

    #[test]
    #[should_panic(expected = "left has 3 elements, right has 1 elements")]
    fn zip_exact_mut_panics_on_mismatch() {
        let mut a = [1u32, 2, 3];
        let mut b = [9u32];
        let _ = zip_exact_mut(&mut a, &mut b);
    }

    #[test]
    fn zip_exact_mut_left_forward_back_nth_and_mismatch() -> Result<(), LengthMismatch> {
        let mut dst = [0u32; 4];
        let src = [3u32, 5, 7, 11];

        for (d, &s) in zip_exact_mut_left(&mut dst, &src) {
            *d = s * s;
        }
        assert_eq!(dst, [9, 25, 49, 121]);

        {
            let mut it = try_zip_exact_mut_left(&mut dst, &src)?;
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

        let err = expect_err(try_zip_exact_mut_left(&mut dst[..2], &src));
        assert_eq!(err, LengthMismatch { left: 2, right: 4 });
        Ok(())
    }

    #[test]
    #[should_panic(expected = "left has 0 elements, right has 2 elements")]
    fn zip_exact_mut_left_panics_on_mismatch() {
        let mut dst: [u32; 0] = [];
        let src = [1u32, 2];
        let _ = zip_exact_mut_left(&mut dst, &src);
    }
}
