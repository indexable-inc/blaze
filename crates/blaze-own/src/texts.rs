//! Shared slice-backed string iterator for [`crate::FrameTexts`].

use core::{iter::FusedIterator, str};

use crate::Int;

/// The strings of a [`crate::FrameTexts`], in order.
pub struct Iter<'a> {
    /// The bytes' first byte; every run is reached from it by offset.
    base: *const u8,
    ends: core::slice::Iter<'a, u32>,
    start: u32,
    bytes: core::marker::PhantomData<&'a [u8]>,
}

impl<'a> Iter<'a> {
    pub(crate) fn new(bytes: &'a [u8], ends: &'a [u32]) -> Iter<'a> {
        Iter { base: bytes.as_ptr(), ends: ends.iter(), start: 0, bytes: core::marker::PhantomData }
    }
}

impl<'a> Iterator for Iter<'a> {
    type Item = &'a str;

    #[inline]
    fn next(&mut self) -> Option<&'a str> {
        let end = *self.ends.next()?;
        let start = core::mem::replace(&mut self.start, end);
        // SAFETY: the ends are non-decreasing from `start` and none passes the bytes' length
        // (the invariant of `FrameTexts::ends`), so the run is inside the bytes borrowed for `'a`;
        // every run was pushed from a `&str`.
        Some(unsafe {
            str::from_utf8_unchecked(core::slice::from_raw_parts(
                self.base.add(start.widen_to::<usize>()),
                (end - start).widen_to::<usize>(),
            ))
        })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.ends.size_hint()
    }
}

impl ExactSizeIterator for Iter<'_> {}

impl FusedIterator for Iter<'_> {}

// SAFETY: `size_hint` is the ends left, one string each.
unsafe impl core::iter::TrustedLen for Iter<'_> {}
