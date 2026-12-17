//! [`FrameTexts`] stores short strings in one byte buffer with a parallel array of
//! `u32` end offsets. Growing operations take the arena as their first argument.
//! Iteration uses [`crate::texts::Iter`]. The two vectors occupy 32 bytes on 64-bit hosts.

use core::str;

use crate::{
    brand::Arena,
    buckets::bucket_range,
    error::AllocFailure,
    indexed_vec::FrameVecIdx,
    vec::out_of_bounds,
};

/// The type named in a refusal of [`FrameTexts`], saying the limit.
const TEXTS: &str = "FrameTexts bytes (ends are u32: at most u32::MAX bytes)";

/// Strings end to end in one buffer in the arena borrowed for `'a`, in push order.
///
/// Invariant: `ends` is non-decreasing, its last is `bytes.len()`, and each run between two
/// ends is UTF-8.
pub struct FrameTexts<'a> {
    bytes: FrameVecIdx<'a, u8, u32>,
    ends: FrameVecIdx<'a, u32, u32>,
}

impl<'a> FrameTexts<'a> {
    /// No strings: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameTexts<'a> {
        FrameTexts { bytes: FrameVecIdx::new(), ends: FrameVecIdx::new() }
    }

    /// Room for `count` strings of `bytes` bytes in all.
    pub fn try_with_capacity_in(arena: &Arena<'a>, count: usize, bytes: usize) -> Result<FrameTexts<'a>, AllocFailure> {
        Ok(FrameTexts {
            bytes: FrameVecIdx::try_with_capacity_in(arena, bytes)?,
            ends: FrameVecIdx::try_with_capacity_in(arena, count)?,
        })
    }

    /// The number of strings.
    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Every string's bytes end to end, UTF-8 in each run.
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Where each string ends in [`FrameTexts::bytes`].
    #[inline]
    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    pub fn get(&self, i: usize) -> Option<&str> {
        let run = self.bytes().get(bucket_range(self.ends(), i)?)?;
        // SAFETY: every run between two ends was pushed from a `&str`.
        Some(unsafe { str::from_utf8_unchecked(run) })
    }

    /// String `i`.
    ///
    /// # Panics
    ///
    /// When `i >= len()`.
    #[track_caller]
    pub fn text(&self, i: usize) -> &str {
        match self.get(i) {
            Some(text) => text,
            None => out_of_bounds("FrameTexts::text", i, self.len()),
        }
    }

    /// [`FrameTexts::push`], or the refusal with the texts as they were.
    pub fn try_push(&mut self, arena: &Arena<'a>, text: &str) -> Result<usize, AllocFailure> {
        let start = self.bytes.len();
        let overflow = AllocFailure::CapacityOverflow { what: TEXTS, len: start, additional: text.len() };
        let end = start.checked_add(text.len()).ok_or(overflow)?;
        let end = u32::try_from(end).map_err(|_| overflow)?;
        self.ends.try_reserve(arena, 1)?;
        self.bytes.try_extend_from_slice(arena, text.as_bytes())?;
        let i = self.ends.len();
        if let Err(refused) = self.ends.try_push(arena, end) {
            self.bytes.truncate(start);
            return Err(refused.why);
        }
        Ok(i)
    }

    /// Pushes `text`; its index. A refusing arena panics naming it.
    #[track_caller]
    pub fn push(&mut self, arena: &Arena<'a>, text: &str) -> usize {
        match self.try_push(arena, text) {
            Ok(i) => i,
            Err(failure) => arena.fail(failure),
        }
    }

    /// Takes the last string off; `false` when there is none.
    pub fn pop(&mut self) -> bool {
        if self.ends.pop().is_none() {
            return false;
        }
        let start = self.ends.last().copied().map_or(0, crate::blaze_int::idx);
        self.bytes.truncate(start);
        true
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
        self.ends.clear();
    }

    /// The strings, in push order.
    #[inline]
    pub fn iter(&self) -> crate::texts::Iter<'_> {
        crate::texts::Iter::new(self.bytes.as_slice(), self.ends.as_slice())
    }
}

impl Default for FrameTexts<'_> {
    #[inline]
    fn default() -> Self {
        FrameTexts::new()
    }
}

impl core::fmt::Debug for FrameTexts<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FrameTexts<'static>>() == 32);
