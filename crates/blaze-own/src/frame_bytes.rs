//! [`FrameBytes`] pairs an arena buffer with its arena for the duration of a write.
//! This lets blaze-format implement its byte cursor trait without passing an arena
//! to every write.

use core::fmt;

use crate::{brand::Arena, error::AllocFailure, indexed_vec::FrameVecIdx};

/// A borrowed arena byte buffer and its arena, held for one call.
pub struct FrameBytes<'s, 'a> {
    bytes: &'s mut FrameVecIdx<'a, u8, u32>,
    arena: Arena<'a>,
}

impl<'a> FrameBytes<'_, 'a> {
    /// Lends an empty byte buffer to `write` and returns its result.
    /// Read or copy the bytes inside the callback before the buffer goes out of scope.
    ///
    /// ```
    /// use blaze_own::{Arena, Erased, FrameBytes, Inline};
    ///
    /// let inline = Inline::<256>::new();
    /// let erased = Erased::new(&inline);
    /// let arena = Arena::of_frame(&erased);
    /// FrameBytes::with_in(&arena, |out| {
    ///     out.extend_from_slice(b"abc");
    ///     assert_eq!(out.as_slice(), b"abc");
    /// });
    /// ```
    #[inline]
    pub fn with_in<R>(arena: &Arena<'a>, write: impl FnOnce(&mut FrameBytes<'_, 'a>) -> R) -> R {
        let mut bytes = FrameVecIdx::new();
        write(&mut FrameBytes { bytes: &mut bytes, arena: *arena })
    }

    /// `byte` at the end, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, byte: u8) {
        self.bytes.push(&self.arena, byte);
    }

    /// `bytes` at the end, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(&self.arena, bytes);
    }

    /// `bytes` at the end, or the refusal with the buffer as it was.
    #[inline]
    pub fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.bytes.try_extend_from_slice(&self.arena, bytes)
    }

    /// The length made `new_len`: the tail cut, or copies of `value` appended; panics with a
    /// refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn resize(&mut self, new_len: usize, value: u8) {
        self.bytes.resize(&self.arena, new_len, value);
    }

    /// Room for `additional` more bytes, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) {
        self.bytes.reserve(&self.arena, additional);
    }

    /// The bytes written so far (all of the buffer, not only this sink's).
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// The bytes written so far, to patch a field written before.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        self.bytes.as_mut_slice()
    }

    /// How many bytes the buffer holds.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Whether the buffer holds no byte.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
}

impl fmt::Debug for FrameBytes<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FrameBytes").field(&self.bytes.as_slice()).finish()
    }
}

/// Appends formatted text as UTF-8 bytes.
impl fmt::Write for FrameBytes<'_, '_> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FrameBytes<'static, 'static>>() == 16);
