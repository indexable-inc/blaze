//! [`FrameBytes`]: a [`FrameVecIdx<'a, u8, u32>`] lent with its arena for one call, the byte sink of the
//! arena family (`UNMANAGED-RULES` v3 section 3.6). blaze-format's `cursor::Put` takes no arena
//! per call, so `bytes.sink(&arena)` pairs the two; blaze-format implements `Put` for it
//! (blaze-format depends on this crate, not the other way round), as blaze-text does for
//! [`FrameSink`](crate::FrameSink). The sink is section 3.2's one exception, a struct holding an
//! arena beside a collection, and it lives for the call it was made for.

use core::fmt;

use crate::{brand::Arena, error::AllocFailure, indexed_vec::FrameVecIdx};

impl<'a> FrameVecIdx<'a, u8, u32> {
    /// The bytes and `arena` together for one call: a blaze-format `Put`
    /// (`fn encode(&self, out: &mut impl Put)` called as `x.encode(&mut bytes.sink(&arena))`).
    /// Each write that does not fit panics with the refusal, naming the arena, as
    /// [`FrameVecIdx::push`] does.
    #[inline]
    pub fn sink<'s>(&'s mut self, arena: &Arena<'a>) -> FrameBytes<'s, 'a> {
        FrameBytes { bytes: self, arena: *arena }
    }
}

/// A [`FrameVecIdx<'a, u8, u32>`] lent with its arena for one call ([`FrameVecIdx::sink`]): blaze-format's
/// `Put` for arena bytes. Two words; made for a call and dropped after it.
pub struct FrameBytes<'s, 'a> {
    bytes: &'s mut FrameVecIdx<'a, u8, u32>,
    arena: Arena<'a>,
}

impl FrameBytes<'_, '_> {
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

/// `core::fmt` too (`write!(bytes.sink(&arena), ..)`): the text's UTF-8 bytes appended.
impl fmt::Write for FrameBytes<'_, '_> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FrameBytes<'static, 'static>>() == 16);
