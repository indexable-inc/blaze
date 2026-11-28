//! [`FrameString`]: UTF-8 text being built in an arena, that does not carry its allocator
//! (`UNMANAGED-RULES.md` section 2: "`String` being built"). Sixteen bytes, a
//! [`FrameVec<'a, u8>`] that holds only UTF-8; a method that may grow takes the arena first
//! (`s.push_str(&arena, "x")`), and the finished text is `s.into_str()`, a `&'a str` that lives
//! as long as the arena borrow. Like the vector it never frees, grows or shrinks through the
//! arena (`Arena`'s point 1) and is invariant in `'a` (point 4).
//!
//! blaze-text's `Put` cannot take an arena per call, so [`FrameString::sink`] lends the string
//! with the arena for one write: `s.sink(&arena)` is a [`FrameSink`], which blaze-text
//! implements `Put` for (blaze-text depends on this crate, not the other way round). The sink
//! is the one struct that holds an arena beside a collection (section 3's exception), and it
//! lives for the call it was made for.

use core::{
    borrow::Borrow,
    fmt,
    hash::{Hash, Hasher},
    ops::Deref,
    str,
};

use crate::{
    brand::Arena,
    error::{AllocFailure, fail_in},
    frame_vec::FrameVec,
};

/// UTF-8 text being built in the arena borrowed for `'a`: 16 bytes (pointer, `u32` length,
/// `u32` capacity), `Option<FrameString>` too.
pub struct FrameString<'a> {
    /// Holds UTF-8 only: every method that writes takes a `str` or a `char`, and every cut is
    /// at a character boundary.
    bytes: FrameVec<'a, u8>,
}

impl<'a> FrameString<'a> {
    /// An empty string: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameString<'a> {
        FrameString { bytes: FrameVec::new() }
    }

    /// An empty string with room for `capacity` bytes.
    #[inline]
    pub fn try_with_capacity_in(arena: &Arena<'a>, capacity: usize) -> Result<FrameString<'a>, AllocFailure> {
        Ok(FrameString { bytes: FrameVec::try_with_capacity_in(arena, capacity)? })
    }

    /// [`FrameString::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, capacity: usize) -> FrameString<'a> {
        match FrameString::try_with_capacity_in(arena, capacity) {
            Ok(string) => string,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// A copy of `text` in the arena.
    #[track_caller]
    pub fn from_str_in(arena: &Arena<'a>, text: &str) -> FrameString<'a> {
        let mut string = FrameString::new();
        string.push_str(arena, text);
        string
    }

    /// The text.
    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: the bytes are UTF-8 (the field's invariant).
        unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
    }

    /// The text, to change in place (`make_ascii_lowercase`): a `&mut str` keeps it UTF-8.
    #[inline]
    pub fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: the bytes are UTF-8, and a `&mut str` lets no one break that.
        unsafe { str::from_utf8_unchecked_mut(self.bytes.as_mut_slice()) }
    }

    /// The text's bytes.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// The length in bytes.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The room in bytes.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    /// Room for `additional` more bytes; a refusal leaves the string as it was.
    #[inline]
    pub fn try_reserve(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), AllocFailure> {
        self.bytes.try_reserve(arena, additional)
    }

    /// [`FrameString::try_reserve`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, arena: &Arena<'a>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// `text` at the end; a refusal leaves the string as it was (no part of `text` written).
    #[inline]
    pub fn try_push_str(&mut self, arena: &Arena<'a>, text: &str) -> Result<(), AllocFailure> {
        // `try_extend_from_slice` reserves first: all of `text` or none of it.
        self.bytes.try_extend_from_slice(arena, text.as_bytes())
    }

    /// [`FrameString::try_push_str`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push_str(&mut self, arena: &Arena<'a>, text: &str) {
        if let Err(failure) = self.try_push_str(arena, text) {
            fail_in(failure, arena.inner());
        }
    }

    /// `ch` at the end; a refusal leaves the string as it was.
    #[inline]
    pub fn try_push(&mut self, arena: &Arena<'a>, ch: char) -> Result<(), AllocFailure> {
        let mut utf8 = [0u8; 4];
        self.try_push_str(arena, ch.encode_utf8(&mut utf8))
    }

    /// [`FrameString::try_push`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push(&mut self, arena: &Arena<'a>, ch: char) {
        if let Err(failure) = self.try_push(arena, ch) {
            fail_in(failure, arena.inner());
        }
    }

    /// Every piece of `items` at the end, in order: `char`s, `&char`s or `&str`s (the stored
    /// `String`'s three `Extend`s). Room is reserved once first for the fewest bytes the size
    /// hint promises (a `char` is at least one byte, a `&str` may be empty), each piece then
    /// copied as [`FrameString::try_push_str`] does, growing in place while the string is the
    /// arena's newest block. A refusal is returned with the string holding what it held and
    /// every piece before the one that did not fit (that piece written not at all, the rest of
    /// the iterator dropped).
    pub fn try_extend<P: FramePiece>(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = P>) -> Result<(), AllocFailure> {
        let items = items.into_iter();
        let promised = items.size_hint().0;
        self.try_reserve(arena, P::least_bytes(promised))?;
        // The plant trusts the size hint as the count: only the pieces it promised are written.
        #[cfg(test)]
        let items =
            items.take(if crate::plant::on(crate::plant::Plant::FrameStringExtendTrustsHint) { promised } else { usize::MAX });
        for piece in items {
            piece.try_push_onto(self, arena)?;
        }
        Ok(())
    }

    /// [`FrameString::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend<P: FramePiece>(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = P>) {
        if let Err(failure) = self.try_extend(arena, items) {
            fail_in(failure, arena.inner());
        }
    }

    /// A copy of the text in `arena` (any arena: the copy's lifetime is that arena's), with room
    /// for its length (`reserve_exact`'s).
    #[inline]
    pub fn try_clone_in<'b>(&self, arena: &Arena<'b>) -> Result<FrameString<'b>, AllocFailure> {
        // The bytes are UTF-8, so the copy's are (the field's invariant).
        Ok(FrameString { bytes: self.bytes.try_clone_in(arena)? })
    }

    /// [`FrameString::try_clone_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn clone_in<'b>(&self, arena: &Arena<'b>) -> FrameString<'b> {
        match self.try_clone_in(arena) {
            Ok(copy) => copy,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Takes the last character off.
    pub fn pop(&mut self) -> Option<char> {
        let ch = self.as_str().chars().next_back()?;
        let cut = self.len() - ch.len_utf8();
        // A character's start is a boundary.
        self.bytes.truncate(cut);
        Some(ch)
    }

    /// Empties the string, keeping its room.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    /// Shortens the string to `len` bytes; nothing when it is no longer.
    ///
    /// # Panics
    ///
    /// When `len` is not at a character boundary.
    #[track_caller]
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len() {
            return;
        }
        assert!(
            self.as_str().is_char_boundary(len),
            "blaze_own::FrameString::truncate: byte {len} is inside a character of {:?}",
            self.as_str()
        );
        #[cfg(test)]
        if crate::plant::on(crate::plant::Plant::FrameStringTruncateKeepsLen) {
            return;
        }
        self.bytes.truncate(len);
    }

    /// The finished text, as long-lived as the arena borrow: the string is consumed, its block
    /// left to the arena (which frees it in bulk).
    #[inline]
    pub fn into_str(self) -> &'a str {
        let bytes = self.bytes.into_slice();
        // SAFETY: the bytes are UTF-8 (the field's invariant).
        unsafe { str::from_utf8_unchecked(bytes) }
    }

    /// The string and `arena` together for one write: a blaze-text `Put`
    /// (`s.sink(&arena).put_str(..)`, or `write!`-like chains over it). Each write that does
    /// not fit panics with the refusal, naming the arena, as [`FrameString::push_str`] does.
    #[inline]
    pub fn sink<'s>(&'s mut self, arena: &Arena<'a>) -> FrameSink<'s, 'a> {
        FrameSink { string: self, arena: *arena }
    }
}

mod private {
    pub trait Sealed {}
}

/// A piece [`FrameString::extend`] takes: `char`, `&char` or `&str`. Sealed: the three are
/// the stored `String`'s `Extend` items, and no other is meant.
pub trait FramePiece: private::Sealed {
    /// The fewest bytes `count` such pieces take, reserved before the first is written.
    #[doc(hidden)]
    fn least_bytes(count: usize) -> usize;

    /// The piece at the end of `string`, all of it or, refused, none.
    #[doc(hidden)]
    fn try_push_onto<'a>(self, string: &mut FrameString<'a>, arena: &Arena<'a>) -> Result<(), AllocFailure>;
}

impl private::Sealed for char {}
impl private::Sealed for &char {}
impl private::Sealed for &str {}

impl FramePiece for char {
    #[inline]
    fn least_bytes(count: usize) -> usize {
        count
    }

    #[inline]
    fn try_push_onto<'a>(self, string: &mut FrameString<'a>, arena: &Arena<'a>) -> Result<(), AllocFailure> {
        string.try_push(arena, self)
    }
}

impl FramePiece for &char {
    #[inline]
    fn least_bytes(count: usize) -> usize {
        count
    }

    #[inline]
    fn try_push_onto<'a>(self, string: &mut FrameString<'a>, arena: &Arena<'a>) -> Result<(), AllocFailure> {
        string.try_push(arena, *self)
    }
}

impl FramePiece for &str {
    #[inline]
    fn least_bytes(_count: usize) -> usize {
        0
    }

    #[inline]
    fn try_push_onto<'a>(self, string: &mut FrameString<'a>, arena: &Arena<'a>) -> Result<(), AllocFailure> {
        string.try_push_str(arena, self)
    }
}

impl Default for FrameString<'_> {
    #[inline]
    fn default() -> Self {
        FrameString::new()
    }
}

impl Deref for FrameString<'_> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for FrameString<'_> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<[u8]> for FrameString<'_> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl Borrow<str> for FrameString<'_> {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Debug for FrameString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for FrameString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl PartialEq for FrameString<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for FrameString<'_> {}

impl PartialEq<str> for FrameString<'_> {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for FrameString<'_> {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<FrameString<'_>> for str {
    #[inline]
    fn eq(&self, other: &FrameString<'_>) -> bool {
        self == other.as_str()
    }
}

impl PartialEq<FrameString<'_>> for &str {
    #[inline]
    fn eq(&self, other: &FrameString<'_>) -> bool {
        *self == other.as_str()
    }
}

impl PartialOrd for FrameString<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FrameString<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

/// Hashes as its `str` does, so a map keyed by `FrameString` is looked up by `&str`
/// (`Borrow<str>`).
impl Hash for FrameString<'_> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// A [`FrameString`] lent with its arena for one write ([`FrameString::sink`]): blaze-text's
/// `Put` for arena text. Two words; made for a call and dropped after it.
pub struct FrameSink<'s, 'a> {
    string: &'s mut FrameString<'a>,
    arena: Arena<'a>,
}

impl<'a> FrameSink<'_, 'a> {
    /// `text` at the end of the string, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push_str(&mut self, text: &str) {
        self.string.push_str(&self.arena, text);
    }

    /// `text` at the end, or the refusal with the string as it was.
    #[inline]
    pub fn try_push_str(&mut self, text: &str) -> Result<(), AllocFailure> {
        self.string.try_push_str(&self.arena, text)
    }

    /// Room for `additional` more bytes, panicking with a refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) {
        self.string.reserve(&self.arena, additional);
    }

    /// The text so far.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.string.as_str()
    }
}

impl fmt::Debug for FrameSink<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FrameSink").field(&self.string.as_str()).finish()
    }
}

/// `core::fmt` too (`write!(s.sink(&arena), ..)`), for code not yet on blaze-text.
impl fmt::Write for FrameSink<'_, '_> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

/// What [`frame_format!`](crate::frame_format) calls: `args` written into a new string in
/// `arena`, one expression where the two statements `FrameString::new()` and `write!(s.sink(..))`
/// were. A text with no arguments is copied at its exact size; any other starts at `format!`'s
/// own estimate, so a short text grows at most rarely (and in place while it is the arena's
/// newest block).
///
/// # Panics
///
/// When the arena refuses (naming it), or when a formatting trait implementation returns an
/// error, which writing to a string never does by itself.
#[track_caller]
pub fn frame_format<'a>(arena: &Arena<'a>, args: fmt::Arguments<'_>) -> FrameString<'a> {
    let mut out = FrameString::with_capacity_in(arena, args.as_str().map_or_else(|| args.estimated_capacity(), str::len));
    if fmt::Write::write_fmt(&mut out.sink(arena), args).is_err() {
        panic!("frame_format!: a formatting trait implementation returned an error when writing to an arena string, which never fails");
    }
    out
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<FrameString<'static>>() == 16);
    assert!(size_of::<Option<FrameString<'static>>>() == 16);
    assert!(size_of::<FrameSink<'static, 'static>>() == 16);
};
