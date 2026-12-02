//! [`FrameString`]: UTF-8 text being built in an arena, that does not carry its allocator
//! (`UNMANAGED-RULES.md` section 2: "`String` being built").
//!
//! Parameterized by the sealed [`LenIdx`] width, exposed through three fixed-width aliases (so
//! `FrameString::new()` infers `I = u32` without turbofish, matching [`FrameVecIdx`]):
//!
//! | alias | `I` | size (64-bit) | `Option<Self>` | max bytes |
//! |---|---|---|---|---|
//! | [`FrameString`] | `u32` | **16 B** (align 8) | **16 B** | `u32::MAX` |
//! | [`SmallFrameString`] | `u16` | **12 B** (align 4) | **12 B** | `u16::MAX` |
//! | [`LargeFrameString`] | `usize` | **24 B** (align 8) | **24 B** | `isize::MAX` |
//!
//! Every method that may grow takes the arena first (`s.push_str(&arena, "x")`), and the finished
//! text is `s.into_str()`, a `&'a str` that lives as long as the arena borrow. Like the vector it
//! never frees, grows or shrinks through the arena (`Arena`'s point 1) and is invariant in `'a`
//! (point 4).
//!
//! blaze-text's `Put` cannot take an arena per call, so [`FrameStringIdx::sink`] lends the string
//! with the arena for one write: `s.sink(&arena)` is a [`FrameSink`], which blaze-text
//! implements `Put` for (blaze-text depends on this crate, not the other way round). The sink
//! is the one struct that holds an arena beside a collection (section 3's exception), and it
//! lives for the call it was made for.

use core::{
    alloc::Allocator,
    borrow::{Borrow, BorrowMut},
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    mem::size_of,
    ops::{Deref, DerefMut},
    str,
};

use crate::{
    brand::{Arena, BrandedBump},
    error::{AllocFailure, fail_in},
    frame_vec::{FrameVecIdx, LenIdx},
};

/// UTF-8 text being built in the arena borrowed for `'a`, parameterized by length/capacity width
/// `I: LenIdx`: 16 bytes for `u32` ([`FrameString`]), 12 bytes (align 4) for `u16`
/// ([`SmallFrameString`]), 24 bytes for `usize` ([`LargeFrameString`]), with `NonNull` niche
/// preserved in `Option<Self>`.
pub struct FrameStringIdx<'a, I: LenIdx> {
    /// Holds UTF-8 only: every method that writes takes a `str` or a `char`, and every cut is
    /// at a character boundary.
    bytes: FrameVecIdx<'a, u8, I>,
}

/// 16-byte bump-arena UTF-8 string (`u32` len/cap): the default width.
pub type FrameString<'a> = FrameStringIdx<'a, u32>;

/// 12-byte (align 4) bump-arena UTF-8 string (`u16` len/cap, up to `65,535` bytes).
///
/// Packs with a `u32` tag into **16 bytes total**:
/// `size_of::<(u32, SmallFrameString<'_>)>() == 16`.
pub type SmallFrameString<'a> = FrameStringIdx<'a, u16>;

/// 24-byte bump-arena UTF-8 string (`usize` len/cap) for > 4 GiB strings.
pub type LargeFrameString<'a> = FrameStringIdx<'a, usize>;

impl<'a, I: LenIdx> FrameStringIdx<'a, I> {
    /// An empty string: no allocation, no arena.
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: FrameVecIdx::new() }
    }

    /// An empty string with room for `capacity` bytes.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: FrameVecIdx::try_with_capacity_in(arena, capacity)? })
    }

    /// [`FrameStringIdx::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(arena, capacity) {
            Ok(string) => string,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// A copy of `text` in the arena, returning [`AllocFailure`] on overflow or refusal.
    #[inline]
    pub fn try_from_str_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        text: &str,
    ) -> Result<Self, AllocFailure> {
        Ok(Self { bytes: FrameVecIdx::try_from_slice_in(arena, text.as_bytes())? })
    }

    /// A copy of `text` in the arena; panics with [`AllocFailure`], naming the arena, on overflow
    /// or refusal.
    #[inline]
    #[track_caller]
    pub fn from_str_in<A: Allocator>(arena: &BrandedBump<'a, A>, text: &str) -> Self {
        match Self::try_from_str_in(arena, text) {
            Ok(string) => string,
            Err(failure) => fail_in(failure, arena.inner()),
        }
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

    /// Length in the native index width `I`.
    #[inline]
    pub fn len_idx(&self) -> I {
        self.bytes.len_idx()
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

    /// Allocated capacity in the native index width `I`.
    #[inline]
    pub fn cap_idx(&self) -> I {
        self.bytes.cap_idx()
    }

    /// Room for `additional` more bytes; a refusal leaves the string as it was.
    #[inline]
    pub fn try_reserve<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve(arena, additional)
    }

    /// [`FrameStringIdx::try_reserve`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// Room for `additional` more bytes without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        self.bytes.try_reserve_exact(arena, additional)
    }

    /// [`FrameStringIdx::try_reserve_exact`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn reserve_exact<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, additional: usize) {
        if let Err(failure) = self.try_reserve_exact(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// `text` at the end; a refusal leaves the string as it was (no part of `text` written).
    #[inline]
    pub fn try_push_str<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        text: &str,
    ) -> Result<(), AllocFailure> {
        // `try_extend_from_slice` reserves first: all of `text` or none of it.
        self.bytes.try_extend_from_slice(arena, text.as_bytes())
    }

    /// [`FrameStringIdx::try_push_str`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push_str<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, text: &str) {
        if let Err(failure) = self.try_push_str(arena, text) {
            fail_in(failure, arena.inner());
        }
    }

    /// `ch` at the end; a refusal leaves the string as it was.
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        ch: char,
    ) -> Result<(), AllocFailure> {
        let mut utf8 = [0u8; 4];
        self.try_push_str(arena, ch.encode_utf8(&mut utf8))
    }

    /// [`FrameStringIdx::try_push`], panicking with the refusal, naming the arena.
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, ch: char) {
        if let Err(failure) = self.try_push(arena, ch) {
            fail_in(failure, arena.inner());
        }
    }

    /// Every piece of `items` at the end, in order: `char`s, `&char`s or `&str`s (the stored
    /// `String`'s three `Extend`s). Room is reserved once first for the fewest bytes the size
    /// hint promises (a `char` is at least one byte, a `&str` may be empty), each piece then
    /// copied as [`FrameStringIdx::try_push_str`] does, growing in place while the string is the
    /// arena's newest block. A refusal is returned with the string holding what it held and
    /// every piece before the one that did not fit (that piece written not at all, the rest of
    /// the iterator dropped).
    pub fn try_extend<P: FramePiece, A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        items: impl IntoIterator<Item = P>,
    ) -> Result<(), AllocFailure> {
        let items = items.into_iter();
        let promised = items.size_hint().0;
        self.try_reserve(arena, P::least_bytes(promised))?;
        // The plant trusts the size hint as the count: only the pieces it promised are written.
        #[cfg(test)]
        let items = items.take(if crate::plant::on(crate::plant::Plant::FrameStringExtendTrustsHint) {
            promised
        } else {
            usize::MAX
        });
        for piece in items {
            piece.try_push_onto(self, arena)?;
        }
        Ok(())
    }

    /// [`FrameStringIdx::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend<P: FramePiece, A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        items: impl IntoIterator<Item = P>,
    ) {
        if let Err(failure) = self.try_extend(arena, items) {
            fail_in(failure, arena.inner());
        }
    }

    /// A copy of the text in `arena` (any arena: the copy's lifetime is that arena's), with room
    /// for its length (`reserve_exact`'s).
    #[inline]
    pub fn try_clone_in<'b, A: Allocator>(
        &self,
        arena: &BrandedBump<'b, A>,
    ) -> Result<FrameStringIdx<'b, I>, AllocFailure> {
        // The bytes are UTF-8, so the copy's are (the field's invariant).
        Ok(FrameStringIdx { bytes: self.bytes.try_clone_in(arena)? })
    }

    /// [`FrameStringIdx::try_clone_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn clone_in<'b, A: Allocator>(&self, arena: &BrandedBump<'b, A>) -> FrameStringIdx<'b, I> {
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

    /// Consumes the string and returns its underlying UTF-8 byte vector.
    #[inline]
    pub fn into_bytes(self) -> FrameVecIdx<'a, u8, I> {
        self.bytes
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
    /// not fit panics with the refusal, naming the arena, as [`FrameStringIdx::push_str`] does.
    #[inline]
    pub fn sink<'s>(&'s mut self, arena: &Arena<'a>) -> FrameSink<'s, 'a, I> {
        FrameSink { string: self, arena: *arena }
    }
}

mod private {
    pub trait Sealed {}
}

/// A piece [`FrameStringIdx::extend`] takes: `char`, `&char` or `&str`. Sealed: the three are
/// the stored `String`'s `Extend` items, and no other is meant.
pub trait FramePiece: private::Sealed {
    /// The fewest bytes `count` such pieces take, reserved before the first is written.
    #[doc(hidden)]
    fn least_bytes(count: usize) -> usize;

    /// The piece at the end of `string`, all of it or, refused, none.
    #[doc(hidden)]
    fn try_push_onto<'a, I: LenIdx, A: Allocator>(
        self,
        string: &mut FrameStringIdx<'a, I>,
        arena: &BrandedBump<'a, A>,
    ) -> Result<(), AllocFailure>;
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
    fn try_push_onto<'a, I: LenIdx, A: Allocator>(
        self,
        string: &mut FrameStringIdx<'a, I>,
        arena: &BrandedBump<'a, A>,
    ) -> Result<(), AllocFailure> {
        string.try_push(arena, self)
    }
}

impl FramePiece for &char {
    #[inline]
    fn least_bytes(count: usize) -> usize {
        count
    }

    #[inline]
    fn try_push_onto<'a, I: LenIdx, A: Allocator>(
        self,
        string: &mut FrameStringIdx<'a, I>,
        arena: &BrandedBump<'a, A>,
    ) -> Result<(), AllocFailure> {
        string.try_push(arena, *self)
    }
}

impl FramePiece for &str {
    #[inline]
    fn least_bytes(_count: usize) -> usize {
        0
    }

    #[inline]
    fn try_push_onto<'a, I: LenIdx, A: Allocator>(
        self,
        string: &mut FrameStringIdx<'a, I>,
        arena: &BrandedBump<'a, A>,
    ) -> Result<(), AllocFailure> {
        string.try_push_str(arena, self)
    }
}

impl<I: LenIdx> Default for FrameStringIdx<'_, I> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<I: LenIdx> Deref for FrameStringIdx<'_, I> {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> DerefMut for FrameStringIdx<'_, I> {
    #[inline]
    fn deref_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> AsRef<str> for FrameStringIdx<'_, I> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> AsRef<[u8]> for FrameStringIdx<'_, I> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<I: LenIdx> Borrow<str> for FrameStringIdx<'_, I> {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl<I: LenIdx> BorrowMut<str> for FrameStringIdx<'_, I> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut str {
        self.as_mut_str()
    }
}

impl<I: LenIdx> fmt::Debug for FrameStringIdx<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx> fmt::Display for FrameStringIdx<'_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl<I: LenIdx, J: LenIdx> PartialEq<FrameStringIdx<'_, J>> for FrameStringIdx<'_, I> {
    #[inline]
    fn eq(&self, other: &FrameStringIdx<'_, J>) -> bool {
        self.as_str() == other.as_str()
    }
}

impl<I: LenIdx> Eq for FrameStringIdx<'_, I> {}

impl<I: LenIdx> PartialEq<str> for FrameStringIdx<'_, I> {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl<I: LenIdx> PartialEq<&str> for FrameStringIdx<'_, I> {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl<I: LenIdx> PartialEq<FrameStringIdx<'_, I>> for str {
    #[inline]
    fn eq(&self, other: &FrameStringIdx<'_, I>) -> bool {
        self == other.as_str()
    }
}

impl<I: LenIdx> PartialEq<FrameStringIdx<'_, I>> for &str {
    #[inline]
    fn eq(&self, other: &FrameStringIdx<'_, I>) -> bool {
        *self == other.as_str()
    }
}

impl<I: LenIdx> PartialOrd for FrameStringIdx<'_, I> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<I: LenIdx> Ord for FrameStringIdx<'_, I> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

/// Hashes as its `str` does, so a map keyed by `FrameString` is looked up by `&str`
/// (`Borrow<str>`).
impl<I: LenIdx> Hash for FrameStringIdx<'_, I> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

/// A [`FrameStringIdx`] lent with its arena for one write ([`FrameStringIdx::sink`]): blaze-text's
/// `Put` for arena text. Two words; made for a call and dropped after it.
pub struct FrameSink<'s, 'a, I: LenIdx = u32> {
    string: &'s mut FrameStringIdx<'a, I>,
    arena: Arena<'a>,
}

impl<'a, I: LenIdx> FrameSink<'_, 'a, I> {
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

impl<I: LenIdx> fmt::Debug for FrameSink<'_, '_, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FrameSink").field(&self.string.as_str()).finish()
    }
}

/// `core::fmt` too (`write!(s.sink(&arena), ..)`), for code not yet on blaze-text.
impl<I: LenIdx> fmt::Write for FrameSink<'_, '_, I> {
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
    assert!(size_of::<SmallFrameString<'static>>() == 12);
    assert!(size_of::<Option<SmallFrameString<'static>>>() == 12);
    assert!(size_of::<(u32, SmallFrameString<'static>)>() == 16);
    assert!(size_of::<LargeFrameString<'static>>() == 24);
    assert!(size_of::<Option<LargeFrameString<'static>>>() == 24);
    assert!(size_of::<FrameSink<'static, 'static>>() == 16);
};

#[cfg(test)]
mod tests {
    use core::{
        alloc::{AllocError, Allocator, Layout},
        cell::Cell,
        fmt::Write as _,
        hash::{Hash, Hasher},
        mem::size_of,
        ptr::NonNull,
    };

    use super::*;
    use crate::{BumpAlloc, Erased, FixedString, Inline, brand::Arena};

    struct TrackDeallocBump<'a, const N: usize> {
        inline: &'a Inline<N>,
        deallocs: &'a Cell<usize>,
    }

    // SAFETY: delegates allocation to `&Inline<N>`, which is bulk-reclaimed on drop; `deallocate`
    // only increments a counter so tests can assert `FrameString` never calls it.
    unsafe impl<const N: usize> Allocator for TrackDeallocBump<'_, N> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            (&self.inline).allocate(layout)
        }

        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
            self.deallocs.set(self.deallocs.get() + 1);
        }
    }

    // SAFETY: backed by `&Inline<N>`, which reclaims all allocations in bulk when dropped.
    unsafe impl<const N: usize> BumpAlloc for TrackDeallocBump<'_, N> {}

    struct SimpleHasher(u64);

    impl Hasher for SimpleHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(0x0100_0000_01B3) ^ u64::from(b);
            }
        }
    }

    fn hash_of<T: Hash + ?Sized>(val: &T) -> u64 {
        let mut h = SimpleHasher(0xCBF2_9CE4_8422_2325);
        val.hash(&mut h);
        h.finish()
    }

    #[test]
    fn frame_string_widths_ops_sink_and_zero_deallocs() {
        assert_eq!(size_of::<FrameString<'_>>(), 16);
        assert_eq!(size_of::<Option<FrameString<'_>>>(), 16);
        assert_eq!(size_of::<SmallFrameString<'_>>(), 12);
        assert_eq!(size_of::<Option<SmallFrameString<'_>>>(), 12);
        assert_eq!(size_of::<(u32, SmallFrameString<'_>)>(), 16);
        assert_eq!(size_of::<LargeFrameString<'_>>(), 24);
        assert_eq!(size_of::<Option<LargeFrameString<'_>>>(), 24);
        assert_eq!(size_of::<FrameSink<'_, '_>>(), 16);

        let inline = Inline::<4096>::new();
        let deallocs = Cell::new(0usize);
        {
            let erased = Erased::new(TrackDeallocBump { inline: &inline, deallocs: &deallocs });
            let arena = Arena::of_frame(&erased);

            let mut s = FrameString::from_str_in(&arena, "alpha");
            assert_eq!(s.try_push(&arena, '-'), Ok(()));
            assert_eq!(s.try_push_str(&arena, "βγδ"), Ok(()));
            assert_eq!(s, "alpha-βγδ");
            assert_eq!("alpha-βγδ", s);
            assert_eq!(hash_of(&s), hash_of(s.as_str()));

            let mut disp = FixedString::<64>::new();
            assert!(write!(&mut disp, "{s}").is_ok());
            assert_eq!(disp.as_str(), "alpha-βγδ");

            let copy = s.clone_in(&arena);
            assert_eq!(s, copy);
            assert_eq!(s.cmp(&copy), Ordering::Equal);

            assert_eq!(s.pop(), Some('δ'));
            assert!(s < copy);
            s.clear();
            assert!(s.is_empty());

            let bytes = copy.into_bytes();
            assert_eq!(bytes.as_slice(), "alpha-βγδ".as_bytes());

            // SmallFrameString supports sink, into_str, cross-width eq, and refuses u16 overflow.
            let mut small = SmallFrameString::from_str_in(&arena, "hi");
            assert!(write!(&mut small.sink(&arena), "-{}", 42).is_ok());
            let large = LargeFrameString::from_str_in(&arena, "hi-42");
            assert_eq!(small, large);
            assert_eq!(small.into_str(), "hi-42");

            let small_err =
                SmallFrameString::try_with_capacity_in(&arena, usize::from(u16::MAX) + 1);
            assert!(matches!(small_err, Err(AllocFailure::CapacityOverflow { .. })));
        }
        assert_eq!(deallocs.get(), 0);
    }
}
