//! [`Put`]: where text goes. Four sinks: blaze-own's [`String<A>`] (grows in the allocator it
//! names), its `FrameSink` (a `FrameString` lent with the arena it grows in), blaze-own's
//! [`FixedString<N>`] (a fixed stack buffer that refuses when full) and
//! [`Count`] (measures only, so a buffer is sized exactly before it is filled).

use core::alloc::Allocator;

use blaze_own::{Arena, FixedString, FrameSink, FrameString, String};

/// A sink of UTF-8 text. A writer never fails at the call: a sink that can run out
/// ([`FixedString`]) remembers that it did and says so when it is read.
pub trait Put {
    /// `text` at the end.
    fn put_str(&mut self, text: &str);

    /// One ASCII byte at the end.
    ///
    /// # Panics
    ///
    /// When `byte` is not ASCII (a bug at the caller: half a character is not text). For a
    /// literal byte the check folds away.
    #[inline]
    fn put_byte(&mut self, byte: u8) {
        assert!(byte.is_ascii(), "blaze_text::Put::put_byte: 0x{byte:02x} is not ASCII");
        let one = [byte];
        match core::str::from_utf8(&one) {
            Ok(text) => self.put_str(text),
            Err(_) => unreachable!("an ASCII byte is UTF-8"),
        }
    }

    /// Room for `additional` more bytes, where the sink has a notion of room; a hint.
    #[inline]
    fn reserve(&mut self, additional: usize) {
        let _ = additional;
    }

    /// Whether debug forms written here take `{:#?}`'s multi-line layout: false for a plain
    /// sink, true inside [`crate::Writes::debug_pretty`] and a `{:#?}` bridge, and inside each
    /// field of a pretty form (where the sink also indents). As `Formatter::alternate` reaches
    /// every nested `Debug`, this reaches every nested [`crate::Writes::debug`].
    #[inline]
    fn pretty(&self) -> bool {
        false
    }
}

impl<P: Put + ?Sized> Put for &mut P {
    #[inline]
    fn pretty(&self) -> bool {
        (**self).pretty()
    }

    #[inline]
    fn put_str(&mut self, text: &str) {
        (**self).put_str(text);
    }

    #[inline]
    fn put_byte(&mut self, byte: u8) {
        (**self).put_byte(byte);
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        (**self).reserve(additional);
    }
}

/// Grows in its allocator; an allocator that refuses panics with blaze-own's `AllocFailure`,
/// as `push_str` does (a `Count` first, then `try_reserve`, is the form that cannot).
impl<A: Allocator> Put for String<A> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }

    #[inline]
    fn put_byte(&mut self, byte: u8) {
        assert!(byte.is_ascii(), "blaze_text::Put::put_byte: 0x{byte:02x} is not ASCII");
        self.push(char::from(byte));
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        String::reserve(self, additional);
    }
}

/// A [`FrameString`](blaze_own::FrameString) lent with its arena (`FrameString::sink`): grows
/// in the arena, an arena that refuses panicking with blaze-own's `AllocFailure` naming it, as
/// `String<A>`'s does.
impl Put for blaze_own::FrameSink<'_, '_> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }

    #[inline]
    fn put_byte(&mut self, byte: u8) {
        assert!(byte.is_ascii(), "blaze_text::Put::put_byte: 0x{byte:02x} is not ASCII");
        // One ASCII byte is one character of one byte.
        self.push_str(char::from(byte).encode_utf8(&mut [0; 4]));
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        blaze_own::FrameSink::reserve(self, additional);
    }
}

/// An [`UnmanagedString`](blaze_own::UnmanagedString) lent with its `&BrandedAlloc`
/// (`UnmanagedString::sink`): grows in the branded allocator with zero stored allocator.
impl<A: core::alloc::Allocator, I: blaze_own::LenIdx> Put for blaze_own::UnmanagedSink<'_, '_, A, I> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }

    #[inline]
    fn put_byte(&mut self, byte: u8) {
        assert!(byte.is_ascii(), "blaze_text::Put::put_byte: 0x{byte:02x} is not ASCII");
        self.push_str(char::from(byte).encode_utf8(&mut [0; 4]));
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        blaze_own::UnmanagedSink::reserve(self, additional);
    }
}

/// Up to `N` bytes on the stack. A write that does not fit is refused whole, and every later
/// write too (the refusal is sticky until `clear`), so the text is never a silently cut one;
/// `FixedString::text` gives it, or the `Overflow` with the bytes all writes wanted.
impl<const N: usize> Put for FixedString<N> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        // The refusal and the count are kept inside; `text()` reports them.
        let _ = self.try_push_str(text);
    }
}

/// Counts what would be written: bytes (to size a buffer) and characters (to pad a column).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Count {
    pub bytes: usize,
    pub chars: usize,
}

impl Count {
    pub const fn new() -> Count {
        Count { bytes: 0, chars: 0 }
    }
}

impl Put for Count {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.bytes += text.len();
        // A character starts at every byte that is not a continuation byte.
        self.chars += text.bytes().filter(|&b| b & 0xC0 != 0x80).count();
    }

    #[inline]
    fn put_byte(&mut self, _byte: u8) {
        self.bytes += 1;
        self.chars += 1;
    }
}

/// A string in `alloc` from one chain of writers, so a format site is one expression:
/// `text_in(alloc, |out| out.str("x = ").int(x))` (`alloc` the caller's frame or handed `Alloc`). It grows as it is written; for one
/// allocation at the exact size, [`text_exact_in`].
#[inline]
pub fn text_in<A: Allocator>(alloc: A, write: impl for<'o> FnOnce(&'o mut String<A>) -> &'o mut String<A>) -> String<A> {
    let mut out = String::new_in(alloc);
    write(&mut out);
    out
}

/// A string in `alloc` from one chain of writers, allocated once at its exact size: the chain
/// is run twice, first into a [`Count`], then into a string of that capacity. For a string
/// that is kept (a key, a record's text), where `text_in`'s growth would leave slack.
#[inline]
pub fn text_exact_in<A: Allocator>(alloc: A, write: impl for<'o> Fn(&'o mut dyn Put) -> &'o mut dyn Put) -> String<A> {
    let mut count = Count::new();
    write(&mut count);
    let mut out = String::with_capacity_in(count.bytes, alloc);
    write(&mut out);
    out
}

/// A [`FrameString`] in the arena from one chain of writers, still growable:
/// `frame_text_in(&arena, |out| out.str("x = ").int(x))`. The arena twin of [`text_in`], the
/// same writers ([`crate::Writes`]); a refusing arena panics naming it, as `push_str` does. A
/// string grown alone at the arena's newest block takes its final size in place (blaze-own's
/// `Arena` point 1), so it leaves no copies behind, only the last doubling's slack.
#[inline]
#[track_caller]
pub fn frame_text_in<'a>(
    arena: &Arena<'a>,
    write: impl for<'o, 's> FnOnce(&'o mut FrameSink<'s, 'a>) -> &'o mut FrameSink<'s, 'a>,
) -> FrameString<'a> {
    let mut text = FrameString::new();
    write(&mut text.sink(arena));
    text
}

/// Finished text in the arena from one chain of writers, a `&'a str` living as long as the
/// arena borrow: `text_in_arena(&arena, |out| out.str(name).byte(b'-').int(n))`.
/// [`frame_text_in`] then [`FrameString::into_str`].
#[inline]
#[track_caller]
pub fn text_in_arena<'a>(
    arena: &Arena<'a>,
    write: impl for<'o, 's> FnOnce(&'o mut FrameSink<'s, 'a>) -> &'o mut FrameSink<'s, 'a>,
) -> &'a str {
    frame_text_in(arena, write).into_str()
}

/// [`text_in_arena`] at the exact size, for text that is kept (a key, a name in a table): the
/// chain is run twice, first into a [`Count`], then into a string of that capacity, so not a
/// byte of slack is left in the arena. The arena twin of [`text_exact_in`].
#[inline]
#[track_caller]
pub fn text_exact_in_arena<'a>(arena: &Arena<'a>, write: impl for<'o> Fn(&'o mut dyn Put) -> &'o mut dyn Put) -> &'a str {
    let mut count = Count::new();
    write(&mut count);
    let mut text = FrameString::with_capacity_in(arena, count.bytes);
    write(&mut text.sink(arena));
    debug_assert_eq!(text.len(), count.bytes, "the chain wrote what it counted");
    text.into_str()
}
