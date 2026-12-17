//! The byte sink every writer here fills: blaze-text's [`Put`] into a vector in a named
//! allocator, a refusal kept (and every later write dropped) rather than a panic, and reported
//! once by [`Bytes::finish`].

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, Vec, cap};
use blaze_text::{Put, Writes};

pub(crate) struct Bytes<'a> {
    buf: Vec<u8, Alloc<'a>>,
    status: Result<(), AllocFailure>,
}

impl<'a> Bytes<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Bytes<'a> {
        Bytes { buf: Vec::new_in(alloc), status: Ok(()) }
    }

    /// `bytes` at the end, unless an earlier write was refused.
    pub(crate) fn raw(&mut self, bytes: &[u8]) {
        if self.status.is_ok() {
            self.status = self.buf.try_extend_from_slice(bytes);
        }
    }

    /// The bytes, or the first refusal.
    pub(crate) fn finish(self) -> Result<Vec<u8, Alloc<'a>>, AllocFailure> {
        self.status?;
        Ok(self.buf)
    }
}

impl Put for Bytes<'_> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.raw(text.as_bytes());
    }
}

/// Borrow the writer's guarded buffer for the duration of a text pass.
pub(crate) struct ScratchBytes<'b, 's> {
    buf: &'b mut cap::Vec<u8>,
    alloc: Alloc<'s>,
    status: Result<(), AllocFailure>,
}

impl<'b, 's> ScratchBytes<'b, 's> {
    pub(crate) fn new(buf: &'b mut cap::Vec<u8>, alloc: Alloc<'s>) -> Self {
        Self { buf, alloc, status: Ok(()) }
    }

    pub(crate) fn finish(self) -> Result<(), AllocFailure> {
        self.status
    }
}

impl Put for ScratchBytes<'_, '_> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        if self.status.is_ok() {
            self.status = with alloc = self.alloc { self.buf.try_extend_from_slice(text.as_bytes()) };
        }
    }
}

#[inline]
pub(crate) fn canon(x: f64) -> f64 {
    if x == 0.0 { 0.0 } else { x }
}

/// Write XML 1.0 text, replacing disallowed characters with spaces.
pub(crate) fn xml_escape(text: &str, out: &mut impl Put) {
    for c in text.chars() {
        let escaped = match c {
            '&' => "&amp;",
            '<' => "&lt;",
            '>' => "&gt;",
            '"' => "&quot;",
            '\'' => "&apos;",
            '\0'..='\x08' | '\x0b' | '\x0c' | '\x0e'..='\x1f' | '\u{fffe}' | '\u{ffff}' => " ",
            c => {
                out.char(c);
                continue;
            }
        };
        out.str(escaped);
    }
}
