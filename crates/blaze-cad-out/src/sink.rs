//! The byte sink every writer here fills: blaze-text's [`Put`] into a vector in a named
//! allocator, a refusal kept (and every later write dropped) rather than a panic, and reported
//! once by [`Bytes::finish`].

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, Vec, cap};
use blaze_text::{Put, Writes};

/// Writers borrow guarded storage. Only the standalone PNG benchmark
/// requires an allocator-carrying result.
enum Buffer<'b, 'a> {
    Guarded(&'b mut cap::Vec<u8>, Alloc<'a>),
    Legacy(&'b mut Vec<u8, Alloc<'a>>),
}

pub(crate) struct Bytes<'b, 'a> {
    buf: Buffer<'b, 'a>,
    status: Result<(), AllocFailure>,
}

impl<'b, 'a> Bytes<'b, 'a> {
    pub(crate) fn new(buf: &'b mut cap::Vec<u8>, alloc: Alloc<'a>) -> Self {
        Self { buf: Buffer::Guarded(buf, alloc), status: Ok(()) }
    }

    pub(crate) fn legacy(buf: &'b mut Vec<u8, Alloc<'a>>) -> Self {
        Self { buf: Buffer::Legacy(buf), status: Ok(()) }
    }

    pub(crate) fn reserve(&mut self, size: usize) -> Result<(), AllocFailure> {
        match &mut self.buf {
            Buffer::Guarded(buf, alloc) => with alloc = *alloc { buf.try_reserve_exact(size) },
            Buffer::Legacy(buf) => buf.try_reserve_exact(size),
        }
    }

    pub(crate) fn raw(&mut self, bytes: &[u8]) {
        if self.status.is_ok() {
            self.status = match &mut self.buf {
                Buffer::Guarded(buf, alloc) => with alloc = *alloc { buf.try_extend_from_slice(bytes) },
                Buffer::Legacy(buf) => buf.try_extend_from_slice(bytes),
            };
        }
    }

    pub(crate) fn finish(self) -> Result<(), AllocFailure> {
        self.status
    }
}

impl Put for Bytes<'_, '_> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        self.raw(text.as_bytes());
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
