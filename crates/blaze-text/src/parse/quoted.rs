//! Quoted string unescaping with zero-stored-allocator `using alloc: Alloc<'_>` capability.
//!
//! Kept in a separate file gated behind `#[cfg(not(blaze_stage0_rustc))]` so the one-time
//! Stage-0 `rustc` bootstrap never parses Blaze's `using` clause syntax.

use blaze_own::cap::String as CapString;
use blaze_own::{Alloc, Arena, Bump, DropWith, ParseIn};

use super::{FromHexAscii, ParseError, digit_value, quoted_span};

/// A quoted string's text: borrowed from the input when it had no escape, else owned with zero
/// stored allocator (`blaze_own::cap::String`).
#[blaze::linear]
pub enum Unquoted<'a> {
    Borrowed(&'a str),
    Owned(CapString),
}

impl Unquoted<'_> {
    pub fn as_str(&self) -> &str {
        match self {
            Unquoted::Borrowed(text) => text,
            Unquoted::Owned(text) => text.as_str(),
        }
    }

    pub fn is_borrowed(&self) -> bool {
        matches!(self, Unquoted::Borrowed(_))
    }

    /// Releases any owned buffer via the active `using alloc: Alloc<'_>` capability.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Unquoted::Borrowed(_) => {}
            Unquoted::Owned(text) => text.free(),
        }
    }

    /// Consumes the value without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        match self {
            Unquoted::Borrowed(_) => {}
            Unquoted::Owned(text) => text.drop_in_bump(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Unquoted<'_> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            Unquoted::Borrowed(_) => {}
            Unquoted::Owned(text) => text.drop_with(cx),
        }
    }
}

impl<'a> DropWith<Bump<'a>> for Unquoted<'_> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        match self {
            Unquoted::Borrowed(_) => {}
            Unquoted::Owned(text) => text.drop_with(cx),
        }
    }
}

impl<'a> DropWith<Arena<'a>> for Unquoted<'_> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        match self {
            Unquoted::Borrowed(_) => {}
            Unquoted::Owned(text) => text.drop_with(cx),
        }
    }
}

fn unescape_into(body: &str, first: usize, out: &mut CapString) -> Result<(), ParseIn<ParseError>>
using alloc: Alloc<'_>
{
    let bad = |at: usize| ParseIn::Invalid(ParseError { at, expected: "an escape (`\\n \\r \\t \\\\ \\0 \\\" \\' \\xNN \\u{N}`)" });
    let prefix = body.get(1..first).ok_or_else(|| bad(first))?;
    out.try_push_str(prefix).map_err(ParseIn::Refused)?;
    let mut i = first;
    let bytes = body.as_bytes();
    while i < body.len() {
        if bytes.get(i) != Some(&b'\\') {
            let tail = body.get(i..).ok_or_else(|| bad(i))?;
            let run = tail.split_once('\\').map_or(tail, |(run, _)| run);
            out.try_push_str(run).map_err(ParseIn::Refused)?;
            i += run.len();
            continue;
        }
        let simple = match bytes.get(i + 1) {
            Some(b'n') => Some('\n'),
            Some(b'r') => Some('\r'),
            Some(b't') => Some('\t'),
            Some(b'\\') => Some('\\'),
            Some(b'0') => Some('\0'),
            Some(b'"') => Some('"'),
            Some(b'\'') => Some('\''),
            Some(_) | None => None,
        };
        if let Some(c) = simple {
            out.try_push(c).map_err(ParseIn::Refused)?;
            i += 2;
            continue;
        }
        match bytes.get(i + 1) {
            Some(b'x') => {
                let hex = body.get(i + 2..i + 4).ok_or_else(|| bad(i))?;
                let value = u8::from_str_radix_ascii(hex).filter(|&v| v < 0x80).ok_or_else(|| bad(i))?;
                out.try_push(char::from(value)).map_err(ParseIn::Refused)?;
                i += 4;
            }
            Some(b'u') if bytes.get(i + 2) == Some(&b'{') => {
                let (hex, tail) = body.get(i + 3..).and_then(|s| s.split_once('}')).ok_or_else(|| bad(i))?;
                if hex.is_empty() {
                    return Err(bad(i));
                }
                // Rust permits underscores after the first digit. Only the
                // six hex digits count toward the 24-bit accumulator bound.
                let mut code = 0u32;
                let mut digits = 0;
                for (offset, byte) in hex.bytes().enumerate() {
                    if byte == b'_' && digits != 0 {
                        continue;
                    }
                    let digit = digit_value(byte, 16).ok_or_else(|| {
                        let expected = if offset == 0 { "a digit" } else { "a hexadecimal digit" };
                        ParseIn::Invalid(ParseError { at: i + 3 + offset, expected })
                    })?;
                    if digits == 6 {
                        return Err(bad(i));
                    }
                    code = (code << 4) | u32::from(digit);
                    digits += 1;
                }
                let c = char::from_u32(code).ok_or_else(|| bad(i))?;
                out.try_push(c).map_err(ParseIn::Refused)?;
                i = body.len() - tail.len();
            }
            Some(_) | None => return Err(bad(i)),
        }
    }
    Ok(())
}

/// A `"`-quoted string with Rust's escapes (`\n \r \t \\ \0 \" \' \xNN \u{N..}`, the forms
/// [`Writes::escaped`](crate::Writes::escaped) writes): borrowed when it has none, else
/// unescaped into a zero-stored-allocator [`CapString`] via `using alloc: Alloc<'_>`.
pub fn parse_quoted<'a>(text: &'a str) -> Result<(Unquoted<'a>, &'a str), ParseIn<ParseError>>
using alloc: Alloc<'_>
{
    let (close, escape) = quoted_span(text).map_err(ParseIn::Invalid)?;
    let rest = &text[close + 1..];
    let Some(first) = escape else {
        return Ok((Unquoted::Borrowed(&text[1..close]), rest));
    };
    let mut out = CapString::try_with_capacity(close - 1).map_err(ParseIn::Refused)?;
    match unescape_into(&text[..close], first, &mut out) {
        Ok(()) => Ok((Unquoted::Owned(out), rest)),
        Err(err) => {
            out.free();
            Err(err)
        }
    }
}
