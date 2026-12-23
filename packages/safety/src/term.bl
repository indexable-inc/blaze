//! Borrowed UTF-8 prefixes and allocation-free terminal output.
#![forbid(unsafe_code)]

use core::fmt::{self, Write};
use core::iter::FusedIterator;

use blaze_terminal::ansi::{EscapeMode, scan_escape_len};

/// Longest prefix within the byte budget. At most three continuation bytes
/// separate the requested end from the preceding character boundary.
pub fn truncate_utf8(s: &str, max_bytes: usize) -> &str {
    let mut end = max_bytes.min(s.len());
    while end > 0 {
        if let Some(prefix) = s.get(..end) {
            return prefix;
        }
        end -= 1;
    }
    ""
}

/// A borrowed view whose display omits terminal controls and escape sequences.
#[derive(Clone, Copy)]
pub struct SanitizedTermStr<'a>(&'a str);

/// Strip C0, DEL, C1, escape sequences and terminal control strings lazily.
/// An unterminated control string consumes the remaining input.
pub fn sanitize_term_str(s: &str) -> SanitizedTermStr<'_> {
    SanitizedTermStr(s)
}

impl<'a> SanitizedTermStr<'a> {
    /// Iterate over the same printable text emitted by Display.
    pub fn iter(&self) -> SanitizedTermIter<'a> {
        SanitizedTermIter { rest: self.0 }
    }
}

impl<'a> IntoIterator for SanitizedTermStr<'a> {
    type Item = char;
    type IntoIter = SanitizedTermIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl fmt::Display for SanitizedTermStr<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for ch in self.iter() {
            f.write_char(ch)?;
        }
        Ok(())
    }
}

/// Single-pass terminal text filter.
pub struct SanitizedTermIter<'a> {
    rest: &'a str,
}

impl Iterator for SanitizedTermIter<'_> {
    type Item = char;

    fn next(&mut self) -> Option<char> {
        loop {
            let mut chars = self.rest.chars();
            let ch = chars.next()?;
            if matches!(ch, '\x1b' | '\u{80}'..='\u{9f}') {
                let len = scan_escape_len(self.rest.as_bytes(), EscapeMode::Sanitize);
                self.rest = self.rest.get(len..)?;
            } else {
                self.rest = chars.as_str();
                if !ch.is_control() {
                    return Some(ch);
                }
            }
        }
    }
}

impl FusedIterator for SanitizedTermIter<'_> {}
