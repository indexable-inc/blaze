// Follows `src/tools/rustfmt/src/emitter/checkstyle/xml.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::fmt::{self, Display};

/// Convert special characters into XML entities.
/// This is needed for checkstyle output.
pub(super) struct XmlEscaped<'a>(pub(super) &'a str);

impl<'a> Display for XmlEscaped<'a> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for char in self.0.chars() {
            match char {
                '<' => write!(formatter, "&lt;"),
                '>' => write!(formatter, "&gt;"),
                '"' => write!(formatter, "&quot;"),
                '\'' => write!(formatter, "&apos;"),
                '&' => write!(formatter, "&amp;"),
                // XML normalizes literal attribute whitespace to spaces.
                '\t' | '\n' | '\r' => write!(formatter, "&#{};", u32::from(char)),
                // XML 1.0 forbids these scalars even in character references.
                '\0'..='\u{1f}' | '\u{fffe}' | '\u{ffff}' => formatter.write_str("\u{fffd}"),
                _ => write!(formatter, "{char}"),
            }?;
        }

        Ok(())
    }
}
