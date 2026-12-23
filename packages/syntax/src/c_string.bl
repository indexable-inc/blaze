use core::ops::Range;
use std::borrow::Cow;

use parser::unescape::{EscapeError, MixedUnit, unescape_c_str};

/// Project high bytes like byte strings for the character-based range API.
pub(crate) fn unescape_c_chars(
    text: &str,
    mut callback: impl FnMut(Range<usize>, Result<char, EscapeError>),
) {
    unescape_c_str(text, |range, result| {
        callback(range, result.map(|unit| match unit {
            MixedUnit::Char(c) => c.get(),
            MixedUnit::HighByte(b) => char::from(b.get()),
        }))
    })
}

/// The value of a C string literal with `text` between its quotes.
pub(crate) fn c_string_value(text: &str, raw: bool) -> Result<Cow<'_, [u8]>, EscapeError> {
    // alloc: grown only once an escape makes the value differ from the text.
    let mut buf = Vec::new();
    let mut prev_end = 0;
    let mut has_error = None;
    let extend_unit = |buf: &mut Vec<u8>, unit: MixedUnit| match unit {
        MixedUnit::Char(c) => buf.extend(c.get().encode_utf8(&mut [0; 4]).as_bytes()),
        MixedUnit::HighByte(b) => buf.push(b.get()),
    };
    let mut emit = |char_range: Range<usize>, unescaped: Result<MixedUnit, EscapeError>| match (unescaped, buf.capacity() == 0) {
        (Ok(u), false) => extend_unit(&mut buf, u),
        (Ok(MixedUnit::Char(c)), true)
            if char_range.len() == c.get().len_utf8() && char_range.start == prev_end => {
            prev_end = char_range.end
        }
        (Ok(u), true) => {
            buf.reserve_exact(text.len());
            buf.extend(&text.as_bytes()[..prev_end]);
            extend_unit(&mut buf, u);
        }
        (Err(e), _) if e.is_fatal() => has_error = Some(e),
        // A warning about a line continuation, which gives no character.
        (Err(_), _) => {}
    };
    if raw {
        parser::unescape::check_raw_c_str(text, |range, value| emit(range, value.map(MixedUnit::Char)));
    } else {
        unescape_c_str(text, emit);
    }

    match (has_error, buf.capacity() == 0) {
        (Some(e), _) => Err(e),
        (None, true) => Ok(Cow::Borrowed(&text.as_bytes()[..prev_end])),
        (None, false) => Ok(Cow::Owned(buf)),
    }
}
