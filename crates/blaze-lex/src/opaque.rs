//! The body skipper supplies its exact Rust cursor for expression tokens.

use core::num::NonZeroUsize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Unterminated,
    TooManyHashes,
    DepthLimit,
    NoProgress,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Literal {
    pub(crate) len: usize,
    pub(crate) error: Option<Error>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Literal>() == 16);

fn regex_literal(bytes: &[u8]) -> Option<Literal> {
    if !bytes.starts_with(b"re") {
        return None;
    }
    let mut quote = 2;
    while bytes.get(quote) == Some(&b'#') {
        quote += 1;
    }
    if bytes.get(quote) != Some(&b'"') {
        return None;
    }
    let hashes = bytes.get(2..quote)?;
    let error = (hashes.len() > 255).then_some(Error::TooManyHashes);
    let mut at = quote + 1;
    // A failed comparison examines only hashes up to the next non-hash,
    // so even a long delimiter with many partial matches costs linear time.
    while let Some(offset) = bytes.get(at..)?.iter().position(|&b| b == b'"') {
        at += offset + 1;
        if bytes.get(at..)?.starts_with(hashes) {
            return Some(Literal { len: at + hashes.len(), error });
        }
    }
    Some(Literal { len: bytes.len(), error: error.or(Some(Error::Unterminated)) })
}

// One frame per f-string. Ordinary brace nesting only increments a counter
// bounded by the number of bytes consumed in that frame.
#[derive(Clone, Copy)]
enum Frame {
    Text,
    Expression(NonZeroUsize),
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Frame>() == 8);

const MAX_STRINGS: usize = 128;

/// At a token boundary in 2021 or later, recognize f-strings and (from
/// 2024) raw regexes. The cursor must report the full byte length of one
/// Rust token. On an incomplete scan, keep the unresolved suffix opaque.
pub(crate) fn scan(text: &str, regex: bool, mut token_len: impl FnMut(&str) -> usize) -> Option<Literal> {
    let bytes = text.as_bytes();
    if !bytes.starts_with(b"f\"") {
        return if regex { regex_literal(bytes) } else { None };
    }
    let incomplete = |error| Some(Literal {
        len: bytes.len(),
        error: Some(error),
    });
    let mut frames = [Frame::Text; MAX_STRINGS];
    let mut top = 0;
    let mut at = 2;
    let mut error = None;
    while let Some(&byte) = bytes.get(at) {
        let Some(frame) = frames.get_mut(top) else {
            return incomplete(Error::DepthLimit);
        };
        match *frame {
            Frame::Text => match byte {
                b'\\' if bytes.get(at + 1..at + 3) == Some(b"u{") => {
                    at += 3;
                    while bytes.get(at).is_some_and(|&b| !matches!(b, b'}' | b'"')) {
                        at += 1;
                    }
                    if bytes.get(at) == Some(&b'}') {
                        at += 1;
                    }
                }
                b'\\' => at = (at + 2).min(bytes.len()),
                b'"' => {
                    at += 1;
                    if top == 0 {
                        return Some(Literal { len: at, error });
                    }
                    top -= 1;
                }
                b'{' | b'}' if bytes.get(at + 1) == Some(&byte) => at += 2,
                b'{' => {
                    *frame = Frame::Expression(NonZeroUsize::MIN);
                    at += 1;
                }
                _ => at += 1,
            },
            Frame::Expression(depth) => match byte {
                b'{' => {
                    let Some(next) = depth.get().checked_add(1).and_then(NonZeroUsize::new) else {
                        return incomplete(Error::DepthLimit);
                    };
                    *frame = Frame::Expression(next);
                    at += 1;
                }
                b'}' => {
                    *frame = NonZeroUsize::new(depth.get() - 1).map_or(Frame::Text, Frame::Expression);
                    at += 1;
                }
                // Match outer token recovery. The parser splits k#ident even
                // when it diagnoses the forced keyword. Only before 2024
                // (the regex gate) does it also split a guarded prefix.
                b'k' if bytes.get(at + 1) == Some(&b'#') => at += 1,
                b'#' if !regex => at += 1,
                b'f' if bytes.get(at + 1) == Some(&b'"') => {
                    top += 1;
                    let Some(next) = frames.get_mut(top) else {
                        return incomplete(Error::DepthLimit);
                    };
                    *next = Frame::Text;
                    at += 2;
                }
                _ => {
                    let Some(rest) = text.get(at..) else {
                        return incomplete(Error::NoProgress);
                    };
                    if regex && byte == b'r' {
                        if let Some(literal) = regex_literal(rest.as_bytes()) {
                            error = error.or(literal.error);
                            at += literal.len;
                            continue;
                        }
                    }
                    let len = token_len(rest);
                    if len == 0 || !rest.is_char_boundary(len) {
                        return incomplete(Error::NoProgress);
                    }
                    at += len;
                }
            },
        }
    }
    incomplete(Error::Unterminated)
}

#[cfg(test)]
mod tests {
    use super::{Error, MAX_STRINGS, scan};

    #[test]
    fn expression_prefixes_follow_outer_token_recovery() {
        let token_len = |rest: &str| {
            let mut cursor = rustc_lexer::Cursor::new(rest, rustc_lexer::FrontmatterAllowed::No);
            cursor.advance_token();
            rest.len() - cursor.as_str().len()
        };
        let forced = r##"f"{k#re#"x"}"#}""##;
        let guarded = r##"f"{#"}"}""##;
        for (text, regex, end) in [
            (forced, true, forced.len()),
            (guarded, false, guarded.len()),
            (guarded, true, guarded.len() - 2),
        ] {
            let Some(literal) = scan(text, regex, token_len) else {
                panic!("expected a literal in {text:?} with regex={regex}");
            };
            assert_eq!(literal.error, None);
            assert_eq!(literal.len, end);
        }
    }

    #[test]
    fn interpolation_rejects_invalid_cursor_progress() {
        let text = "f\"{é}\"";
        for len in [0, 1, usize::MAX] {
            let Some(literal) = scan(text, true, |_| len) else {
                panic!("expected an interpolated literal for token length {len}");
            };
            assert_eq!(literal.error, Some(Error::NoProgress));
            assert_eq!(literal.len, text.len());
        }
    }

    #[test]
    fn nested_strings_stop_at_the_frame_limit() {
        let mut bytes = [0; MAX_STRINGS * 3 + 2];
        for frame in bytes.chunks_exact_mut(3) {
            frame.copy_from_slice(b"f\"{");
        }
        bytes[MAX_STRINGS * 3..].copy_from_slice(b"f\"");
        let Ok(text) = core::str::from_utf8(&bytes) else {
            panic!("nested string fixture must be ASCII");
        };
        let Some(literal) = scan(text, true, |_| unreachable!()) else {
            panic!("expected a nested interpolated literal");
        };
        assert_eq!(literal.error, Some(Error::DepthLimit));
        assert_eq!(literal.len, text.len());
    }
}
