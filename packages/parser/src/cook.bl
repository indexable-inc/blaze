//! rustc's cooking of a `rustc_lexer` literal or doc comment into one of its tokens
//! (`rustc_parse::lexer::Lexer::{cook_lexer_literal, cook_quoted, report_raw_str_error,
//! cook_doc_comment}` and the primary messages of `unescape_error_reporting::
//! emit_unescape_error`), with every error rustc reports on the way. blaze-fmt's and
//! blaze-macro-eval's ports of rustc's lexer both cook through this; each keeps its own tokens
//! and decides what an error does to it.

use core::ops::Range;

use rustc_lexer::{Base, LiteralKind, RawStrError, validate_raw_str};
use crate::Message;
use crate::line_break::{find_byte, is_bare_cr};
#[cfg(doc)]
use crate::line_break::line_comment_text;
use crate::unescape::{EscapeError, Mode, check_for_errors};

/// `rustc_ast::token::LitKind` as rustc's lexer makes it: never `Bool`, and `Err` without the
/// `ErrorGuaranteed`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LitKind {
    Byte,
    Char,
    Integer,
    Float,
    Str,
    StrRaw(u8),
    ByteStr,
    ByteStrRaw(u8),
    CStr,
    CStrRaw(u8),
    Err,
}

/// An error rustc reports while cooking, at `range`: byte offsets from the token's first byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CookError {
    pub range: Range<u32>,
    pub message: Message,
}

impl CookError {
    fn new(range: Range<u32>, message: impl Into<Message>) -> CookError {
        CookError { range, message: message.into() }
    }
}

/// `cook_lexer_literal` for the literal token at the start of `rest` (the text from the
/// token's first byte to the end of the file, which a bad raw string is checked against),
/// `token_len` bytes long with its suffix from `suffix_start`.
///
/// Each error rustc emits and goes on from goes to `report`; the one rustc stops the lexer at
/// (an unterminated literal, a bad raw string) is the `Err`. The symbol is the literal between
/// its quotes, or all of it before the suffix when it has an error, as rustc's is.
pub fn cook_lexer_literal<'s>(
    rest: &'s str,
    token_len: u32,
    suffix_start: u32,
    kind: LiteralKind,
    mut report: impl FnMut(CookError),
) -> Result<(LitKind, &'s str), CookError> {
    let invalid = || CookError::new(0..0, "invalid literal token bounds");
    let token = rest.get(..usize::try_from(token_len).map_err(|_| invalid())?).ok_or_else(invalid)?;
    let end = suffix_start;
    let literal = token.get(..usize::try_from(end).map_err(|_| invalid())?).ok_or_else(invalid)?;
    let unterminated = |terminated: bool, message: &'static str| match terminated {
        true => Ok(()),
        false => Err(CookError::new(0..end, message)),
    };
    let report = &mut report;
    Ok(match kind {
        LiteralKind::Char { terminated } => {
            unterminated(terminated, "unterminated character literal")?;
            cook_quoted(literal, LitKind::Char, Mode::Char, 1, 1, report)?
        }
        LiteralKind::Byte { terminated } => {
            unterminated(terminated, "unterminated byte constant")?;
            cook_quoted(literal, LitKind::Byte, Mode::Byte, 2, 1, report)?
        }
        LiteralKind::Str { terminated } => {
            unterminated(terminated, "unterminated double quote string")?;
            cook_quoted(literal, LitKind::Str, Mode::Str, 1, 1, report)?
        }
        LiteralKind::ByteStr { terminated } => {
            unterminated(terminated, "unterminated double quote byte string")?;
            cook_quoted(literal, LitKind::ByteStr, Mode::ByteStr, 2, 1, report)?
        }
        LiteralKind::CStr { terminated } => {
            unterminated(terminated, "unterminated C string")?;
            cook_quoted(literal, LitKind::CStr, Mode::CStr, 2, 1, report)?
        }
        LiteralKind::RawStr { n_hashes } => match n_hashes {
            Some(n) => {
                let hashes = usize::from(n);
                cook_quoted(literal, LitKind::StrRaw(n), Mode::RawStr, 2 + hashes, 1 + hashes, report)?
            }
            None => return Err(raw_str_error(token, token_len, 1)),
        },
        LiteralKind::RawByteStr { n_hashes } => match n_hashes {
            Some(n) => {
                let hashes = usize::from(n);
                let kind = LitKind::ByteStrRaw(n);
                cook_quoted(literal, kind, Mode::RawByteStr, 3 + hashes, 1 + hashes, report)?
            }
            None => return Err(raw_str_error(token, token_len, 2)),
        },
        LiteralKind::RawCStr { n_hashes } => match n_hashes {
            Some(n) => {
                let hashes = usize::from(n);
                cook_quoted(literal, LitKind::CStrRaw(n), Mode::RawCStr, 3 + hashes, 1 + hashes, report)?
            }
            None => return Err(raw_str_error(token, token_len, 2)),
        },
        LiteralKind::Int { base, empty_int } => {
            let mut kind = LitKind::Integer;
            if empty_int {
                report(CookError::new(0..end, "no valid digits found for number"));
                kind = LitKind::Err;
            } else if matches!(base, Base::Binary | Base::Octal) {
                let radix = if base == Base::Binary { 2 } else { 8 };
                let digits = literal.get(2..).ok_or_else(invalid)?;
                for (idx, c) in digits.char_indices() {
                    if c != '_' && c.to_digit(radix).is_none() {
                        let lo = u32::try_from(2 + idx).map_err(|_| invalid())?;
                        let hi = u32::try_from(2 + idx + c.len_utf8()).map_err(|_| invalid())?;
                        // alloc: error path
                        let message = format!("invalid digit for a base {radix} literal");
                        report(CookError::new(lo..hi, message));
                        kind = LitKind::Err;
                    }
                }
            }
            (kind, literal)
        }
        LiteralKind::Float { base, empty_exponent } => {
            let mut kind = LitKind::Float;
            if empty_exponent {
                report(CookError::new(0..token_len, "expected at least one digit in exponent"));
                kind = LitKind::Err;
            }
            let base = match base {
                Base::Hexadecimal => Some("hexadecimal"),
                Base::Octal => Some("octal"),
                Base::Binary => Some("binary"),
                Base::Decimal => None,
            };
            if let Some(base) = base {
                // alloc: error path
                report(CookError::new(0..end, format!("{base} float literal is not supported")));
                kind = LitKind::Err;
            }
            (kind, literal)
        }
    })
}

/// `cook_quoted`: the literal's contents between `prefix_len` and `postfix_len` bytes of
/// quotes checked for escape errors.
fn cook_quoted<'s>(
    literal: &'s str,
    mut kind: LitKind,
    mode: Mode,
    prefix_len: usize,
    postfix_len: usize,
    report: &mut impl FnMut(CookError),
) -> Result<(LitKind, &'s str), CookError> {
    let invalid = || CookError::new(0..0, "invalid quoted literal bounds");
    let end = literal.len().checked_sub(postfix_len).ok_or_else(invalid)?;
    let content = literal.get(prefix_len..end).ok_or_else(invalid)?;
    check_for_errors(content, mode, |range, err| {
        // clone: a range, two words
        if let Some(message) = escape_message(content, mode, range.clone(), &err) {
            let lo = u32::try_from(prefix_len + range.start);
            let hi = u32::try_from(prefix_len + range.end);
            match (lo, hi) {
                (Ok(lo), Ok(hi)) => report(CookError::new(lo..hi, message)),
                (Err(_), _) | (_, Err(_)) => report(invalid()),
            }
            kind = LitKind::Err;
        }
    });
    // An error keeps the quotes in the symbol, as rustc's does.
    Ok(match kind {
        LitKind::Err => (kind, literal),
        LitKind::Byte | LitKind::Char | LitKind::Integer | LitKind::Float | LitKind::Str
        | LitKind::StrRaw(_) | LitKind::ByteStr | LitKind::ByteStrRaw(_) | LitKind::CStr
        | LitKind::CStrRaw(_) => (kind, content),
    })
}

/// `report_raw_str_error`, always fatal: why the raw string at the start of `rest` (after a
/// `prefix_len`-byte `r` or `br`) is bad.
fn raw_str_error(rest: &str, token_len: u32, prefix_len: u32) -> CookError {
    let message: Message = match validate_raw_str(rest, prefix_len) {
        Err(RawStrError::InvalidStarter { bad_char }) => {
            // alloc: error path
            let mut message = String::from(
                "found invalid character; only `#` is allowed in raw string delimitation: ",
            );
            escaped_char(bad_char, &mut message);
            message.into()
        }
        Err(RawStrError::NoTerminator { .. }) => "unterminated raw string".into(),
        // alloc: error path
        Err(RawStrError::TooManyDelimiters { found }) => format!(
            "too many `#` symbols: raw strings may be delimited by up to 255 `#` symbols, but found {found}"
        )
        .into(),
        Ok(()) => "inconsistent raw string delimiter metadata".into(),
    };
    CookError::new(0..token_len, message)
}

/// `cook_doc_comment`'s errors: one for each bare CR in `content` (the comment after its
/// `///`, `//!`, `/**` or `/*!`; a line comment's through [`line_comment_text`], so its break's
/// CR is not in it), at its offset in `content`. The CR of a CR LF is a line break, no error
/// (crate::line_break).
pub fn doc_comment_errors(content: &str, block: bool, mut report: impl FnMut(CookError)) {
    let message = match block {
        true => "bare CR not allowed in block doc-comment",
        false => "bare CR not allowed in doc-comment",
    };
    let bytes = content.as_bytes();
    let mut at = 0usize;
    while let Some(rel) = find_byte(&bytes[at..], b'\r') {
        let idx = at + rel;
        if is_bare_cr(&bytes[idx..]) {
            let Ok(end) = u32::try_from(idx + 1) else {
                report(CookError::new(0..0, "doc comment exceeds u32 byte offsets"));
                return;
            };
            report(CookError::new(end - 1..end, message));
        }
        at = idx + 1;
    }
}

/// `escaped_char`: a character as rustc's messages show it.
pub fn escaped_char(c: char, out: &mut String) {
    match c {
        '\u{20}'..='\u{7e}' => out.push(c),
        _ => out.extend(c.escape_default()),
    }
}

/// The primary message `emit_unescape_error` emits for `error` at `range` of `lit` (the
/// literal between its quotes), or `None` for the two that are warnings.
pub fn escape_message(
    lit: &str,
    mode: Mode,
    range: Range<usize>,
    error: &EscapeError,
) -> Option<String> {
    let last_char = || lit.get(range.clone())?.chars().next_back();
    // The message, and the character it ends with between backquotes.
    let (head, shown): (&str, Option<char>) = match error {
        EscapeError::LoneSurrogateUnicodeEscape | EscapeError::OutOfRangeUnicodeEscape => {
            ("invalid unicode character escape", None)
        }
        EscapeError::MoreThanOneChar => ("character literal may only contain one codepoint", None),
        EscapeError::EscapeOnlyChar => match mode {
            Mode::Byte => ("byte constant must be escaped: ", last_char()),
            Mode::Char | Mode::Str | Mode::RawStr | Mode::ByteStr | Mode::RawByteStr
            | Mode::CStr | Mode::RawCStr => ("character constant must be escaped: ", last_char()),
        },
        EscapeError::BareCarriageReturn => match mode.in_double_quotes() {
            true => ("bare CR not allowed in string, use `\\r` instead", None),
            false => ("character constant must be escaped: `\\r`", None),
        },
        EscapeError::BareCarriageReturnInRawString => ("bare CR not allowed in raw string", None),
        EscapeError::InvalidEscape => match mode {
            Mode::Byte | Mode::ByteStr => ("unknown byte escape: ", last_char()),
            Mode::Char | Mode::Str | Mode::RawStr | Mode::RawByteStr | Mode::CStr
            | Mode::RawCStr => ("unknown character escape: ", last_char()),
        },
        EscapeError::TooShortHexEscape => ("numeric character escape is too short", None),
        EscapeError::InvalidCharInHexEscape => {
            ("invalid character in numeric character escape: ", last_char())
        }
        EscapeError::InvalidCharInUnicodeEscape => {
            ("invalid character in unicode escape: ", last_char())
        }
        EscapeError::NonAsciiCharInByte => match mode {
            Mode::Byte => ("non-ASCII character in byte literal", None),
            Mode::ByteStr => ("non-ASCII character in byte string literal", None),
            Mode::RawByteStr => ("non-ASCII character in raw byte string literal", None),
            Mode::Char | Mode::Str | Mode::RawStr | Mode::CStr | Mode::RawCStr => {
                ("non-ASCII character in byte escape", None)
            }
        },
        EscapeError::OutOfRangeHexEscape => ("out of range hex escape", None),
        EscapeError::LeadingUnderscoreUnicodeEscape => {
            ("invalid start of unicode escape: `_`", None)
        }
        EscapeError::OverlongUnicodeEscape => ("overlong unicode escape", None),
        EscapeError::UnclosedUnicodeEscape => ("unterminated unicode escape", None),
        EscapeError::NoBraceInUnicodeEscape => ("incorrect unicode escape sequence", None),
        EscapeError::UnicodeEscapeInByte => ("unicode escape in byte string", None),
        EscapeError::EmptyUnicodeEscape => ("empty unicode escape", None),
        EscapeError::ZeroChars => ("empty character literal", None),
        EscapeError::LoneSlash => ("invalid trailing slash in literal", None),
        EscapeError::NulInCStr => ("null characters in C string literals are not supported", None),
        EscapeError::UnskippedWhitespaceWarning | EscapeError::MultipleSkippedLinesWarning => {
            return None;
        }
    };
    // alloc: error path, once per error
    let mut message = String::from(head);
    if let Some(c) = shown {
        message.push('`');
        escaped_char(c, &mut message);
        message.push('`');
    }
    Some(message)
}

#[cfg(test)]
mod tests;
