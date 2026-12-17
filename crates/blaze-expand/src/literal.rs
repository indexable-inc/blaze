//! Literal values for the builtins: a string literal's value, `concat!`'s pieces, and the
//! escaped inside of a literal the expansion makes. Escapes are read here, by the rules of the
//! Reference's "Tokens" chapter (no crate of the tree reads them: the lexer leaves a literal's
//! text as written).

use core::fmt;

use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};

use crate::guarded::{Guarded, guard};
use crate::tokens::LitKind;

/// UTF-8 text built in an allocator the caller names.
pub struct Buf<'a>(Guarded<'a, String>);

impl<'a> Buf<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Buf<'a> {
        Buf(guard(String::new(), alloc))
    }

    pub(crate) fn allocator(&self) -> Alloc<'a> {
        self.0.1
    }

    pub(crate) fn push_str(&mut self, text: &str) {
        with alloc = self.0.1 {
            self.0.0.push_str(text);
        }
    }

    pub(crate) fn push_char(&mut self, char: char) {
        with alloc = self.0.1 {
            self.0.0.push(char);
        }
    }

    pub fn as_str(&self) -> &str {
        self.0.0.as_str()
    }

    pub(crate) fn clear(&mut self) {
        self.0.0.clear();
    }
}

impl core::ops::Deref for Buf<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Debug for Buf<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Write for Buf<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

/// Why a literal is not the value a builtin takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LitError {
    NotAString,
    BadEscape,
    ByteLiteral,
    CStr,
    IntegerTooLarge,
    Invalid,
    /// `concat_bytes!` of a character or string literal.
    CharOrStr,
    /// `concat_bytes!` of a numeric literal outside an array.
    NumberAlone,
    /// A `concat_bytes!` array element that is a numeric literal but not a `u8`.
    NotAU8,
    /// `concat_bytes!` of a float or C string literal.
    NotBytes,
}

impl LitError {
    pub(crate) fn message(self) -> &'static str {
        match self {
            LitError::NotAString => "expected a string literal",
            LitError::BadEscape => "the literal holds an escape that is not valid",
            LitError::ByteLiteral => "cannot concatenate a byte string literal",
            LitError::CStr => "cannot concatenate a C string literal",
            LitError::IntegerTooLarge => "the integer literal is too large",
            LitError::Invalid => "the literal does not lex",
            LitError::CharOrStr => {
                "cannot concatenate a character or string literal into bytes: write a byte literal"
            }
            LitError::NumberAlone => {
                "a numeric literal is concatenated into bytes only inside an array: write `[n]`"
            }
            LitError::NotAU8 => "the numeric literal is not a `u8`",
            LitError::NotBytes => "cannot concatenate this literal into bytes",
        }
    }
}

/// `concat_bytes!`'s bytes of one literal outside an array, appended: a byte or a byte string.
pub(crate) fn bytes_piece(
    kind: LitKind,
    text: &str,
    suffix_len: u32,
    out: &mut Vec<u8>,
) -> Result<(), LitError> using alloc: Alloc<'_> {
    if suffix_len != 0 && !matches!(kind, LitKind::Integer | LitKind::Float) {
        return Err(LitError::Invalid);
    }
    match kind {
        LitKind::Byte => {
            out.push(unescape_byte(text)?);
            Ok(())
        }
        LitKind::ByteStr => unescape_bytes(text, out),
        LitKind::ByteStrRaw(_) => {
            let mut refused = None;
            parser::unescape::check_raw_byte_str(text, |_, unit| match unit {
                Ok(byte) => with alloc = alloc { out.push(byte) },
                Err(error) => {
                    refused.get_or_insert(lit_error(error));
                }
            });
            refused.map_or(Ok(()), Err)
        }
        LitKind::Char | LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => {
            Err(LitError::CharOrStr)
        }
        LitKind::Integer => Err(LitError::NumberAlone),
        LitKind::Float | LitKind::CStr | LitKind::CStrRaw(_) => Err(LitError::NotBytes),
        LitKind::Err => Err(LitError::Invalid),
    }
}

/// One element of a `concat_bytes!` array: a byte literal, or an integer literal up to 255,
/// unsuffixed or `u8`.
pub(crate) fn byte_element(kind: LitKind, text: &str, suffix_len: u32) -> Result<u8, LitError> {
    match kind {
        LitKind::Byte if suffix_len == 0 => unescape_byte(text),
        LitKind::Integer => {
            let suffix = &text[text.len() - suffix_len as usize..];
            if !matches!(suffix, "" | "u8") {
                return Err(LitError::NotAU8);
            }
            let value = integer_value(without_suffix(text, suffix_len))?;
            u8::try_from(value).map_err(|_| LitError::NotAU8)
        }
        LitKind::Char | LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => {
            Err(LitError::CharOrStr)
        }
        LitKind::Byte
        | LitKind::ByteStr
        | LitKind::ByteStrRaw(_)
        | LitKind::Float
        | LitKind::CStr
        | LitKind::CStrRaw(_) => Err(LitError::NotBytes),
        LitKind::Err => Err(LitError::Invalid),
    }
}

/// A repeat count accepts any integer type. The lexer also puts arbitrary
/// identifiers and float suffixes on an integer-shaped token.
pub(crate) fn integer_of(text: &str, suffix_len: u32) -> Result<u128, LitError> {
    let (body, suffix) = text.split_at(text.len() - suffix_len as usize);
    match suffix {
        "" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
        | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => integer_value(body),
        _ => Err(LitError::Invalid),
    }
}

/// The value of a `b'…'` literal's inside (parser::unescape).
fn unescape_byte(body: &str) -> Result<u8, LitError> {
    parser::unescape::unescape_byte(body).map_err(lit_error)
}

/// The value of a `b"…"` literal's inside, appended (parser::unescape: its escapes, a `\`
/// before a line break, CR LF as LF, a bare CR refused). A warning (whitespace a continuation
/// leaves) is no refusal, as in rustc.
fn unescape_bytes(body: &str, out: &mut Vec<u8>) -> Result<(), LitError> using alloc: Alloc<'_> {
    let mut refused = None;
    parser::unescape::unescape_byte_str(body, |_, unit| match unit {
        Ok(byte) => with alloc = alloc { out.push(byte) },
        Err(error) if error.is_fatal() => {
            refused.get_or_insert(lit_error(error));
        }
        Err(_) => {}
    });
    refused.map_or(Ok(()), Err)
}

/// Scans `rest` (the text of a name-value attribute after its attribute path, e.g.
/// `/* note */ = /* reason */ "\x32\x35\x36"`) using Rust's lexer and string unescaper.
/// Expects optional whitespace/comments, a single `=`, optional whitespace/comments, a single
/// unsuffixed Rust string literal (`"..."` or `r#"..."#`, NOT byte/c-string/char/int), and
/// optional trailing whitespace/comments. Feeds each decoded `char` to `push` in order and
/// returns `true` on success, `false` if the syntax, token kind, suffix, or escape sequence is
/// invalid.
pub fn decode_name_value_str(rest: &str, mut push: impl FnMut(char)) -> bool {
    use rustc_lexer::{FrontmatterAllowed, LiteralKind as L, TokenKind as K};
    let mut offset = 0usize;
    let mut saw_eq = false;
    let mut literal: Option<(bool, &str)> = None;
    for token in rustc_lexer::tokenize(rest, FrontmatterAllowed::No) {
        let len = usize::try_from(token.len).unwrap_or(usize::MAX);
        let Some(end) = offset.checked_add(len) else { return false };
        let Some(slice) = rest.get(offset..end) else { return false };
        offset = end;
        match token.kind {
            K::Whitespace | K::LineComment { .. } => continue,
            K::BlockComment { terminated: true, .. } => continue,
            K::BlockComment { terminated: false, .. } => return false,
            K::Eq if !saw_eq && literal.is_none() => {
                saw_eq = true;
            }
            K::Literal { kind, suffix_start } if saw_eq && literal.is_none() => {
                if suffix_start != token.len {
                    return false;
                }
                let (raw, start, tail) = match kind {
                    L::Str { terminated: true } => (false, 1usize, 1usize),
                    L::RawStr { n_hashes: Some(n) } => (true, 2 + usize::from(n), 1 + usize::from(n)),
                    _ => return false,
                };
                let Some(body_end) = slice.len().checked_sub(tail) else { return false };
                let Some(body) = slice.get(start..body_end) else { return false };
                literal = Some((raw, body));
            }
            _ => return false,
        }
    }
    let Some((raw, body)) = literal else { return false };
    let mut ok = true;
    if raw {
        parser::unescape::check_raw_str(body, |_, unit| match unit {
            Ok(ch) => push(ch),
            Err(_) => ok = false,
        });
    } else {
        parser::unescape::unescape_str(body, |_, unit| match unit {
            Ok(ch) => push(ch),
            Err(error) if error.is_fatal() => ok = false,
            Err(_) => {}
        });
    }
    ok
}

/// Decodes one unsuffixed Rust string literal token (`"..."` or `r#"..."#`, NOT byte/C-string)
/// using Rust's lexer and string unescaper, feeding each decoded `char` to `push` in order.
/// Returns `false` if `token_text` is not a single unsuffixed string literal or contains a fatal
/// escape error.
pub fn decode_str_literal(token_text: &str, push: impl FnMut(char)) -> bool {
    let Some((kind, body)) = str_literal_parts(token_text) else { return false };
    string_chars(kind, body, push).is_ok()
}

/// A quoted source token in the same form as a stream's unsuffixed string.
pub(crate) fn str_literal_parts(token_text: &str) -> Option<(LitKind, &str)> {
    use rustc_lexer::{FrontmatterAllowed, LiteralKind as L, TokenKind as K};
    let mut tokens = rustc_lexer::tokenize(token_text, FrontmatterAllowed::No);
    let token = tokens.next()?;
    if tokens.next().is_some() {
        return None;
    }
    let K::Literal { kind, suffix_start } = token.kind else { return None };
    if suffix_start != token.len {
        return None;
    }
    let (kind, start, tail) = if let L::Str { terminated: true } = kind {
        (LitKind::Str, 1usize, 1usize)
    } else if let L::RawStr { n_hashes: Some(n) } = kind {
        (LitKind::StrRaw(n), 2 + usize::from(n), 1 + usize::from(n))
    } else {
        return None;
    };
    let body_end = token_text.len().checked_sub(tail)?;
    Some((kind, token_text.get(start..body_end)?))
}

/// Extracts the single Rust identifier (regular or raw `r#...`, including full Unicode XID
/// identifiers) from one comma-separated entry of an attribute meta list (such as
/// `#[macro_use(π, r#match, /* comment */ café)]`), borrowing directly from `part`.
/// Returns `None` if `part` is empty or does not consist of a single identifier token surrounded
/// only by whitespace/comments.
pub fn meta_list_ident(part: &str) -> Option<&str> {
    use rustc_lexer::{FrontmatterAllowed, TokenKind as K};
    let mut offset = 0usize;
    let mut found: Option<&str> = None;
    for token in rustc_lexer::tokenize(part, FrontmatterAllowed::No) {
        let len = usize::try_from(token.len).ok()?;
        let end = offset.checked_add(len)?;
        let slice = part.get(offset..end)?;
        offset = end;
        match token.kind {
            K::Whitespace | K::LineComment { .. } | K::BlockComment { terminated: true, .. } => {}
            K::Ident => {
                if found.is_some() {
                    return None;
                }
                found = Some(slice);
            }
            K::RawIdent => {
                if found.is_some() {
                    return None;
                }
                found = slice.strip_prefix("r#");
            }
            _ => return None,
        }
    }
    found
}

/// The value of a string literal (`"…"` or `r#"…"#`), whose tt text is `text`, appended.
pub(crate) fn string_value(
    kind: LitKind,
    text: &str,
    suffix_len: u32,
    out: &mut Buf<'_>,
) -> Result<(), LitError> {
    string_chars(kind, without_suffix(text, suffix_len), |ch| out.push_char(ch))
}

/// Decode a token stream's unquoted string body without buffering the value.
pub(crate) fn string_chars(kind: LitKind, body: &str, push: impl FnMut(char)) -> Result<(), LitError> {
    match kind {
        LitKind::Str => unescape_str(body, push),
        LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => raw_str(body, push),
        LitKind::Byte
        | LitKind::Char
        | LitKind::Integer
        | LitKind::Float
        | LitKind::ByteStr
        | LitKind::ByteStrRaw(_)
        | LitKind::CStr
        | LitKind::CStrRaw(_)
        | LitKind::Err => Err(LitError::NotAString),
    }
}

/// `concat!`'s text of one literal (with a `-` before it when `negative`), appended.
pub(crate) fn concat_piece(
    kind: LitKind,
    text: &str,
    suffix_len: u32,
    negative: bool,
    out: &mut Buf<'_>,
) -> Result<(), LitError> {
    let body = without_suffix(text, suffix_len);
    match kind {
        LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => {
            string_value(kind, text, suffix_len, out)
        }
        LitKind::Char => {
            let char = unescape_char(body)?;
            out.push_char(char);
            Ok(())
        }
        LitKind::Integer => {
            let value = integer_value(body)?;
            if negative {
                out.push_str("-");
            }
            fmt::Write::write_fmt(out, format_args!("{value}")).expect("a `Buf` takes any text");
            Ok(())
        }
        LitKind::Float => {
            if negative {
                out.push_str("-");
            }
            out.push_str(body);
            Ok(())
        }
        LitKind::Byte | LitKind::ByteStr | LitKind::ByteStrRaw(_) => Err(LitError::ByteLiteral),
        LitKind::CStr | LitKind::CStrRaw(_) => Err(LitError::CStr),
        LitKind::Err => Err(LitError::Invalid),
    }
}

fn without_suffix(text: &str, suffix_len: u32) -> &str {
    &text[..text.len() - suffix_len as usize]
}

/// The value of a `"…"` literal's inside, appended (parser::unescape, by the one line-break
/// rule of parser::line_break).
fn unescape_str(body: &str, mut push: impl FnMut(char)) -> Result<(), LitError> {
    let mut refused = None;
    parser::unescape::unescape_str(body, |_, unit| match unit {
        Ok(char) => push(char),
        Err(error) if error.is_fatal() => {
            refused.get_or_insert(lit_error(error));
        }
        Err(_) => {}
    });
    refused.map_or(Ok(()), Err)
}

/// The value of a raw string's inside, appended: each CR LF one LF, a bare CR refused
/// (parser::unescape).
fn raw_str(body: &str, mut push: impl FnMut(char)) -> Result<(), LitError> {
    let mut refused = None;
    parser::unescape::check_raw_str(body, |_, unit| match unit {
        Ok(char) => push(char),
        Err(error) => {
            refused.get_or_insert(lit_error(error));
        }
    });
    refused.map_or(Ok(()), Err)
}

/// The parser's escape error as a `LitError`: a non-ASCII character in a byte literal does
/// not lex; any other is an escape that is not valid.
fn lit_error(error: parser::unescape::EscapeError) -> LitError {
    match error {
        parser::unescape::EscapeError::NonAsciiCharInByte => LitError::Invalid,
        _ => LitError::BadEscape,
    }
}

/// The value of a `'…'` literal's inside (parser::unescape).
fn unescape_char(body: &str) -> Result<char, LitError> {
    parser::unescape::unescape_char(body).map_err(lit_error)
}

/// An integer literal's value: its radix prefix and `_`s read.
fn integer_value(body: &str) -> Result<u128, LitError> {
    let (radix, digits) = match body.get(..2) {
        Some("0x") => (16, &body[2..]),
        Some("0o") => (8, &body[2..]),
        Some("0b") => (2, &body[2..]),
        _ => (10, body),
    };
    let mut value: u128 = 0;
    let mut any = false;
    for char in digits.chars() {
        if char == '_' {
            continue;
        }
        let digit = char.to_digit(radix).ok_or(LitError::Invalid)?;
        value = value
            .checked_mul(u128::from(radix))
            .and_then(|it| it.checked_add(u128::from(digit)))
            .ok_or(LitError::IntegerTooLarge)?;
        any = true;
    }
    if any { Ok(value) } else { Err(LitError::Invalid) }
}

/// The inside of a `"…"` literal whose value is `value`, appended: `"`, `\` and the
/// characters a string literal cannot hold as they are written as escapes.
pub(crate) fn escape_str(value: &str, out: &mut Buf<'_>) {
    for char in value.chars() {
        match char {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            char if char.is_control() => {
                fmt::Write::write_fmt(out, format_args!("\\u{{{:x}}}", u32::from(char)))
                    .expect("a `Buf` takes any text");
            }
            char => out.push_char(char),
        }
    }
}

/// The inside of a `b"…"` literal whose value is `bytes`, appended.
pub(crate) fn escape_bytes(bytes: &[u8], out: &mut Buf<'_>) {
    for &byte in bytes {
        match byte {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push_char(char::from(byte)),
            _ => fmt::Write::write_fmt(out, format_args!("\\x{byte:02x}"))
                .expect("a `Buf` takes any text"),
        }
    }
}
