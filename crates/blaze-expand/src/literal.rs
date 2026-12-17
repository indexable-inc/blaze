//! Literal values for the builtins: a string literal's value, `concat!`'s pieces, and the
//! escaped inside of a literal the expansion makes. Escapes are read here, by the rules of the
//! Reference's "Tokens" chapter (no crate of the tree reads them: the lexer leaves a literal's
//! text as written).

use core::fmt;

use blaze_own::Alloc;
use blaze_own::cap::String;

use crate::atoms::wide;
use crate::error::{StreamError, Table};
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

    /// Reserve the full write before appending characters or repeated fragments.
    pub(crate) fn check_output(&mut self, additional: usize) -> Result<(), StreamError> {
        crate::limit::check_table::<u8>(self.len(), additional, Table::Text)?;
        with alloc = self.0.1 {
            self.0.0.try_reserve(additional).map_err(|_| StreamError::TooLarge { table: Table::Text })
        }
    }

    fn check_literal(&mut self, additional: usize) -> Result<(), LitError> {
        self.check_output(additional).map_err(|_| LitError::OutputTooLarge)
    }

    pub(crate) fn format_output(&mut self, args: fmt::Arguments<'_>) -> Result<(), StreamError> {
        fmt::Write::write_fmt(self, args).map_err(|fmt::Error| StreamError::TooLarge { table: Table::Text })
    }

    pub(crate) fn push_output(&mut self, text: &str) -> Result<(), StreamError> {
        self.check_output(text.len())?;
        self.push_str(text);
        Ok(())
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
        self.push_output(text).map_err(|_| fmt::Error)
    }
}

#[cfg(test)]
#[test]
fn literal_preflight_rejects_growth_without_modifying_the_prefix() {
    let mut out = Buf::new_in(blaze_own::testing::heap().alloc());
    out.push_output("a").expect("prefix");
    for additional in [crate::limit::OUTPUT_BYTES, usize::MAX] {
        assert_eq!(out.check_literal(additional), Err(LitError::OutputTooLarge));
        assert_eq!(out.as_str(), "a");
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
    OutputTooLarge,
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
            LitError::OutputTooLarge => "the concatenated literal is too large",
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

/// Append one byte or byte string directly to the escaped `concat_bytes!` output.
pub(crate) fn bytes_piece(
    kind: LitKind,
    text: &str,
    suffix_len: u32,
    out: &mut Buf<'_>,
) -> Result<(), LitError> {
    if suffix_len != 0 && !matches!(kind, LitKind::Integer | LitKind::Float) {
        return Err(LitError::Invalid);
    }
    match kind {
        LitKind::Byte => escape_bytes(&[unescape_byte(text)?], out).map_err(|_| LitError::OutputTooLarge),
        LitKind::ByteStr | LitKind::ByteStrRaw(_) => {
            let mut refused = None;
            let append = |_, unit: Result<u8, parser::unescape::EscapeError>| match unit {
                Ok(byte) => {
                    if refused.is_none() && escape_bytes(&[byte], out).is_err() {
                        refused = Some(LitError::OutputTooLarge);
                    }
                }
                Err(error) if error.is_fatal() => {
                    refused.get_or_insert(lit_error(error));
                }
                Err(_) => {}
            };
            if kind == LitKind::ByteStr {
                parser::unescape::unescape_byte_str(text, append);
            } else {
                parser::unescape::check_raw_byte_str(text, append);
            }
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
            let (body, suffix) = split_suffix(text, suffix_len)?;
            if !matches!(suffix, "" | "u8") {
                return Err(LitError::NotAU8);
            }
            let value = integer_value(body)?;
            u8::try_from(value).ok().ok_or(LitError::NotAU8)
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
    let (body, suffix) = split_suffix(text, suffix_len)?;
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

/// Scans `rest` (the text of a name-value attribute after its attribute path, e.g.
/// `/* note */ = /* reason */ "\x32\x35\x36"`) using Rust's lexer and string unescaper.
/// Expects optional whitespace/comments, a single `=`, optional whitespace/comments, a single
/// unsuffixed Rust string literal (`"..."` or `r#"..."#`, NOT byte/c-string/char/int), and
/// optional trailing whitespace/comments. Feeds each decoded `char` to `push` in order and
/// returns `true` on success, `false` if the syntax, token kind, suffix, or escape sequence is
/// invalid.
pub fn decode_name_value_str(rest: &str, push: impl FnMut(char)) -> bool {
    use rustc_lexer::{FrontmatterAllowed, TokenKind as K};
    if u32::try_from(rest.len()).is_err() {
        return false;
    }
    let mut offset = 0usize;
    let mut saw_eq = false;
    let mut literal = None;
    for token in rustc_lexer::tokenize(rest, FrontmatterAllowed::No) {
        let Ok(len) = usize::try_from(token.len) else { return false };
        let Some(end) = offset.checked_add(len) else { return false };
        let Some(slice) = rest.get(offset..end) else { return false };
        offset = end;
        if matches!(token.kind, K::Whitespace | K::LineComment { .. } | K::BlockComment { terminated: true, .. }) {
            continue;
        }
        if !saw_eq {
            if token.kind != K::Eq {
                return false;
            }
            saw_eq = true;
        } else if literal.is_none() && matches!(token.kind, K::Literal { .. }) {
            literal = Some(slice);
        } else {
            return false;
        }
    }
    literal.map_or(false, |text| decode_str_literal(text, push))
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
    u32::try_from(token_text.len()).ok()?;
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
    u32::try_from(part.len()).ok()?;
    let mut offset = 0usize;
    let mut found: Option<&str> = None;
    for token in rustc_lexer::tokenize(part, FrontmatterAllowed::No) {
        let len = usize::try_from(token.len).ok()?;
        let end = offset.checked_add(len)?;
        let slice = part.get(offset..end)?;
        offset = end;
        if matches!(token.kind, K::Whitespace | K::LineComment { .. } | K::BlockComment { terminated: true, .. }) {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(if token.kind == K::Ident {
            slice
        } else if token.kind == K::RawIdent {
            slice.strip_prefix("r#")?
        } else {
            return None;
        });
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
    let (body, _) = split_suffix(text, suffix_len)?;
    let mut result = Ok(());
    string_chars(kind, body, |ch| {
        if result.is_ok() {
            result = out.check_literal(ch.len_utf8());
            if result.is_ok() {
                out.push_char(ch);
            }
        }
    })?;
    result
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
    let (body, _) = split_suffix(text, suffix_len)?;
    match kind {
        LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => {
            string_value(kind, text, suffix_len, out)
        }
        LitKind::Char => {
            let char = unescape_char(body)?;
            out.check_literal(char.len_utf8())?;
            out.push_char(char);
            Ok(())
        }
        LitKind::Integer => {
            let value = integer_value(body)?;
            // Reserve the whole spelling before writing the sign. Even u128::MAX
            // takes only 39 digits, and zero still needs one.
            let mut digits = 1usize;
            let mut rest = value;
            while rest >= 10 {
                rest /= 10;
                digits += 1;
            }
            out.check_literal(digits + usize::from(negative))?;
            if negative {
                out.push_str("-");
            }
            fmt::Write::write_fmt(out, format_args!("{value}")).map_err(|_| LitError::OutputTooLarge)
        }
        LitKind::Float => {
            out.check_literal(body.len().saturating_add(usize::from(negative)))?;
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

fn split_suffix(text: &str, suffix_len: u32) -> Result<(&str, &str), LitError> {
    let at = text.len().checked_sub(wide(suffix_len)).ok_or(LitError::Invalid)?;
    if !text.is_char_boundary(at) {
        return Err(LitError::Invalid);
    }
    Ok(text.split_at(at))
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
    if error == parser::unescape::EscapeError::NonAsciiCharInByte {
        LitError::Invalid
    } else {
        LitError::BadEscape
    }
}

/// The value of a `'…'` literal's inside (parser::unescape).
fn unescape_char(body: &str) -> Result<char, LitError> {
    parser::unescape::unescape_char(body).map_err(lit_error)
}

/// An integer literal's value: its radix prefix and `_`s read.
fn integer_value(body: &str) -> Result<u128, LitError> {
    let (radix, digits) = if let Some(rest) = body.strip_prefix("0x") {
        (16, rest)
    } else if let Some(rest) = body.strip_prefix("0o") {
        (8, rest)
    } else if let Some(rest) = body.strip_prefix("0b") {
        (2, rest)
    } else {
        (10, body)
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
pub(crate) fn escape_str(value: &str, out: &mut Buf<'_>) -> Result<(), StreamError> {
    out.check_output(value.len())?;
    for ch in value.chars() {
        let mut utf8 = [0; 4];
        let text: &str = match ch {
            '"' => "\\\"",
            '\\' => "\\\\",
            '\n' => "\\n",
            '\r' => "\\r",
            '\t' => "\\t",
            '\0' => "\\0",
            ch if ch.is_control() => {
                // C0 and C1 controls need one or two hex digits.
                out.check_output(5 + usize::from(u32::from(ch) >= 16))?;
                out.format_output(format_args!("\\u{{{:x}}}", u32::from(ch)))?;
                continue;
            }
            ch => ch.encode_utf8(&mut utf8),
        };
        out.push_output(text)?;
    }
    Ok(())
}

/// The inside of a `b"…"` literal whose value is `bytes`, appended.
pub(crate) fn escape_bytes(bytes: &[u8], out: &mut Buf<'_>) -> Result<(), StreamError> {
    out.check_output(bytes.len())?;
    for &byte in bytes {
        let text = match byte {
            b'"' => "\\\"",
            b'\\' => "\\\\",
            b'\n' => "\\n",
            b'\r' => "\\r",
            b'\t' => "\\t",
            0x20..=0x7e => {
                out.check_output(1)?;
                out.push_char(char::from(byte));
                continue;
            }
            _ => {
                out.check_output(4)?;
                out.format_output(format_args!("\\x{byte:02x}"))?;
                continue;
            }
        };
        out.push_output(text)?;
    }
    Ok(())
}
