//! A literal token's form: its kind, its suffix's type, a byte string's length. The value
//! itself stays the token's text, read by whoever needs it (const evaluation, codegen).

use blaze_own::{Alloc, cap};
use parser::SyntaxKind::{self, *};

use crate::body::form::{FloatTy, IntSuffix, IntTy, Lit, UintTy};

/// The literal of a token of `kind` with `text`; `None` for a suffix rustc refuses.
pub fn lit_of(kind: SyntaxKind, text: &str) -> Option<Lit> {
    Some(match kind {
        TRUE_KW => Lit::Bool(true),
        FALSE_KW => Lit::Bool(false),
        CHAR => Lit::Char,
        BYTE => Lit::Byte,
        STRING => Lit::Str,
        BYTE_STRING => Lit::ByteStr(byte_string_len(text)?),
        C_STRING => Lit::CStr,
        INT_NUMBER => int(text)?,
        FLOAT_NUMBER => Lit::Float(float_suffix(text)?),
        _ => return None,
    })
}

fn int_suffix(s: &str) -> Option<IntSuffix> {
    Some(match s {
        "i8" => IntSuffix::Int(IntTy::I8),
        "i16" => IntSuffix::Int(IntTy::I16),
        "i32" => IntSuffix::Int(IntTy::I32),
        "i64" => IntSuffix::Int(IntTy::I64),
        "i128" => IntSuffix::Int(IntTy::I128),
        "isize" => IntSuffix::Int(IntTy::Isize),
        "u8" => IntSuffix::Uint(UintTy::U8),
        "u16" => IntSuffix::Uint(UintTy::U16),
        "u32" => IntSuffix::Uint(UintTy::U32),
        "u64" => IntSuffix::Uint(UintTy::U64),
        "u128" => IntSuffix::Uint(UintTy::U128),
        "usize" => IntSuffix::Uint(UintTy::Usize),
        _ => return arbitrary_int_suffix(s),
    })
}

fn arbitrary_int_suffix(s: &str) -> Option<IntSuffix> {
    let (&prefix, digits) = s.as_bytes().split_first()?;
    let signed = match prefix {
        b'i' => true,
        b'u' => false,
        _ => return None,
    };
    if digits.is_empty() || digits.len() > 3 || digits[0] == b'0' {
        return None;
    }
    let mut bits: u16 = 0;
    for &d in digits {
        if !d.is_ascii_digit() {
            return None;
        }
        bits = bits * 10 + u16::from(d - b'0');
    }
    let bits = u8::try_from(bits).ok()?;
    if signed {
        IntTy::bits(bits).map(IntSuffix::Int)
    } else {
        UintTy::bits(bits).map(IntSuffix::Uint)
    }
}

fn float_ty(s: &str) -> Option<FloatTy> {
    Some(match s {
        "f16" => FloatTy::F16,
        "f32" => FloatTy::F32,
        "f64" => FloatTy::F64,
        "f128" => FloatTy::F128,
        _ => return None,
    })
}

/// An integer token: `1u8`, `0xffi32`, `0b1_0`; a decimal one with a float suffix (`1f32`) is a
/// float, as rustc reads it.
fn int(text: &str) -> Option<Lit> {
    let (digits, hex) = match text.get(..2) {
        Some("0x" | "0X") => (&text[2..], true),
        Some("0o" | "0O" | "0b" | "0B") => (&text[2..], false),
        _ => (text, false),
    };
    let at = digits
        .char_indices()
        .find(|&(_, c)| if hex { c == 'i' || c == 'u' } else { c.is_alphabetic() })
        .map_or(digits.len(), |(i, _)| i);
    let suffix = &digits[at..];
    if suffix.is_empty() {
        return Some(Lit::Int(None));
    }
    if let Some(s) = int_suffix(suffix) {
        return Some(Lit::Int(Some(s)));
    }
    let decimal = digits.len() == text.len();
    match float_ty(suffix) {
        Some(f) if decimal => Some(Lit::Float(Some(f))),
        _ => None,
    }
}

fn float_suffix(text: &str) -> Option<Option<FloatTy>> {
    // A float's suffix starts at its `f`: no digit or exponent of a float is one.
    match text.rfind('f') {
        None => Some(None),
        Some(at) => float_ty(&text[at..]).map(Some),
    }
}

/// The bytes a byte string literal makes: its escapes as the bytes they stand for, a line
/// continuation as none, `\r\n` as one (rustc reads a file's `\r\n` as `\n`).
fn byte_string_len(text: &str) -> Option<u64> {
    let body = text.strip_prefix('b')?;
    let (start, end, raw) = str_contents(body)?;
    let inner = &body[start..end];
    if raw {
        return Some(crlf_len(inner));
    }
    let bytes = inner.as_bytes();
    let mut len = 0u64;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => match bytes.get(i + 1)? {
                b'x' => i += 4,
                b'\n' | b'\r' => {
                    i += 1;
                    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r') {
                        i += 1;
                    }
                    continue;
                }
                _ => i += 2,
            },
            b'\r' if bytes.get(i + 1) == Some(&b'\n') => i += 2,
            _ => i += 1,
        }
        len += 1;
    }
    Some(len)
}

fn crlf_len(s: &str) -> u64 {
    (s.len() - s.matches("\r\n").count()) as u64
}

/// Byte range `(start, end)` of a quoted string literal's contents inside `text`, plus whether
/// it is raw (`r"..."` / `r#"..."#`). Returns `None` for unclosed, suffixed, or malformed quotes.
///
/// Validates the opening `"` and closing `"` plus `#` delimiters at the byte level before
/// returning offsets, so both endpoints are guaranteed UTF-8 char boundaries even on malformed
/// literals with non-ASCII suffixes (such as `r""é`).
pub(crate) fn str_contents(text: &str) -> Option<(usize, usize, bool)> {
    let bytes = text.as_bytes();
    if bytes.first() == Some(&b'r') {
        let hashes = bytes[1..].iter().take_while(|&&b| b == b'#').count();
        let open_quote = 1 + hashes;
        if bytes.get(open_quote) != Some(&b'"') {
            return None;
        }
        let start = open_quote + 1;
        let close_quote = bytes.len().checked_sub(hashes + 1)?;
        if start > close_quote || bytes.get(close_quote) != Some(&b'"') {
            return None;
        }
        if !bytes[close_quote + 1..].iter().all(|&b| b == b'#') {
            return None;
        }
        return Some((start, close_quote, true));
    }
    let end = bytes.len().checked_sub(1)?;
    if bytes.first() == Some(&b'"') && end >= 1 && bytes[end] == b'"' {
        return Some((1, end, false));
    }
    None
}

/// Decodes a `STRING` token (`"..."` or `r#"..."#`) into `out` via the canonical parser
/// unescaper (`parser::unescape`). Returns `false` for unclosed, suffixed, or invalid-escape
/// literals without panicking.
pub(crate) fn decode_str_lit(text: &str, out: &mut cap::String, alloc: Alloc<'_>) -> bool {
    let Some((start, end, raw)) = str_contents(text) else {
        return false;
    };
    let contents = &text[start..end];
    let mut ok = true;
    let mut each = |_r: core::ops::Range<usize>, c: Result<char, parser::unescape::EscapeError>| match c {
        Ok(c) => {
            if ok {
                with alloc = alloc { out.push(c) };
            }
        }
        Err(e) if e.is_fatal() => ok = false,
        Err(_) => {}
    };
    if raw {
        parser::unescape::check_raw_str(contents, &mut each);
    } else {
        parser::unescape::unescape_str(contents, &mut each);
    }
    ok
}
