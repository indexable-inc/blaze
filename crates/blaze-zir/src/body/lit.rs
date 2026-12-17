//! A literal token's form: its kind, its suffix's type, a byte string's length. The value
//! itself stays the token's text, read by whoever needs it (const evaluation, codegen).

use blaze_lex::{Base, Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, cap};
use parser::SyntaxKind::{
    self, BYTE, BYTE_STRING, CHAR, C_STRING, FALSE_KW, FLOAT_NUMBER, INT_NUMBER, STRING, TRUE_KW,
};

use crate::body::form::{FloatTy, IntSuffix, IntTy, Lit, UintTy};

/// The literal of a token of `kind` with `text`; `None` for a suffix rustc refuses.
pub fn lit_of(kind: SyntaxKind, text: &str) -> Option<Lit> {
    if kind == TRUE_KW || kind == FALSE_KW {
        Some(Lit::Bool(kind == TRUE_KW))
    } else if kind == CHAR {
        let inner = text.strip_prefix('\'')?.strip_suffix('\'')?;
        parser::unescape::unescape_char(inner).is_ok().then_some(Lit::Char)
    } else if kind == BYTE {
        let inner = text.strip_prefix("b'")?.strip_suffix('\'')?;
        parser::unescape::unescape_byte(inner).is_ok().then_some(Lit::Byte)
    } else if kind == STRING {
        str_contents(text)?;
        Some(Lit::Str)
    } else if kind == BYTE_STRING {
        Some(Lit::ByteStr(byte_string_len(text)?))
    } else if kind == C_STRING {
        str_contents(text.strip_prefix('c')?)?;
        Some(Lit::CStr)
    } else if kind == INT_NUMBER {
        int(text)
    } else if kind == FLOAT_NUMBER {
        Some(Lit::Float(float_suffix(text)?))
    } else {
        None
    }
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
    if digits.is_empty() || digits.len() > 3 || digits.first() == Some(&b'0') {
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
    let (digits, radix) = match text.get(..2) {
        Some("0x") => (text.get(2..)?, 16),
        Some("0o") => (text.get(2..)?, 8),
        Some("0b") => (text.get(2..)?, 2),
        Some(_) | None => (text, 10),
    };
    let digits = digits.trim_start_matches('_');
    if !digits.chars().next()?.is_digit(radix) {
        return None;
    }
    let suffix = digits.trim_start_matches(|c: char| c == '_' || c.is_digit(radix));
    if suffix.is_empty() {
        return Some(Lit::Int(None));
    }
    if let Some(s) = int_suffix(suffix) {
        return Some(Lit::Int(Some(s)));
    }
    if radix == 10 {
        return float_ty(suffix).map(|f| Lit::Float(Some(f)));
    }
    None
}

fn float_suffix(text: &str) -> Option<Option<FloatTy>> {
    // Let the lexer consume the fraction and signed exponent before validating the whole suffix.
    let expected_len = u32::try_from(text.len()).ok()?;
    let token = tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE).next()?;
    let TokenKind::Literal {
        kind: LiteralKind::Float { base: Base::Decimal, empty_exponent: false },
        suffix_start,
    } = token.kind else {
        return None;
    };
    if token.len != expected_len {
        return None;
    }
    match text.get(usize::try_from(suffix_start).ok()?..)? {
        "" => Some(None),
        suffix => float_ty(suffix).map(Some),
    }
}

/// The bytes a byte string literal makes: its escapes as the bytes they stand for, a line
/// continuation as none, `\r\n` as one (rustc reads a file's `\r\n` as `\n`).
fn byte_string_len(text: &str) -> Option<u64> {
    let body = text.strip_prefix('b')?;
    let (start, end, raw) = str_contents(body)?;
    let inner = body.get(start..end)?;
    let mut len = Some(0u64);
    let mut each = |_: core::ops::Range<usize>, byte: Result<u8, parser::unescape::EscapeError>| match byte {
        Ok(_) => len = len.and_then(|n| n.checked_add(1)),
        Err(e) if e.is_fatal() => len = None,
        Err(_) => {}
    };
    if raw {
        parser::unescape::check_raw_byte_str(inner, &mut each);
    } else {
        parser::unescape::unescape_byte_str(inner, &mut each);
    }
    len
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
        let hashes = bytes.get(1..)?.iter().take_while(|&&b| b == b'#').count();
        let open_quote = 1 + hashes;
        if bytes.get(open_quote) != Some(&b'"') {
            return None;
        }
        let start = open_quote + 1;
        let close_quote = bytes.len().checked_sub(hashes + 1)?;
        if start > close_quote || bytes.get(close_quote) != Some(&b'"') {
            return None;
        }
        if !bytes.get(close_quote + 1..)?.iter().all(|&b| b == b'#') {
            return None;
        }
        return Some((start, close_quote, true));
    }
    let end = bytes.len().checked_sub(1)?;
    if bytes.first() == Some(&b'"') && end >= 1 && bytes.last() == Some(&b'"') {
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
    let Some(contents) = text.get(start..end) else { return false };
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

#[cfg(test)]
mod tests {
    use super::{FLOAT_NUMBER, FloatTy, INT_NUMBER, IntSuffix, IntTy, Lit, UintTy, lit_of};

    #[test]
    fn integer_suffix_begins_after_radix_digits() -> Result<(), &'static str> {
        for text in ["0xFFxyz", "0xFFxyzu8", "0x1é", "0b1f32", "0o78u8", "7u13x"] {
            assert_eq!(lit_of(INT_NUMBER, text), None, "{text}");
        }
        assert_eq!(lit_of(INT_NUMBER, "0xFF_f32"), Some(Lit::Int(None)));
        let u13 = UintTy::bits(13).ok_or("invalid u13 width")?;
        let i7 = IntTy::bits(7).ok_or("invalid i7 width")?;
        assert_eq!(lit_of(INT_NUMBER, "0x_FF_u13"), Some(Lit::Int(Some(IntSuffix::Uint(u13)))));
        assert_eq!(lit_of(INT_NUMBER, "0b10_i7"), Some(Lit::Int(Some(IntSuffix::Int(i7)))));
        assert_eq!(lit_of(INT_NUMBER, "1f32"), Some(Lit::Float(Some(FloatTy::F32))));
        Ok(())
    }

    #[test]
    fn float_suffix_begins_after_fraction_and_exponent() {
        for text in ["1.0xyz", "1.0xyzf32", "1e-2ff64", "1.0u8", "1e3é"] {
            assert_eq!(lit_of(FLOAT_NUMBER, text), None, "{text}");
        }
        assert_eq!(lit_of(FLOAT_NUMBER, "1."), Some(Lit::Float(None)));
        assert_eq!(lit_of(FLOAT_NUMBER, "1.0e-2_3"), Some(Lit::Float(None)));
        assert_eq!(lit_of(FLOAT_NUMBER, "1E+2_f64"), Some(Lit::Float(Some(FloatTy::F64))));
    }
}
