//! Pure `#![no_std]` HTML5 character reference decoder: named entities (`&amp;`, `&middot;`,
//! `&mdash;`, `&nbsp;`, ...), decimal numeric references (`&#123;`), and hex numeric references
//! (`&#x1F525;`).

use blaze_own::cap::String;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// Decode all HTML character references in `src` into a new `String` in `alloc`.
pub fn decode_entities(src: &str) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(String::try_with_capacity(src.len().min(4096))?, |s| s.drop_with(alloc));
    decode_to(src, |text| out.try_push_str(text))?;
    Ok(LinearGuard::dismiss(out))
}

/// Append `src` with HTML character references decoded into `out`.
pub fn decode_entities_into(src: &str, out: &mut String) using alloc: Alloc<'_> {
    match decode_to(src, |text| {
        out.push_str(text);
        Ok::<(), core::convert::Infallible>(())
    }) {
        Ok(()) => (),
        Err(never) => match never {},
    }
}

fn decode_to<E>(src: &str, mut emit: impl FnMut(&str) -> Result<(), E>) -> Result<(), E> {
    let mut start = 0;
    for (at, _) in src.match_indices('&') {
        if at < start {
            continue;
        }
        if let Some((decoded, advance)) = try_decode_at(src, at) {
            if let Some(plain) = src.get(start..at) {
                emit(plain)?;
            }
            emit(decoded.as_str())?;
            start = at.saturating_add(advance);
        }
    }
    if let Some(tail) = src.get(start..) {
        emit(tail)?;
    }
    Ok(())
}

enum Decoded {
    Static(&'static str),
    Char([u8; 4], usize),
}

impl Decoded {
    fn from_char(ch: char) -> Self {
        let mut buf = [0u8; 4];
        let n = ch.encode_utf8(&mut buf).len();
        Self::Char(buf, n)
    }

    fn as_str(&self) -> &str {
        match self {
            Self::Static(s) => s,
            Self::Char(buf, n) => {
                buf.get(..*n).and_then(|b| core::str::from_utf8(b).ok()).unwrap_or("")
            }
        }
    }
}

fn try_decode_at(src: &str, start: usize) -> Option<(Decoded, usize)> {
    let after_amp = src.get(start.checked_add(1)?..)?;
    if let Some(num) = after_amp.strip_prefix('#') {
        // Numeric references consume a single run of ASCII digits, even after
        // overflow. Leading zeroes are unlimited and the semicolon is optional.
        let (digits, radix) = match num.strip_prefix('x').or_else(|| num.strip_prefix('X')) {
            Some(hex) => (hex, 16),
            None => (num, 10),
        };
        let mut count = 0usize;
        let mut code = 0u32;
        for byte in digits.bytes() {
            let Some(digit) = char::from(byte).to_digit(radix) else {
                break;
            };
            code = code.saturating_mul(radix).saturating_add(digit);
            count = count.checked_add(1)?;
        }
        if count == 0 {
            return None;
        }
        let tail = digits.get(count..)?;
        let rest = tail.strip_prefix(';').unwrap_or(tail);
        let advance = after_amp.len().checked_sub(rest.len())?.checked_add(1)?;
        let ch = match code {
            0 => '\u{FFFD}',
            // Windows-1252 remappings defined by HTML for C1 controls.
            0x80 => '€',
            0x82 => '‚',
            0x83 => 'ƒ',
            0x84 => '„',
            0x85 => '…',
            0x86 => '†',
            0x87 => '‡',
            0x88 => 'ˆ',
            0x89 => '‰',
            0x8A => 'Š',
            0x8B => '‹',
            0x8C => 'Œ',
            0x8E => 'Ž',
            0x91 => '‘',
            0x92 => '’',
            0x93 => '“',
            0x94 => '”',
            0x95 => '•',
            0x96 => '–',
            0x97 => '—',
            0x98 => '˜',
            0x99 => '™',
            0x9A => 'š',
            0x9B => '›',
            0x9C => 'œ',
            0x9E => 'ž',
            0x9F => 'Ÿ',
            other => char::from_u32(other).unwrap_or('\u{FFFD}'),
        };
        return Some((Decoded::from_char(ch), advance));
    }
    // Cap scan window to 32 bytes so malformed `&foo` never scans far.
    let mut semi = None;
    for (idx, b) in after_amp.bytes().take(32).enumerate() {
        if b == b';' {
            semi = Some(idx);
            break;
        }
        if b == b'&' || b == b'<' || b.is_ascii_whitespace() {
            break;
        }
    }
    let semi_idx = semi?;
    let body = after_amp.get(..semi_idx)?;
    if body.is_empty() {
        return None;
    }
    let advance = semi_idx.checked_add(2)?;

    let named = match body {
        "amp" | "AMP" => "&",
        "lt" | "LT" => "<",
        "gt" | "GT" => ">",
        "quot" | "QUOT" => "\"",
        "apos" => "'",
        "nbsp" => "\u{00A0}",
        "ensp" => " ",
        "emsp" => " ",
        "thinsp" => " ",
        "middot" | "centerdot" => "·",
        "bull" | "bullet" => "•",
        "mdash" => "—",
        "ndash" => "–",
        "hellip" => "…",
        "copy" | "COPY" => "©",
        "reg" | "REG" => "®",
        "trade" => "™",
        "times" => "×",
        "divide" => "÷",
        "plusmn" => "±",
        "minus" => "−",
        "rarr" => "→",
        "larr" => "←",
        "uarr" => "↑",
        "darr" => "↓",
        "harr" => "↔",
        "rArr" => "⇒",
        "lArr" => "⇐",
        "lsquo" => "‘",
        "rsquo" => "’",
        "ldquo" => "“",
        "rdquo" => "”",
        "laquo" => "«",
        "raquo" => "»",
        "sect" => "§",
        "para" => "¶",
        "deg" => "°",
        "check" | "checkmark" => "✓",
        "cross" => "✗",
        "star" | "starf" => "★",
        "hearts" => "♥",
        "spades" => "♠",
        "clubs" => "♣",
        "diams" => "♦",
        "ne" => "≠",
        "le" => "≤",
        "ge" => "≥",
        "infin" => "∞",
        "approx" => "≈",
        "micro" => "µ",
        "euro" => "€",
        "pound" => "£",
        "yen" => "¥",
        "cent" => "¢",
        _ => return None,
    };
    Some((Decoded::Static(named), advance))
}
