//! Byte-at-a-time reference implementations independent of the scanning backends.

use super::{CountedNewlines, ScanCursorStats, StructuralMask};

/// Name of the reference implementation.
pub const fn simd_backend_name() -> &'static str {
    "scalar-1"
}

/// The reference implementation works on one byte at a time.
pub const fn simd_width() -> usize {
    1
}

/// The reference implementation never uses a vector backend.
pub const fn is_hardware_simd_active() -> bool {
    false
}

/// First occurrence of the needle.
pub fn find_byte(bytes: &[u8], b0: u8) -> Option<usize> {
    bytes.iter().position(|&byte| byte == b0)
}

/// First occurrence of either needle.
pub fn find_byte2(bytes: &[u8], b0: u8, b1: u8) -> Option<usize> {
    bytes.iter().position(|&byte| byte == b0 || byte == b1)
}

/// First occurrence of any of the three needles.
pub fn find_byte3(bytes: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
    bytes.iter().position(|&byte| byte == b0 || byte == b1 || byte == b2)
}

/// First occurrence of any of the four needles.
pub fn find_byte4(bytes: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> Option<usize> {
    bytes.iter().position(|&byte| byte == b0 || byte == b1 || byte == b2 || byte == b3)
}

/// Last occurrence of the needle.
pub fn rfind_byte(bytes: &[u8], b0: u8) -> Option<usize> {
    bytes.iter().rposition(|&byte| byte == b0)
}

/// Last occurrence of either needle.
pub fn rfind_byte2(bytes: &[u8], b0: u8, b1: u8) -> Option<usize> {
    bytes.iter().rposition(|&byte| byte == b0 || byte == b1)
}

/// Last occurrence of any of the three needles.
pub fn rfind_byte3(bytes: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
    bytes.iter().rposition(|&byte| byte == b0 || byte == b1 || byte == b2)
}

/// Length of the prefix containing only ASCII Rust pattern whitespace.
pub fn skip_ascii_whitespace(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .take_while(|&&byte| matches!(byte, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
        .count()
}

/// Length of the prefix containing only RFC 8259 whitespace.
pub fn skip_json_whitespace(bytes: &[u8]) -> usize {
    bytes.iter().take_while(|&&byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r')).count()
}

/// Length of the prefix containing only ASCII identifier continuation bytes.
pub fn scan_ascii_ident_continue(bytes: &[u8]) -> usize {
    bytes.iter().take_while(|&&byte| byte.is_ascii_alphanumeric() || byte == b'_').count()
}

/// Length of the prefix containing only decimal digits and underscores.
pub fn scan_ascii_digits_or_underscore(bytes: &[u8]) -> usize {
    bytes.iter().take_while(|&&byte| byte.is_ascii_digit() || byte == b'_').count()
}

/// Number of consecutive needles at the front of the slice, capped by `limit`.
pub fn count_leading_byte(bytes: &[u8], needle: u8, limit: usize) -> usize {
    bytes.iter().take(limit).take_while(|&&byte| byte == needle).count()
}

/// Number of occurrences of the needle.
pub fn count_byte(bytes: &[u8], needle: u8) -> usize {
    bytes.iter().filter(|&&byte| byte == needle).count()
}

/// Number of line feeds.
pub fn count_newlines(bytes: &[u8]) -> usize {
    count_byte(bytes, b'\n')
}

/// Count line feeds and report that every byte was processed individually.
pub fn count_newlines_with_stats(bytes: &[u8]) -> CountedNewlines {
    CountedNewlines {
        count: count_newlines(bytes),
        stats: ScanCursorStats { vector_chunks: 0, tail_bytes: bytes.len() },
    }
}

/// Visit each line feed in byte order.
pub fn for_each_newline(bytes: &[u8], mut f: impl FnMut(usize)) {
    for (index, &byte) in bytes.iter().enumerate() {
        if byte == b'\n' {
            f(index);
        }
    }
}

/// Visit each line feed in byte order, stopping at the first error.
pub fn try_for_each_newline<E>(
    bytes: &[u8],
    mut f: impl FnMut(usize) -> Result<(), E>,
) -> Result<(), E> {
    for (index, &byte) in bytes.iter().enumerate() {
        if byte == b'\n' {
            f(index)?;
        }
    }
    Ok(())
}

/// Position of the first quote or escape, or the slice length if absent.
pub fn find_string_or_escape(bytes: &[u8], quote: u8) -> usize {
    match find_byte2(bytes, quote, b'\\') {
        Some(index) => index,
        None => bytes.len(),
    }
}

/// Position of the first double quote, escape or JSON control byte.
pub fn find_json_string_special(bytes: &[u8]) -> usize {
    match bytes.iter().position(|&byte| byte == b'"' || byte == b'\\' || byte < 0x20) {
        Some(index) => index,
        None => bytes.len(),
    }
}

/// Classify structural bytes among the first 64 input bytes.
pub fn scan_structural_mask(bytes: &[u8]) -> StructuralMask {
    let mut mask =
        StructuralMask { braces: 0, quotes: 0, slashes: 0, backslashes: 0, newlines: 0, any: 0 };
    for (index, &byte) in bytes.iter().take(64).enumerate() {
        let bit = 1u64 << index;
        match byte {
            b'{' | b'}' => mask.braces |= bit,
            b'"' | b'\'' => mask.quotes |= bit,
            b'/' => mask.slashes |= bit,
            b'\\' => mask.backslashes |= bit,
            b'\n' => mask.newlines |= bit,
            _ => continue,
        }
        mask.any |= bit;
    }
    mask
}

/// Visit each structural byte and its index in byte order.
pub fn for_each_structural(bytes: &[u8], mut f: impl FnMut(usize, u8)) {
    for (index, &byte) in bytes.iter().enumerate() {
        if matches!(byte, b'{' | b'}' | b'"' | b'\'' | b'/' | b'\\' | b'\n') {
            f(index, byte);
        }
    }
}

/// Whether every byte is ASCII.
pub fn is_all_ascii(bytes: &[u8]) -> bool {
    bytes.iter().all(u8::is_ascii)
}

/// Number of equal byte pairs measured from the front of both slices.
pub fn common_prefix_len(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(a, b)| a == b).count()
}

/// Number of equal byte pairs measured from the end of both slices.
pub fn common_suffix_len(a: &[u8], b: &[u8]) -> usize {
    a.iter().rev().zip(b.iter().rev()).take_while(|(a, b)| a == b).count()
}
