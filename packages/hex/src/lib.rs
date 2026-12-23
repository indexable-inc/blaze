//! Hexadecimal (RFC 4648 section 8), the one implementation: digests, keys, record names and
//! tokens written as text and read back. It replaces bstd's `hex` module, blaze-format's `hex`
//! module and the private copies (`compiler/tools/dev/homes.txt` names this crate the home).
//!
//! Encoding is lowercase unless the name says `upper`, two digits a byte, high nibble first:
//!
//! - into the caller's buffer: [`encode_into`] (the written `&str`), [`encode_upper_into`];
//! - into a fixed array, sized by the type: [`encode_array`] (`let name: [u8; 64] =
//!   blaze_hex::encode_array(&digest);`, a compile error unless the array is twice the input);
//! - an integer's every nibble, most significant first: [`encode_u16`], [`encode_u32`],
//!   [`encode_u64`], [`encode_u128`] (a minimal or padded number in a text is blaze-text's
//!   `Writes::hex`/`hex_fixed`, formatting, not this);
//! - one byte, one nibble: [`byte`], [`byte_upper`], [`digit`], [`digit_upper`];
//! - appended to a `String<A>` in the caller's allocator: [`encode_append`], [`encode_in`];
//! - through `{}` with nothing allocated: [`Hex`] (`write!(f, "{}", Hex(&digest))`).
//!
//! Decoding takes exactly two digits a byte and nothing else (no sign, prefix, space or
//! separator), either case unless the name says `lower`, which reads only what the encoders
//! write (a token compared as text): [`decode_array`], [`decode_lower_array`] (both `const`),
//! [`decode_into`], [`decode_in`], [`decode_u64`]; one digit: [`nibble`], [`nibble_lower`]. A
//! refusal is a [`DecodeError`] naming the offset and the byte. [`decode_word`] checks eight
//! digits together when the caller only needs success or failure. [`is_encoding`] compares a text
//! with the encoding of bytes without writing it.
//!
//! Sixteen bytes encode at a time by a vector table lookup (`core::simd`'s `swizzle_dyn`,
//! moved from blaze-text), the tail by scalar arithmetic; the tests hold the two equal.

#![no_std]
#![feature(allocator_api, portable_simd, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;
use core::simd::Simd;

use blaze_own::{String, Vec};

#[cfg(test)]
mod tests;

/// The sixteen lowercase digits.
pub const LOWER: &[u8; 16] = b"0123456789abcdef";
/// The sixteen uppercase digits.
pub const UPPER: &[u8; 16] = b"0123456789ABCDEF";

/// The lowercase digit of `nibble`'s low four bits.
#[inline]
#[must_use]
pub const fn digit(nibble: u8) -> u8 {
    let n = nibble & 15;
    if n < 10 { b'0' + n } else { b'a' + (n - 10) }
}

/// The uppercase digit of `nibble`'s low four bits.
#[inline]
#[must_use]
pub const fn digit_upper(nibble: u8) -> u8 {
    let n = nibble & 15;
    if n < 10 { b'0' + n } else { b'A' + (n - 10) }
}

/// `value`'s two lowercase digits, high nibble first.
#[inline]
#[must_use]
pub const fn byte(value: u8) -> [u8; 2] {
    [digit(value >> 4), digit(value)]
}

/// `value`'s two uppercase digits, high nibble first (a percent-encoding's `%XX`).
#[inline]
#[must_use]
pub const fn byte_upper(value: u8) -> [u8; 2] {
    [digit_upper(value >> 4), digit_upper(value)]
}

/// The value of the digit `byte`, either case.
#[inline]
#[must_use]
pub const fn nibble(byte: u8) -> Option<u8> {
    let value = digit_value(byte, false);
    if value < 16 { Some(value) } else { None }
}

/// The value of the lowercase digit `byte`; an uppercase one is no digit here.
#[inline]
#[must_use]
pub const fn nibble_lower(byte: u8) -> Option<u8> {
    let value = digit_value(byte, true);
    if value < 16 { Some(value) } else { None }
}

// Bit 4 marks invalid input so a pair needs only one validity check.
#[inline(always)]
const fn digit_value(byte: u8, lower: bool) -> u8 {
    let number = byte.wrapping_sub(b'0');
    let letter = (byte | if lower { 0 } else { 32 }).wrapping_sub(b'a');
    if number < 10 { number } else if letter < 6 { letter + 10 } else { 16 }
}

/// Decode eight hexadecimal digits of either case, most significant nibble first.
#[inline(always)]
#[must_use]
pub const fn decode_word(text: [u8; 8]) -> Option<[u8; 4]> {
    const HIGH: u64 = 0x8080_8080_8080_8080;
    const ONES: u64 = 0x0101_0101_0101_0101;
    let raw = u64::from_le_bytes(text);
    let ascii = raw & !HIGH;
    let folded = ascii | (ONES * 32);
    // No sum carries between bytes. Bit 7 flips at the two ends of each
    // interval, so XOR marks exactly 0..9 and a..f in their respective lanes.
    let numbers = (ascii + ONES * (128 - 48)) ^ (ascii + ONES * (128 - 58));
    let letters = (folded + ONES * (128 - 97)) ^ (folded + ONES * (128 - 103));
    if ((numbers | letters) & !raw & HIGH) != HIGH {
        return None;
    }
    // A..F have low nibbles 1..6. Add 9 in just those lanes.
    let digits = (raw & (ONES * 15)) + ((letters & HIGH) >> 7) * 9;
    let [a, _, b, _, c, _, d, _] = ((digits << 4) | (digits >> 8)).to_le_bytes();
    Some([a, b, c, d])
}

/// The caller's buffer is shorter than the output.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutputTooSmall {
    /// The bytes the output needs.
    pub need: usize,
    /// The bytes the buffer has.
    pub have: usize,
}

impl fmt::Display for OutputTooSmall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "hex output needs {} bytes, the buffer has {}", self.need, self.have)
    }
}

impl core::error::Error for OutputTooSmall {}

/// Why a text is not the hex of the bytes asked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DecodeError {
    /// An odd number of digits: no whole bytes.
    OddLength { len: usize },
    /// Not the number of digits a fixed decode takes (`2 * N`).
    Length { expected: usize, actual: usize },
    /// The byte at `at` is no digit (of either case, or for a `lower` decode no lowercase one).
    NotADigit { at: usize, byte: u8 },
    /// The caller's buffer is shorter than the decoded bytes.
    OutputTooSmall(OutputTooSmall),
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DecodeError::OddLength { len } => write!(f, "hex text of {len} bytes, an odd number of digits"),
            DecodeError::Length { expected, actual } => {
                write!(f, "hex text of {actual} digits where {expected} were wanted")
            }
            DecodeError::NotADigit { at, byte } => write!(f, "byte {byte:#04x} at offset {at} is no hex digit"),
            DecodeError::OutputTooSmall(small) => small.fmt(f),
        }
    }
}

impl core::error::Error for DecodeError {}

/// The digits `len` bytes encode to; `None` past `usize`.
#[inline]
#[must_use]
pub const fn encoded_len(len: usize) -> Option<usize> {
    len.checked_mul(2)
}

type V16 = Simd<u8, 16>;

/// Sixteen bytes as 32 lowercase digits, high nibble first, by a vector table lookup.
#[inline(always)]
fn encode16(bytes: &[u8], out: &mut [u8]) {
    let table = V16::from_array(*LOWER);
    // Only complete 16-byte chunks enter this path.
    let v = V16::from_slice(bytes);
    let high = table.swizzle_dyn(v >> V16::splat(4));
    let low = table.swizzle_dyn(v & V16::splat(15));
    let (first, second) = high.interleave(low);
    for (place, digits) in out.chunks_exact_mut(16).zip([first, second]) {
        place.copy_from_slice(digits.as_array());
    }
}

/// Each byte gets exactly two slots. Only the lowercase path uses the SIMD table.
#[inline]
fn encode_exact(bytes: &[u8], out: &mut [u8], upper: bool) {
    let (bytes, out) = if upper {
        (bytes, out)
    } else {
        let blocks = bytes.chunks_exact(16);
        let rest = blocks.remainder();
        let mut places = out.chunks_exact_mut(32);
        for (block, place) in blocks.zip(places.by_ref()) {
            encode16(block, place);
        }
        (rest, places.into_remainder())
    };
    for (&b, pair) in bytes.iter().zip(out.chunks_exact_mut(2)) {
        pair.copy_from_slice(&if upper { byte_upper(b) } else { byte(b) });
    }
}

/// The scalar twin of the vector path, for the tests' oracle.
#[cfg(test)]
fn encode_scalar(bytes: &[u8], out: &mut [u8]) {
    for (&b, pair) in bytes.iter().zip(out.chunks_exact_mut(2)) {
        pair.copy_from_slice(&byte(b));
    }
}

fn encode_with<'o>(bytes: &[u8], out: &'o mut [u8], upper: bool) -> Result<&'o str, OutputTooSmall> {
    let have = out.len();
    let Some(need) = encoded_len(bytes.len()) else {
        return Err(OutputTooSmall { need: usize::MAX, have });
    };
    let Some(place) = out.get_mut(..need) else {
        return Err(OutputTooSmall { need, have });
    };
    Ok(encode_text(bytes, place, upper))
}

/// As in `encode_exact`, the caller supplies exactly two slots per byte.
fn encode_text<'o>(bytes: &[u8], out: &'o mut [u8], upper: bool) -> &'o str {
    encode_exact(bytes, out, upper);
    // Both digit ranges and every entry in the SIMD table are ASCII.
    core::str::from_utf8(out).unwrap_or_default()
}

/// Writes `bytes` in lowercase hex to the start of `out`; the written text.
pub fn encode_into<'o>(bytes: &[u8], out: &'o mut [u8]) -> Result<&'o str, OutputTooSmall> {
    encode_with(bytes, out, false)
}

/// Writes `bytes` in uppercase hex to the start of `out`; the written text.
pub fn encode_upper_into<'o>(bytes: &[u8], out: &'o mut [u8]) -> Result<&'o str, OutputTooSmall> {
    encode_with(bytes, out, true)
}

/// `bytes` in lowercase hex, in an array its type sizes: `let name: [u8; 64] =
/// encode_array(&digest);`. An array not twice the input is a compile error.
#[inline]
#[must_use]
pub fn encode_array<const N: usize, const OUT: usize>(bytes: &[u8; N]) -> [u8; OUT] {
    const { assert!(OUT == 2 * N, "a hex array holds two digits a byte") };
    let mut out = [0u8; OUT];
    encode_exact(bytes, &mut out, false);
    out
}

/// `bytes` in lowercase hex into the caller's array, as the written `&str`: a fixed digest's
/// name on the stack with no error to handle (`let mut name = [0u8; 64]; let name =
/// encode_array_str(&digest, &mut name);`). An array not twice the input is a compile error.
#[inline]
pub fn encode_array_str<'o, const N: usize, const OUT: usize>(bytes: &[u8; N], out: &'o mut [u8; OUT]) -> &'o str {
    const { assert!(OUT == 2 * N, "a hex array holds two digits a byte") };
    encode_text(bytes, out, false)
}

/// Every nibble of `value`, most significant first.
#[inline]
#[must_use]
pub const fn encode_u16(value: u16) -> [u8; 4] {
    encode_integer(&value.to_be_bytes())
}

/// Every nibble of `value`, most significant first.
#[inline]
#[must_use]
pub const fn encode_u32(value: u32) -> [u8; 8] {
    encode_integer(&value.to_be_bytes())
}

/// Every nibble of `value`, most significant first: the sixteen digits of a 64-bit name.
#[inline]
#[must_use]
pub const fn encode_u64(value: u64) -> [u8; 16] {
    encode_integer(&value.to_be_bytes())
}

/// Every nibble of `value`, most significant first.
#[inline]
#[must_use]
pub const fn encode_u128(value: u128) -> [u8; 32] {
    encode_integer(&value.to_be_bytes())
}

const fn encode_integer<const N: usize>(mut bytes: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    let mut slots: &mut [u8] = &mut out;
    while let ([b, rest @ ..], [high, low, tail @ ..]) = (bytes, slots) {
        let [hi, lo] = byte(*b);
        *high = hi;
        *low = lo;
        bytes = rest;
        slots = tail;
    }
    out
}

/// Appends `bytes` in lowercase hex to `out`, a string in the caller's allocator.
pub fn encode_append<A: Allocator>(bytes: &[u8], out: &mut String<A>) {
    if let Some(need) = encoded_len(bytes.len()) {
        out.reserve(need.min(4096));
    }
    // 32 bytes are 64 digits: a stack piece, pushed as one `&str`.
    let mut piece = [0u8; 64];
    for chunk in bytes.chunks(32) {
        match <&[u8; 32]>::try_from(chunk) {
            Ok(block) => out.push_str(encode_array_str(block, &mut piece)),
            Err(_) => {
                for digit in chunk.iter().copied().flat_map(byte) {
                    out.push(char::from(digit));
                }
            }
        }
    }
}

/// `bytes` in lowercase hex, in `alloc`.
pub fn encode_in<A: Allocator>(bytes: &[u8], alloc: A) -> String<A> {
    let mut out = String::new_in(alloc);
    encode_append(bytes, &mut out);
    out
}

/// `bytes` in lowercase hex through `{}` (and `{:?}`), with nothing allocated: `write!(f, "{}",
/// Hex(&digest))`. The one `Display` of bytes as hex, in place of each crate's own wrapper.
#[derive(Clone, Copy)]
pub struct Hex<'b>(pub &'b [u8]);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut piece = [0u8; 64];
        for chunk in self.0.chunks(32) {
            let Ok(encoded) = encode_into(chunk, &mut piece) else {
                return Err(fmt::Error);
            };
            f.write_str(encoded)?;
        }
        Ok(())
    }
}

impl fmt::Debug for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Whether `text` is what [`encode_into`] writes of `bytes`, compared without writing it.
#[must_use]
pub fn is_encoding(text: &str, bytes: &[u8]) -> bool {
    encoded_len(bytes.len()) == Some(text.len())
        && text.as_bytes().chunks_exact(2).zip(bytes).all(|(pair, &b)| pair == byte(b))
}

/// Decode one byte per pair and report the first bad digit.
const fn decode_with(lower: bool, mut text: &[u8], mut out: &mut [u8]) -> Result<(), DecodeError> {
    let expected = out.len().saturating_mul(2);
    let actual = text.len();
    let mut at = 0;
    while let [slot, tail @ ..] = out {
        let [a, b, rest @ ..] = text else {
            return Err(DecodeError::Length { expected, actual });
        };
        let high = digit_value(*a, lower);
        let low = digit_value(*b, lower);
        if (high | low) >= 16 {
            if high >= 16 {
                return Err(DecodeError::NotADigit { at, byte: *a });
            }
            return Err(DecodeError::NotADigit { at: at + 1, byte: *b });
        }
        *slot = (high << 4) | low;
        at += 2;
        text = rest;
        out = tail;
    }
    Ok(())
}

const fn decode_array_with<const N: usize>(lower: bool, text: &[u8]) -> Result<[u8; N], DecodeError> {
    let Some(expected) = encoded_len(N) else {
        return Err(DecodeError::Length { expected: usize::MAX, actual: text.len() });
    };
    if text.len() != expected {
        return Err(DecodeError::Length { expected, actual: text.len() });
    }
    let mut out = [0u8; N];
    match decode_with(lower, text, &mut out) {
        Ok(()) => Ok(out),
        Err(error) => Err(error),
    }
}

/// The `N` bytes `text` writes in hex of either case: exactly `2 * N` digits.
pub const fn decode_array<const N: usize>(text: &[u8]) -> Result<[u8; N], DecodeError> {
    decode_array_with(false, text)
}

/// The `N` bytes `text` writes in lowercase hex: exactly `2 * N` lowercase digits, what the
/// encoders write (a name or token compared as text has one spelling).
pub const fn decode_lower_array<const N: usize>(text: &[u8]) -> Result<[u8; N], DecodeError> {
    decode_array_with(true, text)
}

/// The `u64` whose sixteen digits (either case) `text` is: [`encode_u64`] backwards.
pub const fn decode_u64(text: &[u8]) -> Result<u64, DecodeError> {
    match decode_array::<8>(text) {
        Ok(bytes) => Ok(u64::from_be_bytes(bytes)),
        Err(error) => Err(error),
    }
}

/// Decodes `text` (either case) into the start of `out`; the bytes written.
pub fn decode_into(text: &[u8], out: &mut [u8]) -> Result<usize, DecodeError> {
    if text.len() % 2 != 0 {
        return Err(DecodeError::OddLength { len: text.len() });
    }
    let need = text.len() / 2;
    let have = out.len();
    let Some(place) = out.get_mut(..need) else {
        return Err(DecodeError::OutputTooSmall(OutputTooSmall { need, have }));
    };
    decode_with(false, text, place)?;
    Ok(need)
}

/// The bytes `text` (either case) writes, in `alloc`. Invalid input allocates nothing.
pub fn decode_in<A: Allocator>(text: &[u8], alloc: A) -> Result<Vec<u8, A>, DecodeError> {
    if text.len() % 2 != 0 {
        return Err(DecodeError::OddLength { len: text.len() });
    }
    if let Some((at, byte)) = text.iter().copied().enumerate().find(|&(_, b)| nibble(b).is_none()) {
        return Err(DecodeError::NotADigit { at, byte });
    }
    let mut out = Vec::new_in(alloc);
    out.resize(text.len() / 2, 0);
    decode_with(false, text, out.as_mut_slice())?;
    Ok(out)
}
