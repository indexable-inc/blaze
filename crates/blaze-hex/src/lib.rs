//! Hexadecimal (RFC 4648 section 8), the one implementation: digests, keys, record names and
//! tokens written as text and read back. It replaces bstd's `hex` module, blaze-format's `hex`
//! module and the private copies (`tools/homes.txt` names this crate the home).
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
//! refusal is a [`DecodeError`] naming the offset and the byte. [`is_encoding`] compares a text
//! with the encoding of bytes without writing it.
//!
//! Sixteen bytes encode at a time by a vector table lookup (`core::simd`'s `swizzle_dyn`,
//! moved from blaze-text), the tail by the scalar table; the tests hold the two equal.

#![no_std]
#![feature(allocator_api, portable_simd, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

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

/// Not a digit, in [`EITHER`] and [`LOWER_ONLY`]: any value above 15 would do.
const BAD: u8 = 0x10;

/// The value of each byte as a digit of either case, or [`BAD`].
const EITHER: [u8; 256] = nibbles(true);
/// The value of each byte as a lowercase digit, or [`BAD`].
const LOWER_ONLY: [u8; 256] = nibbles(false);

const fn nibbles(upper: bool) -> [u8; 256] {
    let mut table = [BAD; 256];
    let mut at = 0;
    while at < 10 {
        table[b'0' as usize + at] = at as u8;
        at += 1;
    }
    let mut at = 0;
    while at < 6 {
        table[b'a' as usize + at] = 10 + at as u8;
        if upper {
            table[b'A' as usize + at] = 10 + at as u8;
        }
        at += 1;
    }
    table
}

/// The lowercase digit of `nibble`'s low four bits.
#[inline]
#[must_use]
pub const fn digit(nibble: u8) -> u8 {
    LOWER[(nibble & 0x0f) as usize]
}

/// The uppercase digit of `nibble`'s low four bits.
#[inline]
#[must_use]
pub const fn digit_upper(nibble: u8) -> u8 {
    UPPER[(nibble & 0x0f) as usize]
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
    match EITHER[byte as usize] {
        BAD => None,
        value => Some(value),
    }
}

/// The value of the lowercase digit `byte`; an uppercase one is no digit here.
#[inline]
#[must_use]
pub const fn nibble_lower(byte: u8) -> Option<u8> {
    match LOWER_ONLY[byte as usize] {
        BAD => None,
        value => Some(value),
    }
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
fn encode16(bytes: &[u8; 16]) -> [u8; 32] {
    let table = V16::from_array(*LOWER);
    let v = V16::from_array(*bytes);
    let high = table.swizzle_dyn(v >> V16::splat(4));
    let low = table.swizzle_dyn(v & V16::splat(15));
    let (first, second) = high.interleave(low);
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(first.as_array());
    out[16..].copy_from_slice(second.as_array());
    out
}

/// `bytes` into `out` (exactly twice as long) with `table`'s digits: sixteen at a time by
/// [`encode16`] for the lowercase table, the rest a byte at a time.
#[inline]
fn encode_exact(bytes: &[u8], out: &mut [u8], upper: bool) {
    let (blocks, rest) = bytes.as_chunks::<16>();
    let (wide, tail) = out.as_chunks_mut::<32>();
    match upper {
        false => {
            for (block, place) in blocks.iter().zip(wide) {
                *place = encode16(block);
            }
        }
        true => {
            for (block, place) in blocks.iter().zip(wide) {
                for (&b, pair) in block.iter().zip(place.as_chunks_mut::<2>().0) {
                    *pair = byte_upper(b);
                }
            }
        }
    }
    for (&b, pair) in rest.iter().zip(tail.as_chunks_mut::<2>().0) {
        *pair = if upper { byte_upper(b) } else { byte(b) };
    }
}

/// The scalar twin of the vector path, for the tests' oracle.
#[cfg(test)]
fn encode_scalar(bytes: &[u8], out: &mut [u8]) {
    for (&b, pair) in bytes.iter().zip(out.as_chunks_mut::<2>().0) {
        *pair = byte(b);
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
    match core::str::from_utf8(out) {
        Ok(text) => text,
        Err(error) => unreachable!("hex digits are ASCII: {error}"),
    }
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
    let [a, b] = value.to_be_bytes();
    let ([a0, a1], [b0, b1]) = (byte(a), byte(b));
    [a0, a1, b0, b1]
}

/// Every nibble of `value`, most significant first.
#[inline]
#[must_use]
pub const fn encode_u32(value: u32) -> [u8; 8] {
    let bytes = value.to_be_bytes();
    let mut out = [0u8; 8];
    let mut at = 0;
    while at < 4 {
        let [high, low] = byte(bytes[at]);
        out[2 * at] = high;
        out[2 * at + 1] = low;
        at += 1;
    }
    out
}

/// Every nibble of `value`, most significant first: the sixteen digits of a 64-bit name.
#[inline]
#[must_use]
pub const fn encode_u64(value: u64) -> [u8; 16] {
    let bytes = value.to_be_bytes();
    let mut out = [0u8; 16];
    let mut at = 0;
    while at < 8 {
        let [high, low] = byte(bytes[at]);
        out[2 * at] = high;
        out[2 * at + 1] = low;
        at += 1;
    }
    out
}

/// Every nibble of `value`, most significant first.
#[inline]
#[must_use]
pub const fn encode_u128(value: u128) -> [u8; 32] {
    let bytes = value.to_be_bytes();
    let mut out = [0u8; 32];
    let mut at = 0;
    while at < 16 {
        let [high, low] = byte(bytes[at]);
        out[2 * at] = high;
        out[2 * at + 1] = low;
        at += 1;
    }
    out
}

/// Appends `bytes` in lowercase hex to `out`, a string in the caller's allocator.
pub fn encode_append<A: Allocator>(bytes: &[u8], out: &mut String<A>) {
    if let Some(need) = encoded_len(bytes.len()) {
        out.reserve(need);
    }
    // 32 bytes are 64 digits: a stack piece, pushed as one `&str`.
    let mut piece = [0u8; 64];
    for chunk in bytes.chunks(32) {
        out.push_str(encode_text(chunk, &mut piece[..chunk.len() * 2], false));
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
            f.write_str(encode_text(chunk, &mut piece[..chunk.len() * 2], false))?;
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
        && text.as_bytes().as_chunks::<2>().0.iter().zip(bytes).all(|(pair, &b)| *pair == byte(b))
}

/// `text`'s digits into `out`, `table` saying which bytes are digits: the one body of every
/// decoder. The first bad digit is named; `out` is unspecified on an error.
const fn decode_with(table: &[u8; 256], text: &[u8], out: &mut [u8]) -> Result<(), DecodeError> {
    let mut at = 0;
    while at < out.len() {
        let (high_byte, low_byte) = (text[2 * at], text[2 * at + 1]);
        let (high, low) = (table[high_byte as usize], table[low_byte as usize]);
        if high == BAD {
            return Err(DecodeError::NotADigit { at: 2 * at, byte: high_byte });
        }
        if low == BAD {
            return Err(DecodeError::NotADigit { at: 2 * at + 1, byte: low_byte });
        }
        out[at] = (high << 4) | low;
        at += 1;
    }
    Ok(())
}

const fn decode_array_with<const N: usize>(table: &[u8; 256], text: &[u8]) -> Result<[u8; N], DecodeError> {
    let Some(expected) = encoded_len(N) else {
        return Err(DecodeError::Length { expected: usize::MAX, actual: text.len() });
    };
    if text.len() != expected {
        return Err(DecodeError::Length { expected, actual: text.len() });
    }
    let mut out = [0u8; N];
    match decode_with(table, text, &mut out) {
        Ok(()) => Ok(out),
        Err(error) => Err(error),
    }
}

/// The `N` bytes `text` writes in hex of either case: exactly `2 * N` digits.
pub const fn decode_array<const N: usize>(text: &[u8]) -> Result<[u8; N], DecodeError> {
    decode_array_with(&EITHER, text)
}

/// The `N` bytes `text` writes in lowercase hex: exactly `2 * N` lowercase digits, what the
/// encoders write (a name or token compared as text has one spelling).
pub const fn decode_lower_array<const N: usize>(text: &[u8]) -> Result<[u8; N], DecodeError> {
    decode_array_with(&LOWER_ONLY, text)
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
    if !text.len().is_multiple_of(2) {
        return Err(DecodeError::OddLength { len: text.len() });
    }
    let need = text.len() / 2;
    let have = out.len();
    let Some(place) = out.get_mut(..need) else {
        return Err(DecodeError::OutputTooSmall(OutputTooSmall { need, have }));
    };
    decode_with(&EITHER, text, place)?;
    Ok(need)
}

/// The bytes `text` (either case) writes, in `alloc`. Invalid input allocates nothing.
pub fn decode_in<A: Allocator>(text: &[u8], alloc: A) -> Result<Vec<u8, A>, DecodeError> {
    if !text.len().is_multiple_of(2) {
        return Err(DecodeError::OddLength { len: text.len() });
    }
    if let Some(at) = text.iter().position(|&byte| nibble(byte).is_none()) {
        return Err(DecodeError::NotADigit { at, byte: text[at] });
    }
    let mut out = Vec::new_in(alloc);
    out.resize(text.len() / 2, 0);
    decode_with(&EITHER, text, out.as_mut_slice())?;
    Ok(out)
}
