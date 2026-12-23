//! LEB128, the one implementation: what DWARF, `.eh_frame`, LSDAs, Mach-O's dyld opcodes and
//! export tries, the wasm binary format and blaze's own cold columns write numbers as. Moved
//! out of blaze-format (`leb`) so a leaf crate (blaze-code, blaze-export, blaze-kit, the git
//! crates) can take it without blaze-format; `compiler/tools/dev/homes.txt` names this crate the home.
//!
//! A value is 7 bits a byte, least significant first, the top bit of every byte but the last
//! set. Signed values are two's complement, the last byte's bit 6 their sign.
//!
//! Readers take the bytes and a position, move the position past the number, and leave it where
//! it was on an error. They refuse what doesn't fit: past 64 bits (more than [`MAX_LEN`] bytes,
//! or a 10th byte carrying more than bit 63), or for [`read_u32`] and [`read_i32`] past 32 bits
//! or 5 bytes, as the wasm spec does. A longer-than-needed encoding (`0x80 0x00` for 0) is read
//! as its value, which DWARF, Mach-O and wasm's padded relocations need; a format with one
//! spelling per value (a key, a record compared as bytes) reads with [`read_u64_shortest`],
//! [`read_i64_shortest`], [`read_u32_shortest`] or [`read_i32_shortest`], which refuse it as
//! [`LebError::NotShortest`].
//!
//! The decode has no loop past the first byte: with 8 bytes left, one load finds the last
//! byte from the clear top bits (`trailing_zeros`) and packs the 7-bit groups by three
//! shift-and-mask steps (the unrolled form of protobuf's `ReadVarint64` and `varint-simd`, no
//! BMI2 `pext`, which is slow on AMD before Zen 3). The encode is the same steps backwards and
//! one 8-byte store. docs/plan/design/bottom.md section 13 gives the bound.
//!
//! Writers append to `blaze_own::Vec<u8, A>` in the caller's allocator ([`write_u64_in`],
//! [`write_i64_in`]) or write into the caller's buffer ([`put_u64`], [`put_i64`], an error and
//! nothing written when it is too short), or return the bytes ([`encode_u64`], [`encode_i64`]).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Vec, blaze_int::Cast};

#[cfg(test)]
mod tests;

/// The most bytes a 64-bit value takes.
pub const MAX_LEN: usize = 10;

/// The bytes a wasm object leaves for an index or an address it relocates: a 32-bit value in
/// the padded form ([`padded_u32`], [`padded_i32`]).
pub const PADDED: usize = 5;

/// The top bit of each byte of a word: set on every byte of a LEB128 but its last.
const STOPS: u64 = 0x8080_8080_8080_8080;

/// The 56 bits 8 bytes of LEB128 hold.
const LOW56: u64 = (1 << 56) - 1;

/// Why bytes are not a LEB128, or a value does not fit where it is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LebError {
    /// The bytes end before the number's last byte.
    Truncated,
    /// The number is longer than its type allows, or its value past it.
    Overflow,
    /// A shortest-form read met a longer spelling of a value than it takes (`len` bytes where
    /// `shortest` do).
    NotShortest { len: usize, shortest: usize },
    /// The caller's buffer is shorter than the value's encoding.
    PlaceTooSmall { need: usize, have: usize },
}

impl fmt::Display for LebError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            LebError::Truncated => f.write_str("a LEB128 cut off by the end of its bytes"),
            LebError::Overflow => f.write_str("a LEB128 past the bits of its type"),
            LebError::NotShortest { len, shortest } => {
                write!(f, "a LEB128 of {len} bytes where its value takes {shortest}")
            }
            LebError::PlaceTooSmall { need, have } => {
                write!(f, "a LEB128 of {need} bytes, the buffer has {have}")
            }
        }
    }
}

impl core::error::Error for LebError {}

/// How many bytes `value` takes unsigned.
#[inline]
#[must_use]
pub const fn len_u64(value: u64) -> usize {
    // Force at least one bit, then count the groups before the highest bit.
    let bits = u64::BITS - (value | 1).leading_zeros();
    Cast::<u32, usize>::widen(1 + (bits - 1) / 7)
}

/// How many bytes `value` takes signed: its bits past its sign, and the sign.
#[inline]
#[must_use]
pub const fn len_i64(value: i64) -> usize {
    let bits_below_sign = u64::BITS - (value ^ (value >> 63)).leading_zeros();
    Cast::<u32, usize>::widen(1 + bits_below_sign / 7)
}

/// Spreads the low 56 bits of `value` 7 to a byte, each byte's top bit clear.
#[inline]
const fn spread(value: u64) -> u64 {
    let x = value & LOW56;
    let x = (x & 0x0fff_ffff) | ((x & 0x00ff_ffff_f000_0000) << 4);
    let x = (x & 0x0000_3fff_0000_3fff) | ((x & 0x0fff_c000_0fff_c000) << 2);
    (x & 0x007f_007f_007f_007f) | ((x & 0x3f80_3f80_3f80_3f80) << 1)
}

/// [`spread`] backwards: the low 7 bits of each byte of `word`, packed into 56 bits.
#[inline]
const fn compact(word: u64) -> u64 {
    let x = word & !STOPS;
    let x = (x & 0x007f_007f_007f_007f) | ((x & 0x7f00_7f00_7f00_7f00) >> 1);
    let x = (x & 0x0000_3fff_0000_3fff) | ((x & 0x3fff_0000_3fff_0000) >> 2);
    (x & 0x0000_0000_0fff_ffff) | ((x & 0x0fff_ffff_0000_0000) >> 4)
}

/// The top bits of the first `len - 1` bytes of a word, for `len` from 1 to 8; all 8 past it.
#[inline]
const fn continues(len: usize) -> u64 {
    match len {
        1..=8 => STOPS & ((1u64 << (8 * (len - 1))) - 1),
        _ => STOPS,
    }
}

/// The `len` bytes of `value` (the first `len` of the array): the low 8 in one word, the 9th
/// and 10th after it. `signed` says whether a 10th byte extends bit 63 or holds it.
#[inline]
const fn encode(value: u64, len: usize, signed: bool) -> [u8; MAX_LEN] {
    let [a, b, c, d, e, f, g, h] = (spread(value) | continues(len)).to_le_bytes();
    let [.., high] = value.to_le_bytes();
    let ninth = (high & 0x7f) | if len == MAX_LEN { 0x80 } else { 0 };
    let sign = high >> 7;
    let tenth = match signed {
        true => sign * 0x7f,
        false => sign,
    };
    [a, b, c, d, e, f, g, h, ninth, tenth]
}

/// `value` unsigned: the first `.1` bytes of `.0`.
#[inline]
#[must_use]
pub const fn encode_u64(value: u64) -> ([u8; MAX_LEN], usize) {
    let len = len_u64(value);
    (encode(value, len, false), len)
}

/// `value` signed: the first `.1` bytes of `.0`.
#[inline]
#[must_use]
pub const fn encode_i64(value: i64) -> ([u8; MAX_LEN], usize) {
    let len = len_i64(value);
    (encode(u64::from_ne_bytes(value.to_ne_bytes()), len, true), len)
}

/// One word when the spare capacity allows it. The writer commits only the
/// encoded prefix, so an exactly sized destination never grows for padding.
#[inline]
fn store_bytes(bytes: &[u8; MAX_LEN], len: usize, spare: usize) -> &[u8] {
    let store = if len < 8 && spare >= 8 { 8 } else { len };
    bytes.get(..store).unwrap_or(bytes)
}

/// Appends `value` unsigned to `out`, a vector in the caller's allocator.
#[inline]
pub fn write_u64_in<A: Allocator>(out: &mut Vec<u8, A>, value: u64) {
    match u8::try_from(value) {
        Ok(byte) if byte < 0x80 => out.push(byte),
        Ok(_) | Err(_) => {
            let (bytes, len) = encode_u64(value);
            let start = out.len();
            let stored = store_bytes(&bytes, len, out.capacity() - start);
            out.extend_from_slice(stored);
            out.truncate(start + len);
        }
    }
}

/// Appends `value` signed to `out`, a vector in the caller's allocator.
#[inline]
pub fn write_i64_in<A: Allocator>(out: &mut Vec<u8, A>, value: i64) {
    match i8::try_from(value) {
        Ok(small) if (-64..64).contains(&small) => {
            out.push(u8::from_ne_bytes(small.to_ne_bytes()) & 0x7f)
        }
        Ok(_) | Err(_) => {
            let (bytes, len) = encode_i64(value);
            let start = out.len();
            let stored = store_bytes(&bytes, len, out.capacity() - start);
            out.extend_from_slice(stored);
            out.truncate(start + len);
        }
    }
}

/// Writes the first `len` of `bytes` at the start of `place`, or nothing when it is shorter.
#[inline]
fn put(place: &mut [u8], bytes: &[u8; MAX_LEN], len: usize) -> Result<usize, LebError> {
    let have = place.len();
    let encoded = bytes.get(..len).ok_or(LebError::Overflow)?;
    match place.get_mut(..len) {
        Some(head) => {
            head.copy_from_slice(encoded);
            Ok(len)
        }
        None => Err(LebError::PlaceTooSmall { need: len, have }),
    }
}

/// Writes `value` unsigned at the start of `place`, touching only the bytes it takes, and says
/// how many that is; [`LebError::PlaceTooSmall`] and nothing written when `place` is shorter.
#[inline]
pub fn put_u64(place: &mut [u8], value: u64) -> Result<usize, LebError> {
    let (bytes, len) = encode_u64(value);
    put(place, &bytes, len)
}

/// Writes `value` signed at the start of `place`, as [`put_u64`] does.
#[inline]
pub fn put_i64(place: &mut [u8], value: i64) -> Result<usize, LebError> {
    let (bytes, len) = encode_i64(value);
    put(place, &bytes, len)
}

/// `value` unsigned in exactly [`PADDED`] bytes: what a wasm object leaves for an index the
/// linker writes.
#[inline]
#[must_use]
pub const fn padded_u32(value: u32) -> [u8; PADDED] {
    padded(Cast::<u32, u64>::widen(value))
}

/// `value` signed in exactly [`PADDED`] bytes, as [`padded_u32`].
#[inline]
#[must_use]
pub const fn padded_i32(value: i32) -> [u8; PADDED] {
    padded(u64::from_ne_bytes(Cast::<i32, i64>::widen(value).to_ne_bytes()))
}

#[inline]
const fn padded(value: u64) -> [u8; PADDED] {
    let [a, b, c, d, e, ..] = (spread(value) | continues(PADDED)).to_le_bytes();
    [a, b, c, d, e]
}

/// Writes `value` unsigned in exactly `place.len()` bytes, 1 to [`MAX_LEN`]: the padded form a
/// patched field keeps its size with. [`LebError::Overflow`] when it takes more, and then
/// nothing is written.
pub fn put_padded_u64(place: &mut [u8], value: u64) -> Result<(), LebError> {
    if place.is_empty() || place.len() > MAX_LEN || len_u64(value) > place.len() {
        return Err(LebError::Overflow);
    }
    let len = place.len();
    put(place, &encode(value, len, false), len).map(|_| ())
}

/// Writes `value` signed in exactly `place.len()` bytes, as [`put_padded_u64`].
pub fn put_padded_i64(place: &mut [u8], value: i64) -> Result<(), LebError> {
    if place.is_empty() || place.len() > MAX_LEN || len_i64(value) > place.len() {
        return Err(LebError::Overflow);
    }
    let len = place.len();
    let bits = u64::from_ne_bytes(value.to_ne_bytes());
    put(place, &encode(bits, len, true), len).map(|_| ())
}

/// Load a full word only when all eight bytes are present.
#[inline]
fn first_word(rest: &[u8]) -> Option<u64> {
    let &[a, b, c, d, e, f, g, h, ..] = rest else {
        return None;
    };
    Some(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
}

/// An unsigned value at the start of `rest`, with how many bytes it took: the reader under
/// every unsigned one, for a caller holding a slice rather than a position.
#[inline]
pub fn decode_u64(rest: &[u8]) -> Result<(u64, usize), LebError> {
    match rest.first() {
        Some(&byte) if byte < 0x80 => return Ok((u64::from(byte), 1)),
        None => return Err(LebError::Truncated),
        Some(_) => {}
    }
    let Some(word) = first_word(rest) else {
        return decode_short(rest).map(|(value, len, _)| (value, len));
    };
    let ends = !word & STOPS;
    if ends != 0 {
        let stop = ends.trailing_zeros();
        return Ok((compact(word & (u64::MAX >> (63 - stop))), byte_count(stop)));
    }
    let low = compact(word);
    let ninth = *rest.get(8).ok_or(LebError::Truncated)?;
    if ninth < 0x80 {
        return Ok((low | (u64::from(ninth) << 56), 9));
    }
    match *rest.get(9).ok_or(LebError::Truncated)? {
        tenth @ 0..=1 => Ok((low | (u64::from(ninth & 0x7f) << 56) | (u64::from(tenth) << 63), 10)),
        _ => Err(LebError::Overflow),
    }
}

/// The bytes up to and including the stop bit at `stop` of a word.
#[inline]
const fn byte_count(stop: u32) -> usize {
    Cast::<u32, usize>::widen(stop / 8 + 1)
}

/// A value in `rest`, fewer than 8 bytes: its bits, its length, and its bit count.
#[inline]
fn decode_short(rest: &[u8]) -> Result<(u64, usize, u32), LebError> {
    let mut value = 0;
    let mut bits = 0u32;
    for (at, &byte) in rest.iter().enumerate() {
        value |= u64::from(byte & 0x7f) << bits;
        bits += 7;
        if byte < 0x80 {
            return Ok((value, at + 1, bits));
        }
    }
    Err(LebError::Truncated)
}

/// A signed value at the start of `rest`, with how many bytes it took, as [`decode_u64`].
#[inline]
pub fn decode_i64(rest: &[u8]) -> Result<(i64, usize), LebError> {
    match rest.first() {
        Some(&byte) if byte < 0x80 => return Ok(((i64::from(byte) << 57) >> 57, 1)),
        None => return Err(LebError::Truncated),
        Some(_) => {}
    }
    let Some(word) = first_word(rest) else {
        let (value, len, bits) = decode_short(rest)?;
        return Ok((sign_extend(value, bits), len));
    };
    let ends = !word & STOPS;
    if ends != 0 {
        let stop = ends.trailing_zeros();
        let len = byte_count(stop);
        let value = compact(word & (u64::MAX >> (63 - stop)));
        return Ok((sign_extend(value, 7 * (stop / 8 + 1)), len));
    }
    let low = compact(word);
    let ninth = *rest.get(8).ok_or(LebError::Truncated)?;
    if ninth < 0x80 {
        return Ok((sign_extend(low | (u64::from(ninth) << 56), 63), 9));
    }
    match *rest.get(9).ok_or(LebError::Truncated)? {
        tenth @ (0 | 0x7f) => {
            let high = (u64::from(ninth & 0x7f) << 56) | (u64::from(tenth & 1) << 63);
            Ok((sign_extend(low | high, 64), 10))
        }
        _ => Err(LebError::Overflow),
    }
}

/// Move the highest payload bit to the sign position, then shift back arithmetically.
/// Decoded payloads have 7 to 64 bits.
#[inline]
fn sign_extend(value: u64, bits: u32) -> i64 {
    let unused = 64 - bits;
    i64::from_ne_bytes((value << unused).to_ne_bytes()) >> unused
}

/// Reads an unsigned value at `*at` in `bytes`, moving `*at` past it.
#[inline]
pub fn read_u64(bytes: &[u8], at: &mut usize) -> Result<u64, LebError> {
    let (value, len) = decode_u64(bytes.get(*at..).ok_or(LebError::Truncated)?)?;
    *at += len;
    Ok(value)
}

/// Reads a signed value at `*at` in `bytes`, moving `*at` past it.
#[inline]
pub fn read_i64(bytes: &[u8], at: &mut usize) -> Result<i64, LebError> {
    let (value, len) = decode_i64(bytes.get(*at..).ok_or(LebError::Truncated)?)?;
    *at += len;
    Ok(value)
}

#[inline]
fn require_shortest(len: usize, shortest: usize) -> Result<(), LebError> {
    if len != shortest {
        return Err(LebError::NotShortest { len, shortest });
    }
    Ok(())
}

/// Reads an unsigned value as [`read_u64`], refusing any spelling longer than its shortest
/// ([`LebError::NotShortest`]): one byte string per value, for keys and records compared as
/// bytes.
#[inline]
pub fn read_u64_shortest(bytes: &[u8], at: &mut usize) -> Result<u64, LebError> {
    let (value, len) = decode_u64(bytes.get(*at..).ok_or(LebError::Truncated)?)?;
    require_shortest(len, len_u64(value))?;
    *at += len;
    Ok(value)
}

/// Reads a signed value as [`read_i64`], refusing any spelling longer than its shortest.
#[inline]
pub fn read_i64_shortest(bytes: &[u8], at: &mut usize) -> Result<i64, LebError> {
    let (value, len) = decode_i64(bytes.get(*at..).ok_or(LebError::Truncated)?)?;
    require_shortest(len, len_i64(value))?;
    *at += len;
    Ok(value)
}

/// Five continuation bytes already prove overflow, even at end of input.
#[inline]
fn decode_32(bytes: &[u8], at: usize) -> Result<(u64, usize, u32), LebError> {
    let rest = bytes.get(at..).ok_or(LebError::Truncated)?;
    if let Some(word) = first_word(rest) {
        let stop = (!word & STOPS).trailing_zeros();
        if byte_count(stop) > PADDED {
            return Err(LebError::Overflow);
        }
        let value = compact(word & (u64::MAX >> (63 - stop)));
        return Ok((value, byte_count(stop), 7 * (stop / 8 + 1)));
    }
    match decode_short(rest.get(..PADDED).unwrap_or(rest)) {
        Err(LebError::Truncated) if rest.len() >= PADDED => Err(LebError::Overflow),
        Err(err) => Err(err),
        Ok(decoded) => Ok(decoded),
    }
}

/// Reads an unsigned value of at most 5 bytes and 32 bits, as wasm's `u32`.
#[inline]
pub fn read_u32(bytes: &[u8], at: &mut usize) -> Result<u32, LebError> {
    let (value, len, _) = decode_32(bytes, *at)?;
    let Ok(value) = u32::try_from(value) else {
        return Err(LebError::Overflow);
    };
    *at += len;
    Ok(value)
}

/// Reads a signed value of at most 5 bytes and 32 bits, as wasm's `i32`.
#[inline]
pub fn read_i32(bytes: &[u8], at: &mut usize) -> Result<i32, LebError> {
    let (value, len, bits) = decode_32(bytes, *at)?;
    let signed = sign_extend(value, bits);
    let Ok(value) = i32::try_from(signed) else {
        return Err(LebError::Overflow);
    };
    *at += len;
    Ok(value)
}

/// Reads a 32-bit unsigned value as [`read_u32`], refusing redundant zero groups.
#[inline]
pub fn read_u32_shortest(bytes: &[u8], at: &mut usize) -> Result<u32, LebError> {
    let mut end = *at;
    let value = read_u32(bytes, &mut end)?;
    require_shortest(end - *at, len_u64(u64::from(value)))?;
    *at = end;
    Ok(value)
}

/// Reads a 32-bit signed value as [`read_i32`], refusing redundant sign groups.
#[inline]
pub fn read_i32_shortest(bytes: &[u8], at: &mut usize) -> Result<i32, LebError> {
    let mut end = *at;
    let value = read_i32(bytes, &mut end)?;
    require_shortest(end - *at, len_i64(i64::from(value)))?;
    *at = end;
    Ok(value)
}

/// Moves `*at` past a signed or unsigned 64-bit value without decoding it.
#[inline]
pub fn skip(bytes: &[u8], at: &mut usize) -> Result<(), LebError> {
    let rest = bytes.get(*at..).ok_or(LebError::Truncated)?;
    let len = match first_word(rest) {
        Some(word) => match !word & STOPS {
            0 => match *rest.get(8).ok_or(LebError::Truncated)? {
                0..=0x7f => 9,
                0x80..=0xff => match *rest.get(9).ok_or(LebError::Truncated)? {
                    0 | 1 | 0x7f => 10,
                    _ => return Err(LebError::Overflow),
                },
            },
            ends => byte_count(ends.trailing_zeros()),
        },
        None => rest.iter().position(|&byte| byte < 0x80).ok_or(LebError::Truncated)? + 1,
    };
    *at += len;
    Ok(())
}
