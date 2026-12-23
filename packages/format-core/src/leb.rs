//! LEB128, the one implementation: what DWARF, `.eh_frame`, LSDAs, Mach-O's dyld opcodes and
//! export tries, the wasm binary format and blaze's own cold columns write numbers as.
//!
//! A value is 7 bits a byte, least significant first, the top bit of every byte but the last
//! set. Signed values are two's complement, the last byte's bit 6 their sign.
//!
//! Readers take the bytes and a position, move the position past the number, and leave it where
//! it was on an error. They refuse what doesn't fit: past 64 bits (more than [`MAX_LEN`] bytes,
//! or a 10th byte carrying more than bit 63), or for [`read_u32`] and [`read_i32`] past 32 bits
//! or 5 bytes, as the wasm spec does.
//!
//! The decode has no loop past the first byte: with 8 bytes left, one load finds the last
//! byte from the clear top bits (`trailing_zeros`) and packs the 7-bit groups by three
//! shift-and-mask steps (the unrolled form of protobuf's `ReadVarint64` and `varint-simd`, no
//! BMI2 `pext`, which is slow on AMD before Zen 3). The encode is the same steps backwards and
//! one 8-byte store. docs/plan/design/bottom.md section 13 gives the bound.
//!
//! The writers append to the caller's capability vector using the same allocator as teardown.
#![blaze::sans_io]
#![forbid(unsafe_code)]

use blaze_own::{Alloc, blaze_int::idx, cap::Vec};
use core::fmt;

/// The most bytes a 64-bit value takes.
pub const MAX_LEN: usize = 10;

/// The bytes a wasm object leaves for an index or an address it relocates: a 32-bit value in
/// the padded form ([`padded_u32`], [`padded_i32`]).
pub const PADDED: usize = 5;

/// The top bit of each byte of a word: set on every byte of a LEB128 but its last.
const STOPS: u64 = 0x8080_8080_8080_8080;

/// The 56 bits 8 bytes of LEB128 hold.
const LOW56: u64 = (1 << 56) - 1;

/// Why bytes are not a LEB128.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LebError {
    /// The bytes end before the number's last byte.
    Truncated,
    /// The number is longer than its type allows, or its value past it.
    Overflow,
}

impl From<core::num::TryFromIntError> for LebError {
    fn from(_error: core::num::TryFromIntError) -> Self {
        Self::Overflow
    }
}

impl LebError {
    pub const fn as_str(self) -> &'static str {
        match self {
            LebError::Truncated => "a LEB128 cut off by the end of its bytes",
            LebError::Overflow => "a LEB128 past the bits of its type",
        }
    }
}

impl fmt::Display for LebError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl core::error::Error for LebError {}

/// Bytes needed for a LEB128 value with `bits` significant bits.
#[inline]
const fn leb_len(bits: u32) -> usize {
    let bytes = bits / 7 + if bits % 7 == 0 { 0 } else { 1 };
    match bytes {
        1 => 1,
        2 => 2,
        3 => 3,
        4 => 4,
        5 => 5,
        6 => 6,
        7 => 7,
        8 => 8,
        9 => 9,
        _ => 10,
    }
}

/// How many bytes `value` takes unsigned.
#[inline]
pub const fn len_u64(value: u64) -> usize {
    leb_len(u64::BITS - (value | 1).leading_zeros())
}

/// How many bytes `value` takes signed: its bits past its sign, and the sign.
#[inline]
pub const fn len_i64(value: i64) -> usize {
    leb_len(u64::BITS + 1 - (value ^ (value >> 63)).leading_zeros())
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
    let tenth = if high < 0x80 { 0 } else if signed { 0x7f } else { 1 };
    [a, b, c, d, e, f, g, h, ninth, tenth]
}

/// Appends the first `len` of `bytes`: one 8-byte store when the vector has room for 8, so a
/// vector sized exactly never grows for it.
#[inline]
fn append(out: &mut Vec<u8>, bytes: &[u8; MAX_LEN], len: usize) using alloc: Alloc<'_> {
    if len <= 8 && out.capacity() - out.len() >= 8 {
        let start = out.len();
        let [a, b, c, d, e, f, g, h, ..] = *bytes;
        out.extend_from_slice(&[a, b, c, d, e, f, g, h]);
        out.truncate(start + len);
    } else if let Some(slice) = bytes.get(..len) {
        out.extend_from_slice(slice);
    }
}

/// Appends a u64 value in LEB128 form.
#[inline]
pub fn write_u64_in(out: &mut Vec<u8>, value: u64) using alloc: Alloc<'_> {
    if value < 0x80 {
        let [low, ..] = value.to_le_bytes();
        out.push(low);
        return;
    }
    let len = len_u64(value);
    append(out, &encode(value, len, false), len);
}

/// Appends an i64 value in LEB128 form.
#[inline]
pub fn write_i64_in(out: &mut Vec<u8>, value: i64) using alloc: Alloc<'_> {
    if (-64..64).contains(&value) {
        let [low, ..] = value.to_le_bytes();
        out.push(low & 0x7f);
        return;
    }
    let len = len_i64(value);
    append(out, &encode(u64::from_le_bytes(value.to_le_bytes()), len, true), len);
}

/// Writes `value` unsigned at the start of `place`, touching only the bytes it takes, and says
/// how many that is. Returns zero without writing when the destination is too short.
#[inline]
pub fn put_u64(place: &mut [u8], value: u64) -> usize {
    let len = len_u64(value);
    let encoded = encode(value, len, false);
    let (Some(dst), Some(src)) = (place.get_mut(..len), encoded.get(..len)) else {
        return 0;
    };
    dst.copy_from_slice(src);
    len
}

/// Writes `value` signed at the start of `place`, as [`put_u64`] does.
#[inline]
pub fn put_i64(place: &mut [u8], value: i64) -> usize {
    let len = len_i64(value);
    let encoded = encode(u64::from_le_bytes(value.to_le_bytes()), len, true);
    let (Some(dst), Some(src)) = (place.get_mut(..len), encoded.get(..len)) else {
        return 0;
    };
    dst.copy_from_slice(src);
    len
}

/// `value` unsigned in exactly [`PADDED`] bytes: what a wasm object leaves for an index the
/// linker writes.
#[inline]
pub const fn padded_u32(value: u32) -> [u8; PADDED] {
    let [a, b, c, d] = value.to_le_bytes();
    let wide = u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]);
    let [a, b, c, d, e, ..] = (spread(wide) | continues(PADDED)).to_le_bytes();
    [a, b, c, d, e]
}

/// `value` signed in exactly [`PADDED`] bytes, as [`padded_u32`].
#[inline]
pub const fn padded_i32(value: i32) -> [u8; PADDED] {
    let [a, b, c, d] = value.to_le_bytes();
    let sign = if value < 0 { 0xffu8 } else { 0u8 };
    let wide = u64::from_le_bytes([a, b, c, d, sign, sign, sign, sign]);
    let [a, b, c, d, e, ..] = (spread(wide) | continues(PADDED)).to_le_bytes();
    [a, b, c, d, e]
}

/// Writes `value` unsigned in exactly `place.len()` bytes, 1 to [`MAX_LEN`]: the padded form a
/// patched field keeps its size with. [`LebError::Overflow`] when it takes more, and then
/// nothing is written.
pub fn put_padded_u64(place: &mut [u8], value: u64) -> Result<(), LebError> {
    if place.is_empty() || place.len() > MAX_LEN || len_u64(value) > place.len() {
        return Err(LebError::Overflow);
    }
    let last = place.len() - 1;
    for (at, byte) in place.iter_mut().enumerate() {
        let [low, ..] = (value >> (7 * at).min(63)).to_le_bytes();
        let bits = low & 0x7f;
        *byte = if at == last { bits } else { bits | 0x80 };
    }
    Ok(())
}

/// Writes `value` signed in exactly `place.len()` bytes, as [`put_padded_u64`].
pub fn put_padded_i64(place: &mut [u8], value: i64) -> Result<(), LebError> {
    if place.is_empty() || place.len() > MAX_LEN || len_i64(value) > place.len() {
        return Err(LebError::Overflow);
    }
    let last = place.len() - 1;
    for (at, byte) in place.iter_mut().enumerate() {
        let [low, ..] = (value >> (7 * at).min(63)).to_le_bytes();
        let bits = low & 0x7f;
        *byte = if at == last { bits } else { bits | 0x80 };
    }
    Ok(())
}

/// After eight continuation bytes only bits 56..64 remain. Validate the
/// terminator before packing those bits, including for a skip of either kind.
enum Encoding {
    Signed,
    Unsigned,
    Either,
}

struct VerifiedTail {
    high: u8,
    len: usize,
}

impl VerifiedTail {
    #[inline]
    fn read(rest: &[u8], encoding: Encoding) -> Result<Self, LebError> {
        let ninth = *rest.get(8).ok_or(LebError::Truncated)?;
        if ninth < 0x80 {
            let high = match encoding {
                Encoding::Signed => ninth | ((ninth & 0x40) << 1),
                Encoding::Unsigned | Encoding::Either => ninth,
            };
            return Ok(Self { high, len: 9 });
        }
        let tenth = *rest.get(9).ok_or(LebError::Truncated)?;
        let valid = match encoding {
            Encoding::Signed => matches!(tenth, 0 | 0x7f),
            Encoding::Unsigned => tenth <= 1,
            Encoding::Either => matches!(tenth, 0 | 1 | 0x7f),
        };
        if !valid {
            return Err(LebError::Overflow);
        }
        // The ninth continuation bit already occupies the bit-63 position.
        let high = if tenth == 0 { ninth & 0x7f } else { ninth };
        Ok(Self { high, len: MAX_LEN })
    }
}

/// An unsigned value at the start of `rest`, with how many bytes it took.
#[inline]
fn decode_u64(rest: &[u8]) -> Result<(u64, usize), LebError> {
    match rest.first() {
        Some(&byte) if byte < 0x80 => return Ok((u64::from(byte), 1)),
        None => return Err(LebError::Truncated),
        Some(_) => {}
    }
    let Some(word) = crate::derive_record::read_le_array::<8>(rest, 0) else {
        return decode_short(rest).map(|(value, len, _)| (value, len));
    };
    let word = u64::from_le_bytes(word);
    let ends = !word & STOPS;
    if ends != 0 {
        let stop = ends.trailing_zeros();
        return Ok((compact(word & (u64::MAX >> (63 - stop))), idx(stop / 8 + 1)));
    }
    let tail = VerifiedTail::read(rest, Encoding::Unsigned)?;
    Ok((compact(word) | (u64::from(tail.high) << 56), tail.len))
}

/// A value in `rest`, fewer than 8 bytes: its bits, its length, and its bit count.
#[inline]
fn decode_short(rest: &[u8]) -> Result<(u64, usize, usize), LebError> {
    let mut value = 0;
    for (at, &byte) in rest.iter().take(7).enumerate() {
        value |= u64::from(byte & 0x7f) << (7 * at);
        if byte < 0x80 {
            return Ok((value, at + 1, 7 * (at + 1)));
        }
    }
    Err(LebError::Truncated)
}

/// A signed value at the start of `rest`, with how many bytes it took.
#[inline]
fn decode_i64(rest: &[u8]) -> Result<(i64, usize), LebError> {
    match rest.first() {
        Some(&byte) if byte < 0x80 => return Ok(((i64::from(byte) << 57) >> 57, 1)),
        None => return Err(LebError::Truncated),
        Some(_) => {}
    }
    let Some(word) = crate::derive_record::read_le_array::<8>(rest, 0) else {
        let (value, len, bits) = decode_short(rest)?;
        return Ok((i64::from_le_bytes((value << (64 - bits)).to_le_bytes()) >> (64 - bits), len));
    };
    let word = u64::from_le_bytes(word);
    let ends = !word & STOPS;
    if ends != 0 {
        let stop = ends.trailing_zeros();
        let len = stop / 8 + 1;
        let unused = 64 - 7 * len;
        let value = compact(word & (u64::MAX >> (63 - stop)));
        return Ok((i64::from_le_bytes((value << unused).to_le_bytes()) >> unused, idx(len)));
    }
    let tail = VerifiedTail::read(rest, Encoding::Signed)?;
    let bits = compact(word) | (u64::from(tail.high) << 56);
    Ok((i64::from_le_bytes(bits.to_le_bytes()), tail.len))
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

/// A fifth continuation byte already proves overflow, even without a terminator.
#[inline]
fn decode_32<T>(
    bytes: &[u8],
    at: usize,
    decode: impl FnOnce(&[u8]) -> Result<(T, usize), LebError>,
) -> Result<(T, usize), LebError> {
    let rest = bytes.get(at..).ok_or(LebError::Truncated)?;
    match decode(rest) {
        Err(LebError::Truncated) if rest.len() >= PADDED => Err(LebError::Overflow),
        Ok((_, len)) if len > PADDED => Err(LebError::Overflow),
        Err(error) => Err(error),
        Ok(decoded) => Ok(decoded),
    }
}

/// Reads an unsigned value of at most 5 bytes and 32 bits, as wasm's `u32`.
#[inline]
pub fn read_u32(bytes: &[u8], at: &mut usize) -> Result<u32, LebError> {
    let (value, len) = decode_32(bytes, *at, decode_u64)?;
    let value = u32::try_from(value)?;
    *at += len;
    Ok(value)
}

/// Reads a signed value of at most 5 bytes and 32 bits, as wasm's `i32`.
#[inline]
pub fn read_i32(bytes: &[u8], at: &mut usize) -> Result<i32, LebError> {
    let (value, len) = decode_32(bytes, *at, decode_i64)?;
    let value = i32::try_from(value)?;
    *at += len;
    Ok(value)
}

/// Moves `*at` past a signed or unsigned value of at most [`MAX_LEN`] bytes, not decoding it.
#[inline]
pub fn skip(bytes: &[u8], at: &mut usize) -> Result<(), LebError> {
    let rest = bytes.get(*at..).ok_or(LebError::Truncated)?;
    let len = match crate::derive_record::read_le_array::<8>(rest, 0) {
        Some(word) => match !u64::from_le_bytes(word) & STOPS {
            0 => VerifiedTail::read(rest, Encoding::Either)?.len,
            ends => idx(ends.trailing_zeros() / 8 + 1),
        },
        None => rest.iter().position(|&byte| byte < 0x80).ok_or(LebError::Truncated)? + 1,
    };
    *at += len;
    Ok(())
}

#[cfg(test)]
#[test]
fn continuation_past_bit_31_is_overflow_without_a_terminator() {
    let bytes = [0x80; MAX_LEN];
    for count in 1..MAX_LEN {
        let mut at = 1;
        let error = if count < PADDED { LebError::Truncated } else { LebError::Overflow };
        assert_eq!(read_u32(&bytes[..=count], &mut at), Err(error));
        assert_eq!(at, 1);
        assert_eq!(read_i32(&bytes[..=count], &mut at), Err(error));
        assert_eq!(at, 1);
    }
    assert_eq!(read_u32(&padded_u32(1), &mut 0), Ok(1));
    assert_eq!(read_i32(&padded_i32(-1), &mut 0), Ok(-1));
}

#[cfg(test)]
#[test]
fn skip_accepts_exactly_the_union_of_signed_and_unsigned_last_bytes() {
    let mut bytes = [0x80; MAX_LEN];
    for last in 0..=u8::MAX {
        bytes[MAX_LEN - 1] = last;
        let unsigned = match last {
            0 => Ok(0),
            1 => Ok(1u64 << 63),
            _ => Err(LebError::Overflow),
        };
        let signed = match last {
            0 => Ok(0),
            0x7f => Ok(i64::MIN),
            _ => Err(LebError::Overflow),
        };
        assert_eq!(read_u64(&bytes, &mut 0), unsigned);
        assert_eq!(read_i64(&bytes, &mut 0), signed);
        let valid = unsigned.is_ok() || signed.is_ok();
        let mut at = 0;
        assert_eq!(skip(&bytes, &mut at), if valid { Ok(()) } else { Err(LebError::Overflow) });
        assert_eq!(at, if valid { MAX_LEN } else { 0 });
    }
}
