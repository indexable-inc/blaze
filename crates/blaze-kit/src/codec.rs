//! Integer column codecs blaze-parquet lacks: zigzag, unsigned LEB128 and a delta column on
//! them, for sorted or slowly changing integers (positions, ids, times in a profile).
//!
//! Bit-packing and Parquet's RLE/bit-packed hybrid are not here: their one home is
//! blaze-parquet (`src/levels.rs`), which writes them to the spec for its pages. The varint and
//! zigzag of blaze-parquet's Thrift writer (`src/thrift.rs`) are the same functions as these and
//! can move here.
//!
//! # Formats
//!
//! - Zigzag maps `0, -1, 1, -2, ..` to `0, 1, 2, 3, ..`, so a small magnitude of either sign is
//!   a small unsigned number.
//! - LEB128 writes 7 bits a byte, least significant first, the high bit set on every byte but
//!   the last: 1 byte below 128, at most 10 for a `u64`. A reader refuses an 11th byte and a
//!   10th byte with more than its one meaningful bit, and requires the shortest spelling.
//! - A delta column writes each value's difference from the one before (the first's from 0),
//!   wrapping, zigzagged, as LEB128. The count is the caller's (a page header holds it).
//!
//! # Floor
//!
//! A delta column is `ceil(bits / 7)` bytes a value, where `bits` is the width of its zigzagged
//! difference: one byte a value for differences in `-64..64`. The encoder measures the exact
//! size first and reserves it once, so it writes in one pass with no growth; the decoder reads
//! each byte once. Both are byte at a time (no SIMD varint decode).
//!
//! # Measured (`examples/codec.rs`, release, one Mac run, 2026-11-15)
//!
//! Sorted positions with gaps below 300: the delta column is 4.5 times smaller than 8-byte
//! values, 3.8 ns a value to encode and 1.7 to decode.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, Vec, cap};

use crate::error::overflow;
use crate::plant::{self, Plant};

/// Why bytes did not decode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodecError {
    /// The bytes ended inside a value: the value at byte `at`, the `index`th asked for.
    Truncated { at: usize, index: usize },
    /// The value at byte `at` exceeds a `u64` or uses more bytes than necessary.
    Overlong { at: usize },
    /// Room for the encoding could not be had; nothing was written.
    Alloc(AllocFailure),
}

impl From<AllocFailure> for CodecError {
    fn from(failure: AllocFailure) -> CodecError {
        CodecError::Alloc(failure)
    }
}

impl fmt::Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CodecError::Truncated { at, index } => write!(f, "blaze_kit::codec: bytes end in value {index}, at byte {at}"),
            CodecError::Overlong { at } => write!(f, "blaze_kit::codec: overlong or overflowing LEB128 at byte {at}"),
            CodecError::Alloc(failure) => write!(f, "blaze_kit::codec: {failure}"),
        }
    }
}

/// `0, -1, 1, -2, ..` to `0, 1, 2, 3, ..`.
#[inline]
pub const fn zigzag(value: i64) -> u64 {
    (u64::from_ne_bytes(value.to_ne_bytes()) << 1) ^ u64::from_ne_bytes((value >> 63).to_ne_bytes())
}

/// The inverse of [`zigzag`].
#[inline]
pub const fn unzigzag(value: u64) -> i64 {
    i64::from_ne_bytes((value >> 1).to_ne_bytes()) ^ i64::from_ne_bytes((value & 1).to_ne_bytes()).wrapping_neg()
}

/// Encode into caller scratch and expose only the initialized prefix.
#[inline]
fn uleb128(value: u64, buf: &mut [u8; 10]) -> Result<&[u8], AllocFailure> {
    let (bytes, mut n) = blaze_leb128::encode_u64(value);
    *buf = bytes;
    if n == 10 && plant::on(Plant::LebDropsLastByte) {
        n -= 1;
    }
    buf.get(..n).ok_or_else(|| overflow("blaze_kit::codec LEB128 buffer", 0, n))
}

/// Appends `value` as LEB128; refused with nothing written.
pub fn write_uleb128(value: u64, out: &mut cap::Vec<u8>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    out.try_extend_from_slice(uleb128(value, &mut [0; 10])?)
}

/// The LEB128 value at `*at` in `bytes`, moving `*at` past it; `index` names the value in an
/// error.
#[inline]
pub fn read_uleb128(bytes: &[u8], at: &mut usize, index: usize) -> Result<u64, CodecError> {
    let start = *at;
    blaze_leb128::read_u64_shortest(bytes, at).map_err(|error| match error {
        blaze_leb128::LebError::Overflow | blaze_leb128::LebError::NotShortest { .. } => CodecError::Overlong { at: start },
        blaze_leb128::LebError::Truncated
        | blaze_leb128::LebError::PlaceTooSmall { .. } => CodecError::Truncated { at: start, index },
    })
}

/// Appends `values` as a delta column (see the module); refused with nothing written.
pub fn delta_encode<A: core::alloc::Allocator>(values: &[i64], out: &mut Vec<u8, A>) -> Result<(), CodecError> {
    let mut size = 0usize;
    let mut last = 0i64;
    for &value in values {
        let width = blaze_leb128::len_u64(zigzag(value.wrapping_sub(last)));
        size = size.checked_add(width).ok_or_else(|| overflow("blaze_kit::codec delta", size, width))?;
        last = value;
    }
    out.try_reserve(size)?;
    let start = out.len();
    let mut last = 0i64;
    for &value in values {
        let delta = zigzag(value.wrapping_sub(last));
        if let Err(failure) = uleb128(delta, &mut [0; 10]).and_then(|bytes| out.try_extend_from_slice(bytes)) {
            out.truncate(start);
            return Err(CodecError::Alloc(failure));
        }
        last = value;
    }
    Ok(())
}

/// Fills `out` from the delta column at the start of `bytes`; the bytes read. `out.len()` is
/// the count written.
pub fn delta_decode(bytes: &[u8], out: &mut [i64]) -> Result<usize, CodecError> {
    let mut at = 0;
    let mut last = 0i64;
    for (index, slot) in out.iter_mut().enumerate() {
        last = last.wrapping_add(unzigzag(read_uleb128(bytes, &mut at, index)?));
        *slot = last;
    }
    Ok(at)
}
