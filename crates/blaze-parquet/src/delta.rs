//! Parquet's delta encodings (https://parquet.apache.org/docs/file-format/data-pages/encodings/):
//! DELTA_BINARY_PACKED for integers, DELTA_LENGTH_BYTE_ARRAY and DELTA_BYTE_ARRAY for text.
//!
//! DELTA_BINARY_PACKED is a header (the block's values, its miniblocks, the values in all, the
//! first value zigzagged) then blocks of [`BLOCK`] deltas: the block's least delta (zigzagged),
//! each miniblock's width (a byte each) and the miniblocks, [`MINI`] deltas less the least each,
//! bit-packed (blaze-columns' layout, which is Parquet's). An INT32 column's deltas are taken in
//! 32-bit wrapping arithmetic, as parquet-mr writes them, so a width is at most 32; a reader
//! that adds in 64 bits and keeps the low 32 gets the same values.
//!
//! DELTA_LENGTH_BYTE_ARRAY is the lengths in DELTA_BINARY_PACKED, then the bytes end to end.
//! DELTA_BYTE_ARRAY is each text's prefix shared with the one before (its length, delta-packed)
//! then the rest as DELTA_LENGTH_BYTE_ARRAY: sorted paths and names cost their new suffix.

use core::alloc::Allocator;

use blaze_columns::enc::bits;
use blaze_int::Int;
use blaze_own::Vec;

use crate::{
    levels::{self, Refused},
    thrift::{varint, zigzag},
};

/// Deltas a block holds.
pub(crate) const BLOCK: usize = 128;
/// Miniblocks a block holds.
pub(crate) const MINIS: usize = 4;
/// Deltas a miniblock holds.
pub(crate) const MINI: usize = BLOCK / MINIS;

/// `n` integers (value `i` is `value(i)`) as DELTA_BINARY_PACKED, appended to `out`; `narrow`
/// takes the deltas of INT32s.
pub(crate) fn encode<A: Allocator, V: Into<Option<i64>>>(out: &mut Vec<u8, A>, n: usize, narrow: bool, value: impl Fn(usize) -> V) -> Result<(), Refused> {
    if i32::try_from(n).is_err() {
        return Err(Refused);
    }
    let value = |i| value(i).into().ok_or(Refused);
    let delta = |i: usize| -> Result<i64, Refused> {
        let (cur, prev) = (value(i)?, value(i.checked_sub(1).ok_or(Refused)?)?);
        Ok(if narrow {
            i64::from(cur.truncate_to::<i32>().wrapping_sub(prev.truncate_to::<i32>()))
        } else {
            cur.wrapping_sub(prev)
        })
    };
    varint(out, BLOCK.widen_to::<u64>())?;
    varint(out, MINIS.widen_to::<u64>())?;
    varint(out, n.widen_to::<u64>())?;
    varint(out, zigzag(if n == 0 { 0 } else { value(0)? }))?;
    let mut start = 1;
    while start < n {
        let end = (start + BLOCK).min(n);
        let least = (start..end).try_fold(i64::MAX, |min, i| delta(i).map(|d| min.min(d)))?;
        // The delta past the least, as the miniblock packs it.
        let packed = |i: usize| -> Result<u64, Refused> {
            Ok(if narrow {
                u32::from_ne_bytes(delta(i)?.truncate_to::<i32>().wrapping_sub(least.truncate_to::<i32>()).to_ne_bytes()).into()
            } else {
                u64::from_ne_bytes(delta(i)?.wrapping_sub(least).to_ne_bytes())
            })
        };
        varint(out, zigzag(least))?;
        let mut widths = [0u8; MINIS];
        for (m, width) in widths.iter_mut().enumerate() {
            let from = start + m * MINI;
            let max = (from..(from + MINI).min(end)).try_fold(0u64, |max, i| packed(i).map(|p| max.max(p)))?;
            *width = bits::width_of(max);
        }
        if out.try_extend_from_slice(&widths).is_err() {
            return Err(Refused);
        }
        for (m, &width) in widths.iter().enumerate() {
            let from = start + m * MINI;
            if from >= end {
                // No deltas left: the miniblock's width is written (0), its body is not.
                break;
            }
            // A miniblock is packed whole: past the last delta, zeros.
            levels::pack_values(MINI, width, out, |j| if from + j < end { packed(from + j) } else { Ok(0) })?;
        }
        start = end;
    }
    Ok(())
}

/// Why delta-encoded values could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DeltaError {
    /// The bytes end inside the values.
    Truncated,
    /// A header or a width that says something impossible.
    Corrupt(&'static str),
}

fn read_varint(bytes: &[u8], at: &mut usize, width: u8) -> Result<u64, DeltaError> {
    let raw = if width == 32 {
        blaze_leb128::read_u32(bytes, at).map(u64::from)
    } else {
        blaze_leb128::read_u64(bytes, at)
    };
    raw.map_err(|error| match error {
        blaze_leb128::LebError::Truncated => DeltaError::Truncated,
        blaze_leb128::LebError::Overflow
        | blaze_leb128::LebError::NotShortest { .. }
        | blaze_leb128::LebError::PlaceTooSmall { .. } => DeltaError::Corrupt("an invalid delta varint"),
    })
}

fn unzigzag(raw: u64) -> i64 {
    blaze_kit::codec::unzigzag(raw)
}

/// DELTA_BINARY_PACKED integers at the start of `bytes`, each given to `each` (in 64-bit
/// wrapping arithmetic: an INT32's are its low 32 bits). At most `most` are read; the values
/// the header says, and the bytes read.
pub(crate) fn decode(bytes: &[u8], most: usize, each: impl FnMut(i64)) -> Result<(usize, usize), DeltaError> {
    decode_width(bytes, most, 64, each)
}

/// INT32 values, including byte lengths and prefix lengths, wrap at 32 bits.
pub(crate) fn decode_i32(bytes: &[u8], most: usize, mut each: impl FnMut(i64)) -> Result<(usize, usize), DeltaError> {
    decode_width(bytes, most, 32, |value| each(i64::from(value.truncate_to::<i32>())))
}

fn decode_width(bytes: &[u8], most: usize, bits_per_value: u8, mut each: impl FnMut(i64)) -> Result<(usize, usize), DeltaError> {
    let mut at = 0;
    let Ok(block) = usize::try_from(read_varint(bytes, &mut at, 32)?) else {
        return Err(DeltaError::Corrupt("a block past memory"));
    };
    let Ok(minis) = usize::try_from(read_varint(bytes, &mut at, 32)?) else {
        return Err(DeltaError::Corrupt("miniblocks past memory"));
    };
    let Ok(total) = usize::try_from(read_varint(bytes, &mut at, 32)?) else {
        return Err(DeltaError::Corrupt("values past memory"));
    };
    let mut value = unzigzag(read_varint(bytes, &mut at, bits_per_value)?);
    let mini = block.checked_div(minis)
        .ok_or(DeltaError::Corrupt("a block not of miniblocks of a multiple of 32 values"))?;
    if block == 0 || block % 128 != 0 || block.checked_rem(minis) != Some(0) || mini % 32 != 0 || block > 1 << 16 {
        return Err(DeltaError::Corrupt("a block not of miniblocks of a multiple of 32 values"));
    }
    if total > most.min(crate::read::MOST_EXPANDED_VALUES) {
        return Err(DeltaError::Corrupt("more delta values than the page has room for"));
    }
    if total == 0 {
        return Ok((0, at));
    }
    each(value);
    let mut left = total - 1;
    let mut scratch = [0u64; 512];
    while left > 0 {
        let least = unzigzag(read_varint(bytes, &mut at, bits_per_value)?);
        let end = at.checked_add(minis).ok_or(DeltaError::Truncated)?;
        let widths = bytes.get(at..end).ok_or(DeltaError::Truncated)?;
        at = end;
        for &width in widths {
            if left == 0 {
                break;
            }
            if width > bits_per_value {
                return Err(DeltaError::Corrupt("a miniblock wider than its physical type"));
            }
            let len = bits::packed_len(mini, width);
            let end = at.checked_add(len).ok_or(DeltaError::Truncated)?;
            let data = bytes.get(at..).ok_or(DeltaError::Truncated)?;
            let take = mini.min(left);
            levels::unpack(data, len, width, take, &mut scratch, |packed| {
                value = value.wrapping_add(least).wrapping_add(i64::from_ne_bytes(packed.to_ne_bytes()));
                each(value);
            }).map_err(|err| match err {
                levels::LevelError::Truncated => DeltaError::Truncated,
                levels::LevelError::Width | levels::LevelError::Header => DeltaError::Corrupt("invalid miniblock layout"),
            })?;
            at = end;
            left -= take;
        }
    }
    Ok((total, at))
}

#[test]
fn delta_limits_precede_first_value_and_respect_varint_width() {
    let mut emitted = 0;
    // A block of 128, four miniblocks, 2^24 + 1 values and a zero first value.
    let large = [128, 1, 4, 129, 128, 128, 8, 0];
    assert!(matches!(decode(&large, usize::MAX, |_| emitted += 1), Err(DeltaError::Corrupt(_))));
    // Six bytes for 128 or zero would fit numerically after decoding into u64.
    let block = [128, 129, 128, 128, 128, 0, 4, 1, 0];
    assert!(decode(&block, 1, |_| emitted += 1).is_err());
    let first = [128, 1, 4, 1, 128, 128, 128, 128, 128, 0];
    assert!(decode_i32(&first, 1, |_| emitted += 1).is_err());
    assert_eq!(emitted, 0);
}

/// `n` texts (text `i` is `text(i)`) as DELTA_LENGTH_BYTE_ARRAY.
pub(crate) fn encode_lengths<'t, A: Allocator>(out: &mut Vec<u8, A>, n: usize, text: impl Fn(usize) -> Option<&'t [u8]>) -> Result<(), Refused> {
    encode(out, n, true, |i| {
        let Ok(len) = i32::try_from(text(i)?.len()) else { return None };
        Some(i64::from(len))
    })?;
    for i in 0..n {
        if out.try_extend_from_slice(text(i).ok_or(Refused)?).is_err() {
            return Err(Refused);
        }
    }
    Ok(())
}

/// The bytes `a` and `b` begin with alike.
fn shared(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// `n` texts as DELTA_BYTE_ARRAY.
pub(crate) fn encode_prefixed<'t, A: Allocator>(out: &mut Vec<u8, A>, n: usize, text: impl Fn(usize) -> Option<&'t [u8]>) -> Result<(), Refused> {
    let prefix = |i: usize| if i == 0 { Some(0) } else { Some(shared(text(i - 1)?, text(i)?)) };
    encode(out, n, true, |i| {
        let Ok(len) = i32::try_from(prefix(i)?) else { return None };
        Some(i64::from(len))
    })?;
    encode_lengths(out, n, |i| text(i)?.get(prefix(i)?..))
}

/// The bytes DELTA_BYTE_ARRAY would take for `n` texts, without writing them: the suffixes,
/// and about a byte a text for the two delta-packed lengths.
pub(crate) fn prefixed_size<'t>(n: usize, text: impl Fn(usize) -> Option<&'t [u8]>) -> Result<usize, Refused> {
    (0..n).try_fold(n, |size, i| {
        let current = text(i).ok_or(Refused)?;
        let prefix = if i == 0 { 0 } else { shared(text(i - 1).ok_or(Refused)?, current) };
        Ok(size.saturating_add(current.len() - prefix))
    })
}
