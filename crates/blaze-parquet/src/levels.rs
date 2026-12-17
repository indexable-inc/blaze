//! The RLE/bit-packed hybrid (https://parquet.apache.org/docs/file-format/data-pages/encodings/,
//! "Run Length Encoding / Bit-Packing Hybrid"): definition and repetition levels, a dictionary
//! page's indices and a BOOLEAN column's RLE values.
//!
//! A run is a varint header and its values: `count << 1` and one value in `ceil(width / 8)`
//! little-endian bytes (a repeated run), or `groups << 1 | 1` and `groups * 8` values packed
//! `width` bits each, least significant bit first (a bit-packed run). The encoder writes a
//! repeated run wherever eight or more equal values follow each other, and packs the rest in
//! runs of at most 63 groups (the most parquet-mr writes; every reader reads them).
//!
//! A bit-packed run is blaze-columns' bit-packing layout (`enc::bits`, value `i` at bit
//! `i * width`, least significant first): it packs and unpacks them, the one copy of the kernel.

use core::alloc::Allocator;

use blaze_columns::enc::bits;
use blaze_int::Int;
use blaze_own::Vec;

use crate::thrift::varint;

/// The fewest bits that hold every value up to `max`.
pub(crate) const fn bit_width(max: u32) -> u8 {
    // At most 32: it fits.
    let [width, ..] = (u32::BITS - max.leading_zeros()).to_le_bytes();
    width
}

/// The most groups of eight one bit-packed run is written with.
const GROUPS: usize = 63;

/// Whole groups of eight, including a partial final group.
pub(crate) fn groups_of_eight(n: usize) -> usize {
    n / 8 + usize::from(n % 8 != 0)
}

/// The packed run exceeds format or allocator limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Refused;

#[cfg(test)]
pub(crate) fn encode<A: Allocator>(
    out: &mut Vec<u8, A>,
    n: usize,
    width: u8,
    value: impl Fn(usize) -> u32,
) -> Result<(), Refused> {
    try_encode(out, n, width, |i| Some(value(i)))
}

/// `n` values (value `i` is `value(i)`, each below `1 << width`) in the hybrid, appended to
/// `out`.
pub(crate) fn try_encode<A: Allocator>(
    out: &mut Vec<u8, A>,
    n: usize,
    width: u8,
    value: impl Fn(usize) -> Option<u32>,
) -> Result<(), Refused> {
    if width > 32 || i32::try_from(n).is_err() {
        return Err(Refused);
    }
    if width == 0 {
        // Every value is 0: one repeated run of no value bytes says so.
        if n > 0 {
            varint(out, n.widen_to::<u64>() << 1)?;
        }
        return Ok(());
    }
    let value = |i| value(i).ok_or(Refused);
    let (mut at, mut packed) = (0, 0);
    while at < n {
        let first = value(at)?;
        let mut run = 1;
        while at + run < n && value(at + run)? == first {
            run += 1;
        }
        // A repeated run may start only where the packed values before it fill whole groups:
        // the first few of the run's values fill the last group.
        let fill = (8 - (at - packed) % 8) % 8;
        if run >= fill + 8 {
            pack(out, packed, at + fill, width, &value)?;
            repeat(out, first, run - fill, width)?;
            packed = at + run;
        }
        at += run;
    }
    pack(out, packed, n, width, &value)
}

fn repeat<A: Allocator>(out: &mut Vec<u8, A>, value: u32, count: usize, width: u8) -> Result<(), Refused> {
    varint(out, count.widen_to::<u64>() << 1)?;
    if out.try_extend_from_slice(value.to_le_bytes().get(..groups_of_eight(usize::from(width))).ok_or(Refused)?).is_err() {
        return Err(Refused);
    }
    Ok(())
}

/// Values `from..to` as bit-packed runs, the last group filled with zeros.
fn pack<A: Allocator>(
    out: &mut Vec<u8, A>,
    from: usize,
    to: usize,
    width: u8,
    value: &impl Fn(usize) -> Result<u32, Refused>,
) -> Result<(), Refused> {
    let mut start = from;
    while start < to {
        let len = (to - start).min(GROUPS * 8);
        let groups = groups_of_eight(len);
        varint(out, (groups.widen_to::<u64>() << 1) | 1)?;
        // `groups * 8 * width` bits are whole bytes: the fill packs as zeros.
        pack_values(groups * 8, width, out, |j| if j < len { value(start + j).map(u64::from) } else { Ok(0) })?;
        start += len;
    }
    Ok(())
}

/// The bit kernel takes an infallible callback. Discard the whole run if a value is missing.
pub(crate) fn pack_values<A: Allocator>(
    count: usize,
    width: u8,
    out: &mut Vec<u8, A>,
    value: impl Fn(usize) -> Result<u64, Refused>,
) -> Result<(), Refused> {
    let start = out.len();
    let error = core::cell::Cell::new(None);
    if bits::pack(count, width, out, |i| match value(i) {
        Ok(v) => v,
        Err(err) => {
            error.set(Some(err));
            0
        }
    }).is_err() {
        return Err(Refused);
    }
    if let Some(err) = error.get() {
        out.truncate(start);
        return Err(err);
    }
    Ok(())
}

/// Why levels or indices could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LevelError {
    /// The bytes end inside a run.
    Truncated,
    /// A width past 32 bits.
    Width,
    /// A run's header past what it could hold.
    Header,
}

/// Values unpacked at once: 64 groups.
const PIECE: usize = 512;

/// `count` values of `width` bits from the hybrid in `bytes`, each given to `each`. Values a
/// last run has past `count` must be padding in its final packed group. Returns the bytes read.
pub(crate) fn decode(bytes: &[u8], width: u8, count: usize, mut each: impl FnMut(u32)) -> Result<usize, LevelError> {
    if width > 32 {
        return Err(LevelError::Width);
    }
    // Even a zero-width run can emit the entire page without consuming a value byte.
    if count > crate::read::MOST_EXPANDED_VALUES {
        return Err(LevelError::Header);
    }
    let value_bytes = groups_of_eight(usize::from(width));
    let mut at = 0;
    let mut left = count;
    let mut unpacked = [0u64; PIECE];
    while left > 0 {
        let header = read_varint(bytes, &mut at)?;
        let Ok(run) = usize::try_from(header >> 1) else {
            return Err(LevelError::Header);
        };
        if run == 0 {
            return Err(LevelError::Header);
        }
        if header & 1 == 0 {
            if run > left {
                return Err(LevelError::Header);
            }
            let end = at.checked_add(value_bytes).ok_or(LevelError::Header)?;
            let raw = bytes.get(at..end).ok_or(LevelError::Truncated)?;
            at = end;
            let mut value = 0u32;
            for (i, byte) in raw.iter().enumerate() {
                value |= u32::from(*byte) << (8 * i);
            }
            if bit_width(value) > width {
                return Err(LevelError::Header);
            }
            for _ in 0..run {
                each(value);
            }
            left -= run;
        } else {
            let values = run.checked_mul(8).ok_or(LevelError::Header)?;
            let len = run.checked_mul(usize::from(width)).ok_or(LevelError::Header)?;
            let end = at.checked_add(len).ok_or(LevelError::Header)?;
            if run > groups_of_eight(left) || i32::try_from(values).is_err() {
                return Err(LevelError::Header);
            }
            let data = bytes.get(at..).ok_or(LevelError::Truncated)?;
            let wanted = values.min(left);
            unpack(data, len, width, wanted, &mut unpacked, |it| each(it.truncate_to::<u32>()))?;
            at = end;
            left -= wanted;
        }
    }
    Ok(at)
}

/// The first `count` values of width `w` packed in the first `len` bytes of `data` (which may
/// go on past them), given to `each`, a piece of [`PIECE`] at a time through `bits::unpack`:
/// straight from `data` where its eight-byte loads stay inside it, else from a padded copy.
pub(crate) fn unpack(
    data: &[u8],
    len: usize,
    w: u8,
    count: usize,
    scratch: &mut [u64; PIECE],
    mut each: impl FnMut(u64),
) -> Result<(), LevelError> {
    if w > 64 {
        return Err(LevelError::Width);
    }
    if count > crate::read::MOST_EXPANDED_VALUES {
        return Err(LevelError::Header);
    }
    let packed = data.get(..len).ok_or(LevelError::Truncated)?;
    let mut done = 0;
    while done < count {
        let take = (count - done).min(PIECE);
        // Pieces start on whole bytes: `PIECE * w` bits are.
        // Divide first so a byte offset that fits on 32-bit never needs a wider bit offset.
        let from = (done / 8).checked_mul(usize::from(w)).ok_or(LevelError::Header)?;
        let bytes = bits::packed_len(take, w);
        let out = scratch.get_mut(..take).ok_or(LevelError::Header)?;
        let tail = data.get(from..).ok_or(LevelError::Truncated)?;
        let src = packed.get(from..).and_then(|rest| rest.get(..bytes)).ok_or(LevelError::Truncated)?;
        if tail.len() >= bytes + bits::PAD + 1 {
            bits::unpack(tail, w, out);
        } else {
            let mut copy = [0u8; PIECE * 8 + bits::PAD + 1];
            copy.get_mut(..bytes).ok_or(LevelError::Width)?.copy_from_slice(src);
            bits::unpack(&copy, w, out);
        }
        out.iter().copied().for_each(&mut each);
        done += take;
    }
    Ok(())
}

/// A varint at `at` in `bytes`, at most five bytes (a run's header fits 32 bits).
fn read_varint(bytes: &[u8], at: &mut usize) -> Result<u64, LevelError> {
    blaze_leb128::read_u32(bytes, at).map(u64::from).map_err(|error| match error {
        blaze_leb128::LebError::Truncated => LevelError::Truncated,
        blaze_leb128::LebError::Overflow
        | blaze_leb128::LebError::NotShortest { .. }
        | blaze_leb128::LebError::PlaceTooSmall { .. } => LevelError::Header,
    })
}

#[test]
fn zero_width_runs_cannot_emit_before_the_count_is_bounded() {
    let count = crate::read::MOST_EXPANDED_VALUES + 1;
    let mut emitted = 0;
    for header in [2, 3] {
        assert_eq!(decode(&[header], 0, count, |_| emitted += 1), Err(LevelError::Header));
    }
    assert_eq!(unpack(&[], 0, 0, count, &mut [0; PIECE], |_| emitted += 1), Err(LevelError::Header));
    assert_eq!(emitted, 0);
}
