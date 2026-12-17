//! Nondecreasing offsets, including repeated ends of empty spans. Unlike
//! [`SortedIds`](crate::enc::ef::SortedIds), the universe is the inclusive last
//! value (zero for an empty sequence). Both formats share packing and select.
//!
//! Little-endian BZEF01, with offsets relative to the start of the byte slice:
//! * 0..6 magic/version, 6 low width, 7 zero, 8..12 count, 12..16 high bit
//!   length (both u32), 16..24 inclusive maximum (u64).
//! * Low bits in u64 words, then high bits in u64 words, both zero-padded.
//!   The first high word doubles as readable padding for the final low load.
//! * One directory followed by zero directory. Each u32 packs a word index
//!   and a six-bit offset for rank 0, 256, ... (a word index alone would lose
//!   the number of earlier ones or zeros in that word).
//!
//! All fields can be read at any base address. Opening validates the canonical
//! representation. The enclosing record digest authenticates the contents.

use core::fmt;

use blaze_int::{Int, idx};
use blaze_own::{Alloc, cap::Vec};

use crate::enc::{EncError, Output, bits, ef, groups, len32, patch32, read32, read64};
use crate::enc::ef::{Bit, QUANTUM};

const MAGIC: &[u8; 6] = b"BZEF01";
const HEADER: usize = 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EliasFanoError {
    NotMonotone { index: usize, previous: u64, value: u64 },
    Enc(EncError),
}

impl From<EncError> for EliasFanoError {
    fn from(error: EncError) -> Self {
        Self::Enc(error)
    }
}

impl fmt::Display for EliasFanoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotMonotone { index, previous, value } => {
                write!(f, "Elias-Fano offset {index} is {value}, below previous offset {previous}")
            }
            Self::Enc(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for EliasFanoError {}

fn corrupt(what: &'static str, at: usize) -> EliasFanoError {
    EncError::Corrupt { what, at }.into()
}

struct Layout {
    width: u8,
    high_bits: usize,
    high: usize,
    ones: usize,
    zeros: usize,
    end: usize,
}

impl Layout {
    fn new(n: usize, universe: u64) -> Result<Self, EncError> {
        let width = ef::low_width_for(n, universe);
        // width <= 63. For nonempty input, U >> width < 2n, even for
        // U = u64::MAX. Include the zero ending the last bucket.
        let too_long = || EncError::TooLong { what: "Elias-Fano layout", len: n };
        let buckets = if n == 0 {
            0
        } else {
            let size = universe >> width;
            let Ok(high) = usize::try_from(size) else {
                return Err(EncError::AddressSpace { what: "Elias-Fano upper bucket", size });
            };
            high.checked_add(1).ok_or_else(too_long)?
        };
        let high_bits = n.checked_add(buckets).ok_or_else(too_long)?;
        let _ = len32(high_bits, "Elias-Fano high bits")?;
        let low_bits = n.checked_mul(usize::from(width)).ok_or_else(too_long)?;
        // Both bit lengths fit usize. The two rounded word sections and
        // both sample arrays together use less than a third of usize::MAX.
        let high = HEADER + 8 * groups(low_bits, 64);
        let ones = high + 8 * groups(high_bits, 64);
        let zeros = ones + 4 * groups(n, QUANTUM);
        let end = zeros + 4 * groups(buckets, QUANTUM);
        Ok(Self { width, high_bits, high, ones, zeros, end })
    }
}

/// Append one column. Returns its byte length. Check input before growing
/// the output so a rejected sequence leaves any earlier columns intact.
pub fn encode_to<T: crate::Native + Into<u64>>(
    values: &[T], #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<usize, EliasFanoError> using alloc: Alloc<'_> {
    let n = values.len();
    let count = len32(n, "Elias-Fano offsets")?;
    let mut universe = 0u64;
    for (index, &item) in values.iter().enumerate() {
        let value: u64 = item.into();
        if value < universe {
            return Err(EliasFanoError::NotMonotone { index, previous: universe, value });
        }
        universe = value;
    }
    let layout = Layout::new(n, universe)?;
    let width = layout.width;
    let bytes = out.zeros(layout.end)?;
    bytes.get_mut(..6).ok_or_else(|| corrupt("missing magic", 0))?.copy_from_slice(MAGIC);
    *bytes.get_mut(6).ok_or_else(|| corrupt("missing low width", 6))? = width;
    patch32(bytes, 8, count)?;
    patch32(bytes, 12, layout.high_bits.truncate_to::<u32>())?;
    bytes.get_mut(16..HEADER).ok_or_else(|| corrupt("missing universe", 16))?
        .copy_from_slice(&universe.to_le_bytes());
    let mask = bits::mask(width);
    let low = bytes.get_mut(HEADER..layout.high).ok_or_else(|| corrupt("missing low bits", HEADER))?;
    bits::pack_into(n, width, low, values.iter().map(|&item| {
        let value: u64 = item.into();
        value & mask
    }))?;
    let (data, hints) = bytes.split_at_mut(layout.ones);
    let high = data.get_mut(layout.high..).ok_or_else(|| corrupt("missing high bits", layout.high))?;
    for (i, &item) in values.iter().enumerate() {
        let value: u64 = item.into();
        let at = i + (value >> width).truncate_to::<usize>();
        *high.get_mut(at / 8).ok_or_else(|| corrupt("missing high bit", layout.high + at / 8))?
            |= 1u8 << (at % 8);
    }
    for (bit, base) in [(Bit::One, 0), (Bit::Zero, layout.zeros - layout.ones)] {
        ef::samples(|w| ef::word_at(high, w * 8), layout.high_bits, bit, |rank, at| {
            patch32(hints, base + rank * 4, at.truncate_to::<u32>())
        })?;
    }
    Ok(layout.end)
}

pub fn encode_u32_to(
    values: &[u32], #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<usize, EliasFanoError> using alloc: Alloc<'_> {
    encode_to(values, out)
}

pub fn encode_u64_to(
    values: &[u64], #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<usize, EliasFanoError> using alloc: Alloc<'_> {
    encode_to(values, out)
}

/// A verified, allocation-free view. The high length and both directories
/// use u32 positions, allowing up to u32::MAX high bits per column.
#[derive(Clone, Copy, Debug)]
pub struct EliasFanoView<'a> {
    n: usize,
    width: u8,
    universe: u64,
    low: &'a [u8],
    high: &'a [u8],
    ones: &'a [u8],
    zeros: &'a [u8],
}

impl<'a> EliasFanoView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, EliasFanoError> {
        let header = bytes.get(..HEADER).ok_or_else(|| corrupt("short Elias-Fano header", bytes.len()))?;
        if header.get(..6) != Some(MAGIC.as_slice()) || header.get(7) != Some(&0) {
            return Err(corrupt("Elias-Fano magic, version or reserved field", 0));
        }
        let n = idx(read32(header, 8, "offset count")?);
        let universe = read64(header, 16, "universe")?;
        if n == 0 && universe != 0 {
            return Err(corrupt("nonzero universe for empty offsets", 16));
        }
        let layout = Layout::new(n, universe)?;
        if header.get(6) != Some(&layout.width) {
            return Err(corrupt("Elias-Fano low width", 6));
        }
        if idx(read32(header, 12, "high length")?) != layout.high_bits {
            return Err(corrupt("Elias-Fano high length", 12));
        }
        if bytes.len() != layout.end {
            return Err(corrupt("Elias-Fano section lengths", bytes.len().min(layout.end)));
        }
        let view = Self {
            n, width: layout.width, universe,
            low: bytes.get(HEADER..layout.ones).ok_or_else(|| corrupt("low bits", HEADER))?,
            high: bytes.get(layout.high..layout.ones).ok_or_else(|| corrupt("high bits", layout.high))?,
            ones: bytes.get(layout.ones..layout.zeros).ok_or_else(|| corrupt("one directory", layout.ones))?,
            zeros: bytes.get(layout.zeros..).ok_or_else(|| corrupt("zero directory", layout.zeros))?,
        };
        if n == 0 {
            return Ok(view);
        }
        let used = n * usize::from(layout.width) % 64;
        if used != 0 && read64(bytes, layout.high - 8, "low tail")? >> used != 0 {
            return Err(corrupt("nonzero low padding", layout.high - 8));
        }
        // The last two logical bits must be 1,0. Once the count matches,
        // every reconstructed upper part is therefore <= U >> width.
        let last = layout.high_bits - 1;
        if view.word(last / 64) >> (last % 64) != 0
            || view.word((last - 1) / 64) & (1u64 << ((last - 1) % 64)) == 0
        {
            return Err(corrupt("last high bucket or high padding", layout.high + last / 8));
        }
        let count: usize = (0..view.high.len() / 8).map(|w| idx(view.word(w).count_ones())).sum();
        if count != n {
            return Err(corrupt("Elias-Fano high popcount", layout.high));
        }
        for (bit, base) in [(Bit::One, layout.ones), (Bit::Zero, layout.zeros)] {
            ef::samples(|w| view.word(w), layout.high_bits, bit, |rank, pos| {
                let at = base + 4 * rank;
                if idx(read32(bytes, at, "select sample")?) != pos {
                    return Err(corrupt("incorrect Elias-Fano select sample", at));
                }
                Ok(())
            })?;
        }
        let mut previous = 0;
        for (i, value) in view.values().enumerate() {
            if value < previous {
                return Err(corrupt("decreasing Elias-Fano offsets", HEADER + i * usize::from(view.width) / 8));
            }
            previous = value;
        }
        if previous != universe {
            return Err(corrupt("Elias-Fano maximum differs from universe", 16));
        }
        Ok(view)
    }

    pub fn len(&self) -> usize {
        self.n
    }

    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    pub fn low_bits(&self) -> u8 {
        self.width
    }

    pub fn universe(&self) -> u64 {
        self.universe
    }

    #[inline(always)]
    fn word(&self, w: usize) -> u64 {
        ef::word_at(self.high, w * 8)
    }

    #[inline(always)]
    fn value(&self, at: usize, i: usize) -> u64 {
        ((at - i).widen_to::<u64>() << self.width) | bits::get(self.low, i, self.width)
    }

    #[inline(always)]
    fn select1(&self, i: usize) -> Option<(usize, u64)> {
        if i >= self.n {
            return None;
        }
        ef::select_from(i, self.ones, self.high.len() / 8, |w| self.word(w))
    }

    #[inline(always)]
    fn select0(&self, bucket: usize) -> Option<usize> {
        // A valid zero rank is reached before the last word's padding.
        ef::select_from(bucket, self.zeros, self.high.len() / 8, |w| !self.word(w)).map(|(at, _)| at)
    }

    /// Clamp past-end reads to the final offset (zero for an empty column).
    /// Use `checked_get` to distinguish a missing offset.
    #[inline(always)]
    pub fn get(&self, i: usize) -> u64 {
        self.checked_get(i).unwrap_or(self.universe)
    }

    #[inline(always)]
    pub fn checked_get(&self, i: usize) -> Option<u64> {
        Some(self.value(self.select1(i)?.0, i))
    }

    /// Adjacent offsets, or an empty span at the end if no pair remains.
    #[inline(always)]
    pub fn get_pair(&self, i: usize) -> (u64, u64) {
        let end = (self.universe, self.universe);
        if i >= self.n.saturating_sub(1) {
            return end;
        }
        let Some((at, rest)) = self.select1(i) else {
            return end;
        };
        let w = at / 64;
        let next = if rest != 0 {
            w * 64 + idx(rest.trailing_zeros())
        } else {
            let Some(next) = (w + 1..self.high.len() / 8).find_map(|word| {
                let bits = self.word(word);
                if bits == 0 { None } else { Some(word * 64 + idx(bits.trailing_zeros())) }
            }) else {
                return end;
            };
            next
        };
        (self.value(at, i), self.value(next, i + 1))
    }

    /// Rightmost offset <= val. Jump to the end of its bucket and inspect
    /// the last low field first. Binary search only inside a crowded bucket.
    pub fn predecessor(&self, val: u64) -> Option<(usize, u64)> {
        if self.is_empty() {
            return None;
        }
        if val >= self.universe {
            return Some((self.n - 1, self.universe));
        }
        let Ok(bucket) = (val >> self.width).narrow::<usize>() else {
            return None;
        };
        let stop = self.select0(bucket)?;
        let end = stop.checked_sub(bucket)?;
        let last = end.checked_sub(1)?;
        if self.word((stop - 1) / 64) & (1u64 << ((stop - 1) % 64)) == 0 {
            return Some((last, self.checked_get(last)?));
        }
        let tail = self.value(stop - 1, last);
        if tail <= val {
            return Some((last, tail));
        }
        let start = if bucket == 0 { 0 } else { self.select0(bucket - 1)?.checked_sub(bucket - 1)? };
        let (mut lo, mut hi) = (start, last);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.value(mid + bucket, mid) <= val {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let i = lo.checked_sub(1)?;
        Some((i, if i < start { self.checked_get(i)? } else { self.value(i + bucket, i) }))
    }

    /// Visit each set bit once without consulting either directory.
    fn values(&self) -> impl Iterator<Item = u64> + '_ {
        (0..self.high.len() / 8).flat_map(move |w| {
            let mut word = self.word(w);
            core::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let at = w * 64 + idx(word.trailing_zeros());
                word &= word - 1;
                Some(at)
            })
        }).enumerate().map(move |(i, at)| self.value(at, i))
    }
}

/// Validate and append all offsets, returning the number appended.
pub fn decode(
    bytes: &[u8], #[blaze::consumes] out: &mut Vec<u64>,
) -> Result<usize, EliasFanoError> using alloc: Alloc<'_> {
    let view = EliasFanoView::from_bytes(bytes)?;
    out.try_reserve(view.len()).map_err(EncError::Alloc)?;
    for value in view.values() {
        out.push(value);
    }
    Ok(view.len())
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, LinearGuard};

    use super::*;

    fn check_word(word: u64) {
        let mut remaining = word;
        for k in 0..word.count_ones() {
            assert_eq!(ef::select_in_word(word, k), remaining.trailing_zeros(), "{word:#018x} rank {k}");
            remaining &= remaining - 1;
        }
    }

    #[test]
    fn broadword_select_matches_clearing_the_lowest_bit() {
        for word in [
            1u64, 1u64 << 63, u64::MAX, 0x8080_8080_8080_8080, 0x0101_0101_0101_0101,
            0xff, 0xff00_0000_0000_0000,
        ] {
            check_word(word);
        }
        // Rank zero is the least significant set bit. Exchanging the
        // alternating bytes shifts every selected position by eight.
        for (k, at) in [(7, 7), (8, 16), (15, 23), (16, 32), (31, 55)] {
            assert_eq!(ef::select_in_word(0x00ff_00ff_00ff_00ff, k), at);
            assert_eq!(ef::select_in_word(0xff00_ff00_ff00_ff00, k), at + 8);
        }
        for pattern in 0..=u64::from(u16::MAX) {
            check_word(pattern.wrapping_mul(0x0001_0001_0001_0001));
        }
        for bit in 0..64 {
            check_word(1u64 << bit);
            check_word(!(1u64 << bit));
            check_word(u64::MAX << bit);
            check_word(u64::MAX >> bit);
            check_word(0x8040_2010_0804_0201u64.rotate_left(bit));
            check_word(0xf100_8a04_1c00_01fbu64.rotate_left(bit));
        }
    }

    #[test]
    fn wire_positions_are_lsb_first_and_include_the_final_zero() {
        // n = 4, U = 17, l = 2. Lows [1,1,2,1], ones at [0,1,3,7].
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
        with alloc = alloc { crate::enc::encode_elias_fano(&[1u32, 1, 6, 17], &mut out) }.unwrap();
        assert_eq!(out.as_slice(), &[
            b'B', b'Z', b'E', b'F', b'0', b'1', 2, 0,
            4, 0, 0, 0, 9, 0, 0, 0,
            17, 0, 0, 0, 0, 0, 0, 0,
            0x65, 0, 0, 0, 0, 0, 0, 0,
            0x8b, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 2, 0, 0, 0,
        ]);
        let view = EliasFanoView::from_bytes(&out).unwrap();
        assert_eq!(view.get_pair(1), (1, 6));
        for x in 0..=18 {
            let expected = match x {
                0 => None,
                1..=5 => Some((1, 1)),
                6..=16 => Some((2, 6)),
                17.. => Some((3, 17)),
            };
            assert_eq!(view.predecessor(x), expected);
        }
    }

    #[test]
    fn rejects_truncation_padding_invalid_order_and_inexact_directories() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
        let mut values = [0u64; 513];
        // Width 3. Two equal initial values let a single low bit break order.
        for (i, slot) in values.iter_mut().enumerate().skip(2) {
            *slot = i.widen_to::<u64>() * 9;
        }
        let layout = Layout::new(values.len(), values[512]).unwrap();
        with alloc = alloc { encode_u64_to(&values, &mut out) }.unwrap();
        assert_eq!(out.len(), layout.end);
        assert_eq!(EliasFanoView::from_bytes(&out).unwrap().low_bits(), 3);
        for end in 0..out.len() {
            assert!(EliasFanoView::from_bytes(&out[..end]).is_err(), "length {end}");
        }
        for (at, mask) in [
            (0, 1), (5, 1), (6, 67), (7, 1), (8, 1), (12, 1), (16, 1),
            (HEADER, 1), (layout.high - 1, 128), (layout.high, 1),
            (layout.ones - 1, 128), (layout.ones, 1), (layout.ones + 4, 1),
            (layout.zeros, 1), (layout.zeros + 4, 1),
        ] {
            out[at] ^= mask;
            assert!(EliasFanoView::from_bytes(&out).is_err(), "byte {at}");
            out[at] ^= mask;
        }
        with alloc = alloc { out.push(0); }
        assert!(EliasFanoView::from_bytes(&out).is_err());
        assert!(patch32(&mut out, 8, u32::MAX).is_ok());
        assert!(EliasFanoView::from_bytes(&out).is_err());
        out.clear();
        with alloc = alloc { encode_u64_to(&[], &mut out) }.unwrap();
        assert_eq!(out.len(), HEADER);
        out[16] = 1;
        assert!(EliasFanoView::from_bytes(&out).is_err());
    }
}
