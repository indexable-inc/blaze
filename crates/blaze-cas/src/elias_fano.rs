//! Partitioned Elias--Fano for nondecreasing integers, including duplicates.
//!
//! Wire format (all integers little endian, bits least significant first):
//! an eight-byte magic/version and a u64 count, then one 24-byte directory
//! entry per 128 values: u64 base, u64 maximum, u64 payload-relative offset.
//! Each block stores packed low bits followed by unary high bits, both rounded
//! to bytes with zero padding. Constant blocks have no payload. A set top bit
//! in the offset marks a nonconstant arithmetic progression with no payload.
//! The last block may be short. There are no native pointers, alignment requirements or usize
//! fields: a validated view borrows even an unaligned mmap slice directly.
//!
//! For a nonconstant block of n values and span = maximum - base, the low
//! width is floor(log2(span / n)), or zero when span < n. High bit i is set at
//! ((value[i] - base) >> width) + i. At most 3*n high bits are needed, so
//! select examines at most six words, regardless of the integer universe.
//! Offsets should be supplied in alignment units to omit known zero bits.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_int::{Int, Narrowed};
use blaze_own::{AllocFailure, DropWith, Erased, cap::Vec, replace_linear};
use core::alloc::Allocator;

const MAGIC: &[u8; 8] = b"BEF128\x01\0";
const HEADER: usize = 16;
const DIRECTORY: usize = 24;
const BLOCK: usize = 128;
const UNIFORM: u64 = 1 << 63;

/// Encoding errors and reasons a byte image cannot be borrowed safely.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Input decreased at this index. Equal adjacent values are supported.
    Unsorted { index: usize },
    /// A count or encoded size cannot be represented on this host.
    TooLarge,
    /// The caller's allocator refused the output buffer.
    Allocation(AllocFailure),
    Narrow(Narrowed),
    /// The header is truncated or its magic/version is unknown.
    InvalidHeader,
    /// The directory, payload length, offsets or padding are not canonical.
    InvalidLayout,
    /// Decoded values, unary counts or block extrema are inconsistent.
    InvalidValues,
}

/// One owned flat image. Construction reserves the entire output once.
pub struct EliasFano<A: Allocator> {
    bytes: Vec<u8>,
    alloc: A,
    len: usize,
}

impl<A: Allocator> Drop for EliasFano<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(Erased::new(&self.alloc).handle());
    }
}

/// Proof that the borrowed image is structurally valid and nondecreasing.
/// Queries allocate nothing and never repeat validation.
#[derive(Clone, Copy)]
pub struct EliasFanoView<'a> {
    bytes: &'a [u8],
    len: usize,
}

#[derive(Clone, Copy)]
struct Layout {
    stride: u64,
    // A block has at most 128 values, 63 low bits per value and 3*128 high bits.
    high_bits: u16,
    count: u8,
    width: u8,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Layout>() == 16);

impl Layout {
    // n is in 1..=128; span/n bounds the high part even for u64::MAX.
    fn new(span: u64, n: usize, uniform: bool) -> Option<Self> {
        let Ok(count) = u8::try_from(n) else { return None };
        if span == 0 || uniform {
            let stride = if uniform { span / (n - 1).widen_to::<u64>() } else { 0 };
            return Some(Self { stride, high_bits: 0, count, width: 0 });
        }
        let quotient = span / n.widen_to::<u64>();
        let Ok(width) = u8::try_from(63u32.saturating_sub(quotient.leading_zeros())) else { return None };
        let Ok(high) = u16::try_from(span >> width) else { return None };
        let high_bits = high.checked_add(u16::from(count))?;
        Some(Self { stride: 0, high_bits, count, width })
    }

    fn low_bits(self) -> usize {
        usize::from(self.count) * usize::from(self.width)
    }

    fn low_bytes(self) -> usize {
        crate::ceil_ratio(self.low_bits(), 8)
    }

    fn bytes(self) -> usize {
        self.low_bytes() + crate::ceil_ratio(usize::from(self.high_bits), 8)
    }
}

fn uniform_stride(span: u64, n: usize) -> Option<u64> {
    if span == 0 || n < 3 || span % (n - 1).widen_to::<u64>() != 0 {
        return None;
    }
    Some(span / (n - 1).widen_to::<u64>())
}

fn block_layout<T: Copy + Into<u64>>(block: &[T]) -> Result<(u64, u64, Layout), Error> {
    let base = (*block.first().ok_or(Error::InvalidLayout)?).into();
    let last = (*block.last().ok_or(Error::InvalidLayout)?).into();
    let span = last - base;
    let uniform = uniform_stride(span, block.len()).is_some_and(|stride| {
        block.iter().zip(block.iter().skip(1)).all(|(&a, &b)| b.into() - a.into() == stride)
    });
    Ok((base, last, Layout::new(span, block.len(), uniform).ok_or(Error::TooLarge)?))
}

fn directory_end(n: usize) -> Result<usize, Error> {
    crate::ceil_ratio(n, BLOCK).checked_mul(DIRECTORY)
        .and_then(|size| size.checked_add(HEADER)).ok_or(Error::TooLarge)
}

fn read_u64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(*crate::prefix(bytes.get(at..)?)?))
}

fn read_word(bytes: &[u8]) -> u64 {
    let mut word = [0; 8];
    for (dst, &src) in word.iter_mut().zip(bytes) {
        *dst = src;
    }
    u64::from_le_bytes(word)
}

fn low_at(bytes: &[u8], width: usize, index: usize) -> Option<u64> {
    if width == 0 {
        return Some(0);
    }
    let bit = width * index;
    let start = bit / 8;
    let size = crate::ceil_ratio(bit % 8 + width, 8);
    // A field crossing a word boundary needs at most nine bytes. A u128
    // also keeps the width=63 case free of shifts by the word size.
    let mut word = [0; 16];
    word.get_mut(..size)?.copy_from_slice(bytes.get(start..start + size)?);
    let field = (u128::from_le_bytes(word) >> (bit % 8)) & ((1u128 << width) - 1);
    // The mask retains at most 63 bits.
    Some(field.saturate::<u64>())
}

fn write_low(bytes: &mut [u8], width: usize, index: usize, value: u64) -> Result<(), Error> {
    let bit = width * index;
    let size = crate::ceil_ratio(bit % 8 + width, 8);
    if width == 0 {
        return Ok(());
    }
    let word = (u128::from(value & ((1u64 << width) - 1)) << (bit % 8)).to_le_bytes();
    for (dst, src) in bytes.get_mut(bit / 8..bit / 8 + size).ok_or(Error::InvalidLayout)?.iter_mut().zip(&word) {
        *dst |= *src;
    }
    Ok(())
}

fn select_high(bytes: &[u8], mut rank: usize) -> Option<usize> {
    for (i, chunk) in bytes.chunks(8).enumerate() {
        let mut word = read_word(chunk);
        let ones = blaze_int::idx(word.count_ones());
        if rank < ones {
            let mut bit = i * 64;
            for half in [32, 16, 8, 4, 2, 1] {
                let low = word & ((1u64 << half) - 1);
                let below = blaze_int::idx(low.count_ones());
                if rank < below {
                    word = low;
                } else {
                    rank -= below;
                    word >>= half;
                    bit += half;
                }
            }
            return Some(bit);
        }
        rank -= ones;
    }
    None
}

fn zero_padding(bytes: &[u8], bits: usize) -> bool {
    bits % 8 == 0 || bytes.last().is_some_and(|last| last >> (bits % 8) == 0)
}

impl<A: Allocator> EliasFano<A> {
    /// Encode a nondecreasing slice; duplicates and the entire u64 range work.
    /// No allocator clone, scratch allocation or sentinel value is required.
    pub fn encode(values: &[u64], alloc: A) -> Result<Self, Error> {
        Self::encode_values(values, alloc)
    }

    /// Widen u32 values while encoding, without an intermediate u64 buffer.
    pub fn encode_u32(values: &[u32], alloc: A) -> Result<Self, Error> {
        Self::encode_values(values, alloc)
    }

    fn encode_values<T: Copy + Into<u64>>(values: &[T], alloc: A) -> Result<Self, Error> {
        let count = values.len().widen_to::<u64>();
        for (i, (&a, &b)) in values.iter().zip(values.iter().skip(1)).enumerate() {
            if a.into() > b.into() {
                return Err(Error::Unsorted { index: i + 1 });
            }
        }
        let payload = directory_end(values.len())?;
        let mut size = payload;
        for block in values.chunks(BLOCK) {
            size = size.checked_add(block_layout(block)?.2.bytes()).ok_or(Error::TooLarge)?;
        }
        // Vec cannot hold a buffer exceeding isize::MAX even on a 64-bit host.
        if isize::try_from(size).is_err() || size.widen_to::<u128>() >= u128::from(UNIFORM) {
            return Err(Error::TooLarge);
        }
        let erased = Erased::new(&alloc);
        let bytes = with alloc = erased.handle() {
            match Vec::try_from_elem(0u8, size) {
                Ok(bytes) => bytes,
                Err(error) => return Err(Error::Allocation(error)),
            }
        };
        let mut image = Self { bytes, alloc, len: values.len() };
        let bytes = &mut image.bytes;
        bytes.get_mut(..8).ok_or(Error::InvalidLayout)?.copy_from_slice(MAGIC);
        bytes.get_mut(8..HEADER).ok_or(Error::InvalidLayout)?.copy_from_slice(&count.to_le_bytes());
        let mut cursor = payload;
        for (b, block) in values.chunks(BLOCK).enumerate() {
            let (base, last, layout) = block_layout(block)?;
            let entry = HEADER + b * DIRECTORY;
            bytes.get_mut(entry..entry + 8).ok_or(Error::InvalidLayout)?.copy_from_slice(&base.to_le_bytes());
            bytes.get_mut(entry + 8..entry + 16).ok_or(Error::InvalidLayout)?.copy_from_slice(&last.to_le_bytes());
            let offset = (cursor - payload).widen_to::<u64>() | (u64::from(layout.stride != 0) * UNIFORM);
            bytes.get_mut(entry + 16..entry + DIRECTORY).ok_or(Error::InvalidLayout)?.copy_from_slice(&offset.to_le_bytes());
            if layout.high_bits != 0 {
                let (low, high) = bytes.get_mut(cursor..cursor + layout.bytes()).ok_or(Error::InvalidLayout)?.split_at_mut(layout.low_bytes());
                for (i, value) in block.iter().enumerate() {
                    let delta = (*value).into() - base;
                    write_low(low, usize::from(layout.width), i, delta)?;
                    let bit = (delta >> layout.width).narrow::<usize>().map_err(Error::Narrow)? + i;
                    *high.get_mut(bit / 8).ok_or(Error::InvalidLayout)? |= 1 << (bit % 8);
                }
            }
            cursor += layout.bytes();
        }
        Ok(image)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The encoder already established all invariants; no validation pass.
    pub fn as_view(&self) -> EliasFanoView<'_> {
        EliasFanoView { bytes: &self.bytes, len: self.len }
    }
}

struct BlockView<'a> {
    base: u64,
    layout: Layout,
    low: &'a [u8],
    high: &'a [u8],
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<BlockView<'static>>() == 56);

impl BlockView<'_> {
    fn select(&self, index: usize) -> Option<u64> {
        if index >= usize::from(self.layout.count) {
            return None;
        }
        if self.high.is_empty() {
            return self.base.checked_add(self.layout.stride.checked_mul(index.widen_to::<u64>())?);
        }
        let upper = select_high(self.high, index)?.checked_sub(index)?;
        let width = usize::from(self.layout.width);
        self.base.checked_add(((upper.widen_to::<u64>()) << width) | low_at(self.low, width, index)?)
    }

    fn validate(&self, last: u64) -> Result<(), Error> {
        if !zero_padding(self.low, self.layout.low_bits()) || !zero_padding(self.high, usize::from(self.layout.high_bits)) {
            return Err(Error::InvalidLayout);
        }
        if self.high.is_empty() {
            return Ok(());
        }
        let span = u128::from(last - self.base);
        let count = usize::from(self.layout.count);
        let width = usize::from(self.layout.width);
        let stride = uniform_stride(last - self.base, count);
        let mut uniform = stride.is_some();
        let mut rank = 0;
        let mut previous = 0;
        for (i, chunk) in self.high.chunks(8).enumerate() {
            let mut word = read_word(chunk);
            while word != 0 {
                if rank == count {
                    return Err(Error::InvalidValues);
                }
                let position = i * 64 + blaze_int::idx(word.trailing_zeros());
                let upper = position - rank;
                // Hostile high bits may exceed u64 after shifting. Validate in
                // u128 before narrowing or adding the base, never wrapping.
                let delta = ((upper.widen_to::<u128>()) << width)
                    | u128::from(low_at(self.low, width, rank).ok_or(Error::InvalidLayout)?);
                if delta > span || delta < previous || (rank == 0 && delta != 0) {
                    return Err(Error::InvalidValues);
                }
                uniform &= stride.is_some_and(|step| delta == u128::from(step) * rank.widen_to::<u128>());
                previous = delta;
                rank += 1;
                word &= word - 1;
            }
        }
        if rank != count || previous != span || uniform {
            return Err(Error::InvalidValues);
        }
        Ok(())
    }
}

impl<'a> EliasFanoView<'a> {
    /// Validate every block once, borrowing the original bytes with no allocation.
    /// Rejects trailing bytes, nonzero padding and noncanonical payload offsets.
    pub fn new(bytes: &'a [u8]) -> Result<Self, Error> {
        if bytes.len() < HEADER || crate::prefix::<8>(bytes) != Some(MAGIC) {
            return Err(Error::InvalidHeader);
        }
        let len = (read_u64(bytes, 8).ok_or(Error::InvalidHeader)?).narrow::<usize>().map_err(Error::Narrow)?;
        let payload = directory_end(len)?;
        if payload > bytes.len() {
            return Err(Error::InvalidLayout);
        }
        let mut cursor = 0usize;
        let mut previous = 0;
        for b in 0..crate::ceil_ratio(len, BLOCK) {
            let entry = HEADER + b * DIRECTORY;
            let base = read_u64(bytes, entry).ok_or(Error::InvalidLayout)?;
            let last = read_u64(bytes, entry + 8).ok_or(Error::InvalidLayout)?;
            let offset = read_u64(bytes, entry + 16).ok_or(Error::InvalidLayout)?;
            let uniform = offset & UNIFORM != 0;
            let offset = (offset & !UNIFORM).narrow::<usize>().map_err(Error::Narrow)?;
            let span = last.checked_sub(base).ok_or(Error::InvalidValues)?;
            if b != 0 && base < previous {
                return Err(Error::InvalidValues);
            }
            if offset != cursor {
                return Err(Error::InvalidLayout);
            }
            let count = (len - b * BLOCK).min(BLOCK);
            if uniform && uniform_stride(span, count).is_none() {
                return Err(Error::InvalidValues);
            }
            let layout = Layout::new(span, count, uniform).ok_or(Error::TooLarge)?;
            let end = cursor.checked_add(layout.bytes()).ok_or(Error::TooLarge)?;
            let body = bytes.get(payload..).and_then(|body| body.get(cursor..end)).ok_or(Error::InvalidLayout)?;
            let (low, high) = body.split_at(layout.low_bytes());
            BlockView { base, layout, low, high }.validate(last)?;
            cursor = end;
            previous = last;
        }
        if cursor != bytes.len() - payload {
            return Err(Error::InvalidLayout);
        }
        Ok(Self { bytes, len })
    }

    pub fn len(self) -> usize {
        self.len
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    pub fn as_bytes(self) -> &'a [u8] {
        self.bytes
    }

    fn maximum(self, block: usize) -> Option<u64> {
        let entry = HEADER + block * DIRECTORY;
        read_u64(self.bytes, entry + 8)
    }

    fn block(self, b: usize) -> Option<BlockView<'a>> {
        let entry = HEADER + b * DIRECTORY;
        let base = read_u64(self.bytes, entry)?;
        let span = self.maximum(b)?.checked_sub(base)?;
        let count = (self.len - b * BLOCK).min(BLOCK);
        let payload = HEADER + crate::ceil_ratio(self.len, BLOCK) * DIRECTORY;
        let offset = read_u64(self.bytes, entry + 16)?;
        let layout = Layout::new(span, count, offset & UNIFORM != 0)?;
        let start = match (offset & !UNIFORM).narrow::<usize>() {
            Ok(relative) => payload.checked_add(relative)?,
            Err(Narrowed { .. }) => return None,
        };
        let (low, high) = self.bytes.get(start..start.checked_add(layout.bytes())?)?.split_at(layout.low_bytes());
        Some(BlockView { base, layout, low, high })
    }

    /// O(1): examine only the containing block, with at most six high words.
    pub fn select(self, index: usize) -> Option<u64> {
        if index >= self.len {
            return None;
        }
        self.block(index / BLOCK)?.select(index % BLOCK)
    }

    /// First (index, value) with value >= target, including the first duplicate.
    /// O(log blocks) search of block maxima, followed by at most eight rank probes
    /// in one fixed-size block and a final select.
    pub fn next_geq(self, target: u64) -> Option<(usize, u64)> {
        let blocks = crate::ceil_ratio(self.len, BLOCK);
        let mut left = 0;
        let mut right = blocks;
        while left < right {
            let mid = left + (right - left) / 2;
            if self.maximum(mid)? < target {
                left = mid + 1;
            } else {
                right = mid;
            }
        }
        if left == blocks {
            return None;
        }
        let b = left;
        let block = self.block(b)?;
        left = 0;
        right = usize::from(block.layout.count);
        while left < right {
            let mid = left + (right - left) / 2;
            if block.select(mid)? < target {
                left = mid + 1;
            } else {
                right = mid;
            }
        }
        Some((b * BLOCK + left, block.select(left)?))
    }
}

#[cfg(test)]
mod tests {
    use super::{BLOCK, DIRECTORY, EliasFano, EliasFanoView, Error, HEADER, directory_end};
    use crate::{must_ok, must_some};
    use blaze_own::{Erased, cap::Vec, testing::FailAt};
    use blaze_sim::Config;

    fn elias_fano_oracle(values: &[u64], view: EliasFanoView<'_>) {
        assert_eq!(view.len(), values.len());
        assert_eq!(view.is_empty(), values.is_empty());
        assert_eq!(view.select(values.len()), None);
        assert_eq!(view.select(usize::MAX), None);
        for (i, &value) in values.iter().enumerate() {
            assert_eq!(view.select(i), Some(value));
        }
        for target in [0, u64::MAX].into_iter().chain(values.iter().flat_map(|&v| {
            [v.saturating_sub(1), v, v.saturating_add(1)]
        })) {
            let index = values.partition_point(|&v| v < target);
            assert_eq!(view.next_geq(target), values.get(index).map(|&v| (index, v)));
        }
    }

    #[test]
    fn elias_fano_boundaries_full_u64_and_constants() {
        let alloc = crate::plain::test_root();
        for n in [0, 1, 2, 127, 128, 129, 255, 256, 257] {
            let mut values = [0; 257];
            for (i, value) in values[..n].iter_mut().enumerate() {
                *value = if n < 2 { u64::MAX } else {
                    let scaled = blaze_int::Cast::<usize, u128>::widen(i) * u128::from(u64::MAX);
                    let divisor = blaze_int::Cast::<usize, u128>::widen(n - 1);
                    must_ok(u64::try_from(scaled / divisor), "scaled offset")
                };
            }
            let encoded = must_ok(EliasFano::encode(&values[..n], &alloc), "encode offsets");
            elias_fano_oracle(&values[..n], encoded.as_view());
            elias_fano_oracle(&values[..n], must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets"));
            values.fill(u64::MAX);
            let constant = must_ok(EliasFano::encode(&values[..n], &alloc), "encode offsets");
            assert_eq!(constant.as_bytes().len(), HEADER + crate::ceil_ratio(n, BLOCK) * DIRECTORY);
            elias_fano_oracle(&values[..n], must_ok(EliasFanoView::new(constant.as_bytes()), "validate offsets"));
        }
        // Equal values cross block boundaries; lower_bound must choose the first.
        let values: [u64; 385] = core::array::from_fn(|i| if i < 127 { 0 } else if i < 384 { 7 } else { u64::MAX });
        let encoded = must_ok(EliasFano::encode(&values, &alloc), "encode offsets");
        elias_fano_oracle(&values, must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets"));

        let uniform: [u64; 259] = core::array::from_fn(|i| blaze_int::Cast::<usize, u64>::widen(i) << 54);
        let encoded = must_ok(EliasFano::encode(&uniform, &alloc), "encode offsets");
        assert_eq!(encoded.as_bytes().len(), HEADER + 3 * DIRECTORY);
        elias_fano_oracle(&uniform, must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets"));
    }

    #[test]
    fn elias_fano_property_select_and_successor_match_slice() {
        let alloc = crate::plain::test_root();
        blaze_sim::check(Config::cases(128), |tape| {
            let n = must_ok(usize::try_from(tape.below(514, "elias_fano length")), "input length");
            let shape = tape.below(5, "elias_fano distribution");
            let mut values = [0u64; 513];
            let mut previous = tape.next_u64("elias_fano base") & 0x0000_ffff_ffff_ffff;
            for value in &mut values[..n] {
                *value = match shape {
                    0 => {
                        previous += tape.below(5, "elias_fano tiny gap");
                        previous
                    }
                    1 => tape.next_u64("elias_fano full universe"),
                    2 => u64::MAX - tape.below(16, "elias_fano near maximum"),
                    3 => tape.below(4, "elias_fano duplicate"),
                    _ => tape.next_u64("elias_fano wide gap") & !((1u64 << 56) - 1),
                };
            }
            values[..n].sort_unstable();
            let encoded = must_ok(EliasFano::encode(&values[..n], &alloc), "encode offsets");
            let again = must_ok(EliasFano::encode(&values[..n], &alloc), "encode offsets");
            assert_eq!(encoded.as_bytes(), again.as_bytes());
            elias_fano_oracle(&values[..n], must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets"));
            let target = tape.next_u64("elias_fano successor probe");
            let index = values[..n].partition_point(|&v| v < target);
            assert_eq!(encoded.as_view().next_geq(target), values[..n].get(index).map(|&v| (index, v)));
        });
    }

    #[test]
    fn elias_fano_alignment_units_under_five_bits_and_outlier_is_local() {
        let alloc = crate::plain::test_root();
        let mut offset = 1u64 << 35;
        let erased = Erased::new(&alloc);
        with alloc = erased.handle() {
            let mut units = Vec::with_capacity(8193);
            for i in 0..8192u64 {
                offset += i % 4 + 1;
                units.push(offset);
            }
            let encoded = must_ok(EliasFano::encode(&units, &alloc), "encode offsets");
            // Includes the complete header, directory and padding, not just payload.
            assert!(encoded.as_bytes().len() * 8 < units.len() * 5);
            let mut byte_offsets = Vec::with_capacity(units.len());
            byte_offsets.extend_from_iter(units.iter().map(|&v| v * 64));
            let unscaled = must_ok(EliasFano::encode(&byte_offsets, &alloc), "encode offsets");
            assert!(unscaled.as_bytes().len() > encoded.as_bytes().len() + units.len() * 5 / 8);
            units.push(u64::MAX);
            let outlier = must_ok(EliasFano::encode(&units, &alloc), "encode offsets");
            // A singleton in the next block adds only a directory entry. In
            // particular it cannot increase any earlier block's low-bit width.
            assert_eq!(outlier.as_bytes().len() - encoded.as_bytes().len(), DIRECTORY);
            let old_payload = must_ok(directory_end(8192), "locate payload");
            let new_payload = must_ok(directory_end(8193), "locate payload");
            assert_eq!(&encoded.as_bytes()[old_payload..], &outlier.as_bytes()[new_payload..]);
            assert_eq!(outlier.as_view().next_geq(u64::MAX), Some((8192, u64::MAX)));
        }
    }

    #[test]
    fn elias_fano_dense_nonuniform_offsets_use_under_four_bits_per_entry() {
        let alloc = crate::plain::test_root();
        let erased = Erased::new(&alloc);
        with alloc = erased.handle() {
            let mut units = Vec::with_capacity(8192);
            units.extend_from_iter((0..8192u64).map(|i| (1u64 << 35) + i + i / 4));
            let encoded = must_ok(EliasFano::encode(&units, &alloc), "encode offsets");
            let view = must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets");
            let encoded_bits = view.as_bytes().len() * 8;
            assert_eq!((encoded_bits, units.len()), (30_848, 8_192));
            assert!(encoded_bits < units.len() * 4);
            elias_fano_oracle(&units, view);
        }
    }

    #[test]
    fn elias_fano_u32_single_allocation_and_borrowed_queries() {
        let root = crate::plain::test_root();
        let alloc = FailAt::never(&root);
        let small: [u32; 257] = core::array::from_fn(|i| must_ok(u32::try_from(i / 3), "small offset"));
        let encoded = must_ok(EliasFano::encode_u32(&small, &alloc), "encode offsets");
        assert_eq!(alloc.seen(), 1);
        let wide = small.map(u64::from);
        let other = must_ok(EliasFano::encode(&wide, &root), "encode offsets");
        assert_eq!(encoded.as_bytes(), other.as_bytes());
        alloc.fail_at(alloc.seen());
        let view = must_ok(EliasFanoView::new(encoded.as_bytes()), "validate offsets");
        assert_eq!(view.as_bytes().as_ptr(), encoded.as_bytes().as_ptr());
        elias_fano_oracle(&wide, view);
        elias_fano_oracle(&wide, encoded.as_view());
        assert_eq!(alloc.seen(), 1);
        assert!(matches!(EliasFano::encode(&wide, &alloc), Err(Error::Allocation(_))));
        let refused = FailAt::at(&root, 0);
        assert!(matches!(EliasFano::encode(&[2, 1], &refused), Err(Error::Unsorted { index: 1 })));
        assert!(matches!(EliasFano::encode_u32(&[2, 1], &refused), Err(Error::Unsorted { index: 1 })));
        assert_eq!(refused.seen(), 0);

        // An mmap subrange need not be word-aligned. Borrow it as bytes, with
        // neither a copy nor a native-endian/aligned integer cast in the view.
        let erased = Erased::new(&root);
        with alloc = erased.handle() {
            let mut unaligned = Vec::with_capacity(encoded.as_bytes().len() + 1);
            unaligned.push(0xff);
            unaligned.extend_from_slice(encoded.as_bytes());
            let view = must_ok(EliasFanoView::new(&unaligned[1..]), "validate offsets");
            assert_eq!(view.as_bytes().as_ptr(), unaligned[1..].as_ptr());
            elias_fano_oracle(&wide, view);
        }
    }

    #[test]
    fn elias_fano_malformed_layout_values_and_truncations() {
        let alloc = crate::plain::test_root();
        let erased = Erased::new(&alloc);
        let values: [u64; 129] = core::array::from_fn(|i| blaze_int::Cast::<usize, u64>::widen(i) * 3);
        let encoded = must_ok(EliasFano::encode(&values, &alloc), "encode offsets");
        for end in 0..encoded.as_bytes().len() {
            assert!(EliasFanoView::new(&encoded.as_bytes()[..end]).is_err());
        }
        with alloc = erased.handle() {
            let mut bytes = Vec::from_slice(encoded.as_bytes());
            bytes.push(0);
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidLayout)));
            bytes.pop();
            bytes[0] ^= 1;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidHeader)));
            bytes[0] ^= 1;
            bytes[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
            assert!(EliasFanoView::new(&bytes).is_err());
            bytes.copy_from_slice(encoded.as_bytes());
            bytes[HEADER + 16..HEADER + 24].copy_from_slice(&u64::MAX.to_le_bytes());
            assert!(EliasFanoView::new(&bytes).is_err());
            bytes.copy_from_slice(encoded.as_bytes());
            bytes[HEADER..HEADER + 8].copy_from_slice(&u64::MAX.to_le_bytes());
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));
            bytes.copy_from_slice(encoded.as_bytes());
            // The last block now precedes the preceding block's maximum.
            bytes[HEADER + DIRECTORY..HEADER + DIRECTORY + 16].fill(0);
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));

            let small = must_ok(EliasFano::encode(&[0, 2, 5], &alloc), "encode offsets");
            let mut bytes = Vec::from_slice(small.as_bytes());
            let payload = must_ok(directory_end(3), "locate payload");
            // width=0, high positions 0,3,7; clearing a one loses a rank.
            assert_eq!(bytes[payload], 0b1000_1001);
            bytes[payload] &= !1;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));
            bytes.copy_from_slice(small.as_bytes());
            bytes[payload] |= 2;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));

            let padded = must_ok(EliasFano::encode(&[0, 3], &alloc), "encode offsets");
            let mut bytes = Vec::from_slice(padded.as_bytes());
            let payload = must_ok(directory_end(2), "locate payload");
            bytes[payload] |= 0x80;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidLayout)));
            let low_padded = must_ok(EliasFano::encode(&[0, 3, 7], &alloc), "encode offsets");
            let mut bytes = Vec::from_slice(low_padded.as_bytes());
            bytes[must_ok(directory_end(3), "locate payload")] |= 0x80;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidLayout)));

            // Individually in-range low bits can still invert adjacent values.
            let decreasing = must_ok(EliasFano::encode(&[0, 2, 3, 8], &alloc), "encode offsets");
            let mut bytes = Vec::from_slice(decreasing.as_bytes());
            bytes[must_ok(directory_end(4), "locate payload")] ^= (1 << 1) | (1 << 2);
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));
            // A hostile high part must be checked before narrowing to u64.
            let full = must_ok(EliasFano::encode(&[0, u64::MAX], &alloc), "encode offsets");
            let mut bytes = Vec::from_slice(full.as_bytes());
            let high = bytes.len() - 1;
            // Move the first rank to position 4, so the high part alone is 2^64.
            bytes[high] = 0b0001_0000;
            assert!(matches!(EliasFanoView::new(&bytes), Err(Error::InvalidValues)));
        }
    }

    #[test]
    fn elias_fano_malformed_mutation_property_accepts_only_canonical_images() {
        let alloc = crate::plain::test_root();
        let erased = Erased::new(&alloc);
        let values: [u64; BLOCK + 1] = core::array::from_fn(|i| blaze_int::Cast::<usize, u64>::widen(i) * 5);
        let encoded = must_ok(EliasFano::encode(&values, &alloc), "encode offsets");
        with alloc = erased.handle() {
            let mut extended = Vec::from_slice(encoded.as_bytes());
            extended[8] ^= 2;
            let view = must_ok(EliasFanoView::new(&extended), "validate offsets");
            assert_eq!(view.len(), BLOCK + 3);
            assert_eq!(view.select(BLOCK + 2), Some(values[BLOCK]));
        }

        blaze_sim::check(Config::cases(128), |tape| {
            with alloc = erased.handle() {
                let mut bytes = Vec::from_slice(encoded.as_bytes());
                let len = blaze_int::Cast::<usize, u64>::widen(bytes.len());
                let at = must_ok(usize::try_from(tape.below(len, "elias_fano corrupt byte")), "byte index");
                bytes[at] ^= 1 << tape.below(8, "elias_fano corrupt bit");
                // Some mutations encode another valid monotone sequence. Every
                // accepted image must have exactly the canonical re-encoding.
                if let Ok(view) = EliasFanoView::new(&bytes) {
                    // Changing the count can extend the constant final block
                    // without adding a directory entry or any payload.
                    let mut decoded = [0u64; 2 * BLOCK];
                    assert!(view.len() <= decoded.len());
                    for (i, value) in decoded[..view.len()].iter_mut().enumerate() {
                        *value = must_some(view.select(i), "select decoded offset");
                    }
                    elias_fano_oracle(&decoded[..view.len()], view);
                    let again = must_ok(EliasFano::encode(&decoded[..view.len()], &alloc), "encode offsets");
                    assert_eq!(again.as_bytes(), bytes.as_slice());
                }
            }
        });
    }
}
