//! Homogeneous 128-wide band equations over GF(2), stored in 64-slot blocks.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_int::{Int, Narrowed};
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, cap::Vec, replace_linear};
use core::alloc::Allocator;

const HEADER: usize = 5;
// Reject both bare widths and the first pairwise mixer (0x80).
const BAND_TAG: u8 = 0xc0;
const BAND_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Width {
    Eight = 8,
    Ten = 10,
}

impl Width {
    pub(crate) const fn bits(self) -> u8 {
        match self {
            Self::Eight => 8,
            Self::Ten => 10,
        }
    }
}

pub struct RibbonFilter<A: Allocator> {
    bytes: Vec<u8>,
    alloc: A,
    starts: usize,
    width: usize,
}

impl<A: Allocator> Drop for RibbonFilter<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(Erased::new(&self.alloc).handle());
    }
}

#[derive(Clone, Copy)]
pub struct RibbonFilterRef<'a> {
    starts: usize,
    width: usize,
    bytes: &'a [u8],
}

fn band(key: &[u8; 32], starts: usize) -> (usize, u128) {
    // The fingerprint is the vector of plane parities. Its target must
    // remain zero so even dependent equations are consistent without retries.
    let [position, low, high] = crate::index_words(key, BAND_SEED);
    let row = (u128::from(high) << 64) | u128::from(low) | 1;
    // The high product is bounded by starts, which fits usize.
    (((u128::from(position) * starts.widen_to::<u128>()) >> 64).saturate::<usize>(), row)
}

// The wider band reduces the chance that a nonmember's equation is in the
// span of the member equations, which would make it pass every plane.
fn blocks(starts: usize) -> usize {
    if starts == 0 { 0 } else { crate::ceil_ratio(starts, 64) + 2 - usize::from(starts % 64 == 1) }
}

fn band_starts(n: usize) -> Option<usize> {
    n.checked_add(crate::ceil_ratio(n, 50))
}

fn layout(count: usize, width: Width) -> Option<(u32, usize, usize)> {
    let starts = match band_starts(count)?.narrow::<u32>() {
        Ok(starts) => starts,
        Err(Narrowed { .. }) => return None,
    };
    let slots = blocks(blaze_int::idx(starts)).checked_mul(64)?;
    let len = HEADER.checked_add((slots / 8).checked_mul(usize::from(width.bits()))?)?;
    Some((starts, slots, len))
}

/// Size the wire image before collecting keys for a length-delimited sidecar.
pub(crate) fn encoded_len(count: usize, width: Width) -> Option<usize> {
    layout(count, width).map(|(_, _, len)| len)
}

#[test]
fn band_has_stable_words_and_uses_every_input_bit() {
    let zero = [0; 32];
    let words = crate::index_words(&zero, BAND_SEED);
    assert_eq!(words, [0xe220_a839_7b1d_cdaf, 0x6e78_9e6a_a1b9_65f4, 0x06c4_5d18_8009_454f]);
    assert_eq!(band(&zero, 256), (226, 0x06c4_5d18_8009_454f_6e78_9e6a_a1b9_65f5));
    let mut flips = [[0u16; 64]; 3];
    let mut observe = |changed: [u64; 3]| {
        for ((a, b), counts) in changed.into_iter().zip(words).zip(&mut flips) {
            let delta = a ^ b;
            assert_ne!(delta, 0);
            for (bit, count) in counts.iter_mut().enumerate() {
                *count += u16::from((delta >> bit) & 1 != 0);
            }
        }
    };
    for bit in 0..256usize {
        let mut key = zero;
        key[bit / 8] = 1 << (bit % 8);
        observe(crate::index_words(&key, BAND_SEED));
        let (slot, row) = band(&key, 129);
        assert!(slot < 129);
        assert_eq!(row & 1, 1);
    }
    for bit in 0..64usize {
        observe(crate::index_words(&zero, BAND_SEED ^ (1u64 << bit)));
        for left in 0..4usize {
            for right in left + 1..4 {
                let mut pair = zero;
                pair[left * 8 + bit / 8] = 1 << (bit % 8);
                pair[right * 8 + bit / 8] = 1 << (bit % 8);
                let changed = crate::index_words(&pair, BAND_SEED);
                assert!(changed.iter().zip(words).all(|(&a, b)| a != b));
            }
        }
    }
    // A gross bias check across 256 key and 64 seed perturbations.
    assert!(flips.iter().flatten().all(|count| (96..=224).contains(count)));
}

impl<A: Allocator + Clone> RibbonFilter<A> {
    /// Dependent equations reduce to zero and require no special case or retry.
    pub fn build(keys: &[[u8; 32]], width: Width, alloc: A) -> Option<Self> {
        let starts = band_starts(keys.len())?;
        let erased = Erased::new(&alloc);
        let bytes = with (alloc = erased.handle()) {
            Self::build_in(keys, width, |len| {
                match Vec::try_with_capacity(len) {
                    Ok(bytes) => Some(bytes),
                    Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => None,
                }
            })
        }?;
        Some(Self { bytes, alloc, starts, width: usize::from(width.bits()) })
    }

    /// Give the caller the encoded length to reserve its whole frame, then solve
    /// the filter directly after the prefix returned by `begin`.
    pub(crate) fn build_in(
        keys: &[[u8; 32]],
        width: Width,
        begin: impl FnOnce(usize) -> Option<Vec<u8>>,
    ) -> Option<Vec<u8>> using alloc: Alloc<'_> {
        let (starts, slots, len) = layout(keys.len(), width)?;
        let mut frame = LinearGuard::new(begin(len)?, |v: Vec<u8>| v.drop_with(alloc));
        let prefix = frame.len();
        let end = prefix.checked_add(len)?;
        frame.extend_from_slice(&starts.to_le_bytes());
        frame.push(BAND_TAG | width.bits());
        frame.resize(end, 0);
        let planes = frame.get_mut(prefix + HEADER..end)?;
        let pivots = match Vec::try_from_elem(0u128, slots) {
            Ok(pivots) => pivots,
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        let mut pivots = LinearGuard::new(pivots, |v: Vec<u128>| v.drop_with(alloc));
        for key in keys {
            let (mut slot, mut row) = band(key, blaze_int::idx(starts));
            while row != 0 {
                let pivot = pivots.get_mut(slot)?;
                if *pivot == 0 {
                    *pivot = row;
                    break;
                }
                row ^= *pivot;
                let shift = row.trailing_zeros();
                slot = slot.checked_add(blaze_int::idx(shift))?;
                row = row.checked_shr(shift).unwrap_or(0);
            }
        }
        let mut seed = blaze_ids::b3::Hasher::new_derive_key("blaze homogeneous ribbon free variables 1");
        keys.iter().for_each(|key| { seed.update(key); });
        seed.finalize_xof().fill(planes);
        let width = usize::from(width.bits());
        for (slot, &row) in pivots.iter().enumerate().rev() {
            if row == 0 {
                continue;
            }
            for bit in 0..width {
                let parity = parity(planes, width, slot, row >> 1 << 1, bit)?;
                let at = (slot / 64 * width + bit) * 8 + slot % 64 / 8;
                let mask = 1 << (slot % 8);
                let byte = planes.get_mut(at)?;
                *byte = (*byte & !mask) | (u8::from(parity != 0) * mask);
            }
        }
        Some(LinearGuard::dismiss(frame))
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn as_ref(&self) -> RibbonFilterRef<'_> {
        RibbonFilterRef { starts: self.starts, width: self.width, bytes: &self.bytes }
    }
}

fn parity(planes: &[u8], width: usize, slot: usize, row: u128, bit: usize) -> Option<u32> {
    let shift = slot % 64;
    let mut at = (slot / 64 * width + bit) * 8;
    let mut mask = row.truncate_to::<u64>() << shift;
    let mut rest = row >> (64 - shift);
    let mut matched = 0;
    loop {
        let word = u64::from_le_bytes(*crate::prefix::<8>(planes.get(at..)?)?);
        matched ^= word & mask;
        if rest == 0 {
            break;
        }
        mask = rest.truncate_to::<u64>();
        rest >>= 64;
        at += width * 8;
    }
    Some(matched.count_ones() & 1)
}

impl<'a> RibbonFilterRef<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Option<Self> {
        let starts = blaze_int::idx(u32::from_le_bytes(*crate::prefix::<4>(bytes)?));
        let width = usize::from(bytes.get(4)?.checked_sub(BAND_TAG)?);
        let planes = bytes.get(HEADER..)?;
        if !matches!(width, 8 | 10) || planes.len() != blocks(starts).checked_mul(width * 8)? {
            return None;
        }
        Some(Self { starts, width, bytes })
    }

    pub(crate) fn matches_sidecar(&self, count: usize) -> bool {
        // Root filters omit the entry count but always include the root key.
        if count == 0 {
            self.width == usize::from(Width::Ten.bits()) && self.starts >= 2
        } else {
            self.width == usize::from(Width::Eight.bits()) && band_starts(count) == Some(self.starts)
        }
    }

    pub fn may_contain(&self, key: &[u8; 32]) -> bool {
        if self.starts == 0 {
            return false;
        }
        let (slot, row) = band(key, self.starts);
        // Only an observed odd parity can rule out the key.
        let Some(planes) = self.bytes.get(HEADER..) else { return true };
        (0..self.width).all(|bit| parity(planes, self.width, slot, row, bit) != Some(1))
    }
}

#[test]
fn ribbon_rejects_plane_lengths_that_wrap_on_32_bit_hosts() {
    assert_eq!(encoded_len(usize::MAX, Width::Ten), None);
    assert_eq!(encoded_len(0, Width::Ten), Some(HEADER));
    assert_eq!(encoded_len(1, Width::Ten), Some(HEADER + 3 * 80));
    // 53,687,092 blocks of 80 bytes require 2^32 + 64 bytes.
    let mut bytes = [0; HEADER + 64];
    bytes[..4].copy_from_slice(&(53_687_090u32 * 64).to_le_bytes());
    bytes[4] = BAND_TAG | Width::Ten.bits();
    assert!(RibbonFilterRef::from_bytes(&bytes).is_none());
}
