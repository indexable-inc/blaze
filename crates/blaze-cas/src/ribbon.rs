//! Homogeneous 64-wide band equations over GF(2), stored in blocks of bit planes.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_ids::ContentId;
use blaze_int::{Int, Narrowed};
use blaze_own::{AllocFailure, Vec};
use core::alloc::Allocator;

const HEADER: usize = 5;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Width {
    Eight = 8,
    Ten = 10,
}

pub struct RibbonFilter<A: Allocator> {
    bytes: Vec<u8, A>,
}

#[derive(Clone, Copy)]
pub struct RibbonFilterRef<'a> {
    starts: usize,
    width: usize,
    planes: &'a [u8],
}

fn band(key: &[u8; 32], starts: usize) -> (usize, u128) {
    let hash = ContentId::of("blaze homogeneous ribbon 2", key).0;
    let position = u64::from_le_bytes(hash[..8].try_into().expect("8 bytes"));
    let row = u128::from_le_bytes(hash[8..24].try_into().expect("16 bytes")) | 1;
    (((u128::from(position) * starts as u128) >> 64) as usize, row)
}

// The wider band reduces the chance that a nonmember's equation is in the
// span of the member equations, which would make it pass every plane.
fn blocks(starts: usize) -> usize {
    if starts == 0 { 0 } else { starts.div_ceil(64) + 2 - usize::from(starts % 64 == 1) }
}

impl<A: Allocator + Clone> RibbonFilter<A> {
    /// Dependent equations reduce to zero and require no special case or retry.
    pub fn build(keys: &[[u8; 32]], width: Width, alloc: A) -> Option<Self> {
        let output = alloc.clone();
        let bytes = Self::build_in(keys, width, alloc, |len| {
            match Vec::try_with_capacity_in(len, output) {
                Ok(bytes) => Some(bytes),
                Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => None,
            }
        })?;
        Some(Self { bytes })
    }

    /// Give the caller the encoded length to reserve its whole frame, then solve
    /// the filter directly after the prefix returned by `begin`.
    pub(crate) fn build_in(
        keys: &[[u8; 32]],
        width: Width,
        alloc: A,
        begin: impl FnOnce(usize) -> Option<Vec<u8, A>>,
    ) -> Option<Vec<u8, A>> {
        let n = keys.len();
        let starts = match n.checked_add(n.div_ceil(50))?.narrow::<u32>() {
            Ok(starts) => starts,
            Err(Narrowed { .. }) => return None,
        };
        let slots = blocks(starts as usize) * 64;
        let len = HEADER + slots / 8 * width as usize;
        let mut frame = begin(len)?;
        let prefix = frame.len();
        frame.extend_from_slice(&starts.to_le_bytes());
        frame.push(width as u8);
        frame.resize(prefix + len, 0);
        let bytes = &mut frame[prefix..];
        let mut pivots = match Vec::try_with_capacity_in(slots, alloc) {
            Ok(pivots) => pivots,
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        pivots.resize(slots, 0u128);
        for key in keys {
            let (mut slot, mut row) = band(key, starts as usize);
            while row != 0 {
                if pivots[slot] == 0 {
                    pivots[slot] = row;
                    break;
                }
                row ^= pivots[slot];
                let shift = row.trailing_zeros();
                slot += shift as usize;
                row = row.checked_shr(shift).unwrap_or(0);
            }
        }
        let mut seed = blaze_ids::b3::Hasher::new_derive_key("blaze homogeneous ribbon free variables 1");
        keys.iter().for_each(|key| { seed.update(key); });
        seed.finalize_xof().fill(&mut bytes[HEADER..]);
        let width = width as usize;
        for (slot, &row) in pivots.iter().enumerate().rev() {
            if row == 0 {
                continue;
            }
            for bit in 0..width {
                let parity = parity(&bytes[HEADER..], width, slot, row >> 1 << 1, bit);
                let at = HEADER + (slot / 64 * width + bit) * 8 + slot % 64 / 8;
                let mask = 1 << (slot % 8);
                bytes[at] = (bytes[at] & !mask) | (parity as u8 * mask);
            }
        }
        Some(frame)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn as_ref(&self) -> RibbonFilterRef<'_> {
        RibbonFilterRef::from_bytes(self.as_bytes()).expect("built Ribbon layout")
    }
}

fn parity(planes: &[u8], width: usize, slot: usize, row: u128, bit: usize) -> u32 {
    let shift = slot % 64;
    let mut at = (slot / 64 * width + bit) * 8;
    let mut mask = (row as u64) << shift;
    let mut rest = row >> (64 - shift);
    let mut matched = 0;
    loop {
        let word = u64::from_le_bytes(planes[at..at + 8].try_into().expect("8 bytes"));
        matched ^= word & mask;
        if rest == 0 {
            break;
        }
        mask = rest as u64;
        rest >>= 64;
        at += width * 8;
    }
    matched.count_ones() & 1
}

impl<'a> RibbonFilterRef<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Option<Self> {
        let starts = u32::from_le_bytes(*bytes.first_chunk::<4>()?) as usize;
        let width = usize::from(*bytes.get(4)?);
        if !matches!(width, 8 | 10) || bytes.len() != HEADER + blocks(starts) * width * 8 {
            return None;
        }
        Some(Self { starts, width, planes: &bytes[HEADER..] })
    }

    pub fn may_contain(&self, key: &[u8; 32]) -> bool {
        if self.starts == 0 {
            return false;
        }
        let (slot, row) = band(key, self.starts);
        (0..self.width).all(|bit| parity(self.planes, self.width, slot, row, bit) == 0)
    }
}
