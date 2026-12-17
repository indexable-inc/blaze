//! Portable byte scanning using eight lanes of a single machine word.

use blaze_int::Int;

use super::ByteMask;

const HIGH_BITS: u64 = 0x8080_8080_8080_8080;
const LOW_BITS: u64 = !HIGH_BITS;
const ONES: u64 = 0x0101_0101_0101_0101;

/// Eight byte lanes in input order, starting at the least significant byte.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ByteChunk(u64);

impl ByteChunk {
    /// Number of lanes in a chunk.
    pub const WIDTH: usize = 8;

    /// Broadcast a byte to every lane.
    #[inline]
    pub fn splat(byte: u8) -> Self {
        Self(u64::from(byte) * ONES)
    }

    /// Load the first eight bytes, or return `None` if fewer are available.
    #[inline]
    pub fn load_unaligned(bytes: &[u8]) -> Option<Self> {
        super::load_prefix::<8>(bytes).map(|word| Self(u64::from_le_bytes(*word)))
    }

    /// Set all bits in equal lanes and clear all others.
    #[inline]
    pub fn eq(self, other: Self) -> Self {
        Self(expand_high_bits(eq_swar(self.0, other.0)))
    }

    /// Set all bits in lanes greater than or equal to their counterparts.
    #[inline]
    pub fn ge(self, other: Self) -> Self {
        Self(expand_high_bits(HIGH_BITS ^ lt_u8_swar(self.0, other.0)))
    }

    /// Set all bits in lanes less than or equal to their counterparts.
    #[inline]
    pub fn le(self, other: Self) -> Self {
        other.ge(self)
    }

    /// Set all bits in lanes inside their inclusive bounds.
    #[inline]
    pub fn in_range(self, lower: Self, upper: Self) -> Self {
        Self(expand_high_bits(in_range_u8_swar(self.0, lower.0, upper.0)))
    }

    /// Intersect the bits of two chunks.
    #[inline]
    pub fn and(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Combine the bits of two chunks.
    #[inline]
    pub fn or(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Keep the bits of this chunk that are clear in the other chunk.
    #[inline]
    pub fn andnot(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Extract the high bit of each lane as a byte mask.
    #[inline]
    pub fn to_mask(self) -> ByteMask {
        ByteMask::new(u64::from(self.compact_mask()), 1)
    }

    /// Check whether any lane has its high bit set.
    #[inline]
    pub fn any_non_ascii(self) -> bool {
        (self.0 & HIGH_BITS) != 0
    }

    /// Extract the top bit of every byte as a compact 8-bit mask.
    #[inline]
    pub fn compact_mask(self) -> u32 {
        u32::from(pack_bits_8(self.0 & HIGH_BITS))
    }

    /// Add each pair of lanes modulo 256.
    #[inline]
    pub fn wrapping_add(self, other: Self) -> Self {
        let low_sum = (self.0 & LOW_BITS) + (other.0 & LOW_BITS);
        Self(low_sum ^ ((self.0 ^ other.0) & HIGH_BITS))
    }

    /// Sum the unsigned lanes without wrapping the total.
    #[inline]
    pub fn sum_bytes(self) -> usize {
        sum_u64_bytes(self.0)
    }
}

/// Sums the 8 unsigned byte lanes of a 64-bit word without overflow (max sum 8 * 255 = 2040).
#[inline]
pub(super) fn sum_u64_bytes(word: u64) -> usize {
    const EVEN_BYTES: u64 = 0x00ff_00ff_00ff_00ff;
    const ONE_PER_PAIR: u64 = 0x0001_0001_0001_0001;
    let pairs = (word & EVEN_BYTES) + ((word >> 8) & EVEN_BYTES);
    // The largest possible sum is 2040, so it fits in 16 bits and in `usize` on every target.
    (pairs.wrapping_mul(ONE_PER_PAIR) >> 48).truncate_to::<usize>()
}

/// Each low-seven-bit lane is at most 127. Adding 127 sets the high bit exactly
/// when those bits differ, without carrying into the next lane.
#[inline]
fn eq_swar(left: u64, right: u64) -> u64 {
    let differing = left ^ right;
    !(((differing & LOW_BITS) + LOW_BITS) | differing) & HIGH_BITS
}

/// The high bit in each lane prevents borrowing across lanes. Where the operands'
/// original high bits differ, those bits determine the unsigned ordering.
#[inline]
fn lt_u8_swar(left: u64, right: u64) -> u64 {
    let low_order = !((left | HIGH_BITS) - (right & LOW_BITS));
    let different_high_bits = left ^ right;
    ((low_order & !different_high_bits) | (!left & right)) & HIGH_BITS
}

#[inline]
fn in_range_u8_swar(bytes: u64, lower: u64, upper: u64) -> u64 {
    HIGH_BITS ^ (lt_u8_swar(bytes, lower) | lt_u8_swar(upper, bytes))
}

#[inline]
fn expand_high_bits(high: u64) -> u64 {
    high | (high - (high >> 7))
}

#[inline]
fn pack_bits_8(mask: u64) -> u8 {
    (((mask >> 7).wrapping_mul(0x0102_0408_1020_4080)) >> 56).truncate_to::<u8>()
}

/// Name of the portable word backend.
pub const fn simd_backend_name() -> &'static str {
    "swar-8"
}

/// Number of byte lanes in one word.
pub const fn simd_width() -> usize {
    ByteChunk::WIDTH
}

/// SWAR uses integer instructions.
pub const fn is_hardware_simd_active() -> bool {
    false
}

// Compile the same loops against the portable chunk type.
#[path = "scan.rs"]
mod scan;
pub use scan::*;
