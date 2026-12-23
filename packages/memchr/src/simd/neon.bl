//! Little-endian AArch64 NEON byte chunks.

#![expect(
    unsafe_code,
    reason = "NEON unaligned loads read complete byte arrays and NEON intrinsics are gated by cfg(target_feature = \"neon\")"
)]

use core::arch::aarch64::{
    uint8x16_t, vaddq_u8, vandq_u8, vbicq_u8, vceqq_u8, vcgeq_u8, vcleq_u8, vdupq_n_u8,
    vget_lane_u64, vgetq_lane_u16, vgetq_lane_u64, vld1q_u8, vmaxvq_u8, vorrq_u8, vpaddq_u8,
    vreinterpret_u64_u8, vreinterpretq_s8_u8, vreinterpretq_u8_s8, vreinterpretq_u16_u8,
    vreinterpretq_u64_u8, vshrn_n_u16, vshrq_n_s8,
};

use super::ByteMask;
use super::swar::sum_u64_bytes;

/// Zero-cost marker for the caller's NEON proof inside an `unsafe` block for both `rustc`
/// (avoiding `unused_unsafe` on `+neon` targets) and `blaze` (which requires `unsafe` for
/// `#[target_feature(enable = "neon")]` intrinsics).
///
/// # Safety
/// The target must support NEON, as required by this module's compile-time gate.
#[inline(always)]
const unsafe fn neon_proven() {}

/// Sixteen bytes in one NEON register.
#[derive(Clone, Copy)]
pub struct ByteChunk(uint8x16_t);

impl ByteChunk {
    /// Number of bytes in a register.
    pub const WIDTH: usize = 16;

    /// Broadcast a byte to every lane.
    #[inline]
    pub fn splat(value: u8) -> Self {
        // SAFETY: This module is gated by `cfg(all(target_arch = "aarch64", target_feature = "neon"))`.
        let lanes = unsafe {
            neon_proven();
            vdupq_n_u8(value)
        };
        Self(lanes)
    }

    /// Load the first full chunk, with no alignment requirement.
    #[inline]
    pub fn load_unaligned(bytes: &[u8]) -> Option<Self> {
        let chunk = crate::simd::load_prefix::<16>(bytes)?;
        // SAFETY: The array contains 16 readable bytes and `vld1q_u8` accepts unaligned addresses;
        // NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe { vld1q_u8(chunk.as_ptr()) };
        Some(Self(lanes))
    }

    /// Compare lanes for equality, returning 0xff for a match and zero otherwise.
    #[inline]
    pub fn eq(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vceqq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Compare lanes for unsigned greater-than or equality.
    #[inline]
    pub fn ge(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vcgeq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Compare lanes for unsigned less-than or equality.
    #[inline]
    pub fn le(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vcleq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Compute the bitwise AND.
    #[inline]
    pub fn and(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vandq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Compute the bitwise OR.
    #[inline]
    pub fn or(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vorrq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Clear bits set in `other`.
    #[inline]
    pub fn andnot(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vbicq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Extract the top bit of every byte as a strided 4-bit-per-lane mask.
    #[inline]
    pub fn to_mask(self) -> ByteMask {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        // Arithmetic right-shift by 7 smears each byte's top bit across all 8 bits (`0xff`/`0x00`)
        // so `vshrn_n_u16::<4>` produces `0xf` or `0x0` in every nibble for both even and odd lanes.
        let packed = unsafe {
            neon_proven();
            let signs = vreinterpretq_u8_s8(vshrq_n_s8::<7>(vreinterpretq_s8_u8(self.0)));
            vget_lane_u64::<0>(vreinterpret_u64_u8(vshrn_n_u16::<4>(vreinterpretq_u16_u8(signs))))
        };
        ByteMask::new(packed & 0x1111_1111_1111_1111, 4)
    }

    /// Extract the top bit of every byte as one bit per lane.
    #[inline]
    pub fn compact_mask(self) -> u32 {
        const WEIGHTS: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
        // SAFETY: `WEIGHTS` contains 16 readable bytes, `vld1q_u8` accepts unaligned addresses,
        // and NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let mask = unsafe {
            let weights = vld1q_u8(WEIGHTS.as_ptr());
            let signs = vreinterpretq_u8_s8(vshrq_n_s8::<7>(vreinterpretq_s8_u8(self.0)));
            let weighted = vandq_u8(signs, weights);
            let pairs = vpaddq_u8(weighted, weighted);
            let quads = vpaddq_u8(pairs, pairs);
            let octets = vpaddq_u8(quads, quads);
            vgetq_lane_u16::<0>(vreinterpretq_u16_u8(octets))
        };
        u32::from(mask)
    }

    /// Check whether any lane has its top bit set.
    #[inline]
    pub fn any_non_ascii(self) -> bool {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let max_lane = unsafe {
            neon_proven();
            vmaxvq_u8(self.0)
        };
        max_lane >= 0x80
    }

    /// Add each pair of lanes modulo 256.
    #[inline]
    pub fn wrapping_add(self, other: Self) -> Self {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let lanes = unsafe {
            neon_proven();
            vaddq_u8(self.0, other.0)
        };
        Self(lanes)
    }

    /// Sum the unsigned lanes without wrapping the total.
    #[inline]
    pub fn sum_bytes(self) -> usize {
        // SAFETY: NEON availability is guaranteed by this module's `cfg(target_feature = "neon")`.
        let (lo, hi) = unsafe {
            neon_proven();
            let words = vreinterpretq_u64_u8(self.0);
            (vgetq_lane_u64::<0>(words), vgetq_lane_u64::<1>(words))
        };
        sum_u64_bytes(lo) + sum_u64_bytes(hi)
    }
}
