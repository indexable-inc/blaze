//! Allocation-free byte scans with compile-time selection of the native vector backend.
//!
//! The first byte of a chunk is lane zero. Comparisons produce all-one or
//! all-zero bytes, so their results can be combined before extracting a mask.

use blaze_int::{Cast, Int};

/// Keep the full-width load proof in the reference passed to each backend.
#[inline]
fn load_prefix<const N: usize>(bytes: &[u8]) -> Option<&[u8; N]> {
    match <&[u8; N]>::try_from(bytes.get(..N)?) {
        Ok(chunk) => Some(chunk),
        Err(_) => None,
    }
}

/// The high bits of a byte chunk, with lane zero corresponding to its first byte.
///
/// Pass the number of lanes to consider, up to the chunk's width, to methods
/// that take a lane count.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ByteMask {
    bits: u64,
    stride: u8,
}

impl ByteMask {
    // Exactly one representative bit per matching lane, at i * stride.
    const fn new(bits: u64, stride: u8) -> Self {
        Self { bits, stride }
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    #[inline]
    pub const fn any(self) -> bool {
        !self.is_empty()
    }

    #[inline]
    fn lane_bits(self, lanes: usize) -> u64 {
        let representatives = if self.stride == 4 { 0x1111_1111_1111_1111 } else { u64::MAX };
        representatives & low_bits(lanes.saturating_mul(usize::from(self.stride)))
    }

    #[inline]
    pub fn all(self, lanes: usize) -> bool {
        self.first_unset(lanes).is_none()
    }

    #[inline]
    fn first(self, bits: u64) -> Option<usize> {
        (bits != 0).then(|| bits.trailing_zeros().widen_to::<usize>() / usize::from(self.stride))
    }

    #[inline]
    pub fn first_set(self) -> Option<usize> {
        self.first(self.bits)
    }

    #[inline]
    pub fn first_unset(self, lanes: usize) -> Option<usize> {
        self.first(!self.bits & self.lane_bits(lanes))
    }

    #[inline]
    fn last(self, bits: u64) -> Option<usize> {
        (bits != 0)
            .then(|| (63 - bits.leading_zeros().widen_to::<usize>()) / usize::from(self.stride))
    }

    #[inline]
    pub fn last_set(self, lanes: usize) -> Option<usize> {
        self.last(self.bits & self.lane_bits(lanes))
    }

    #[inline]
    fn last_unset(self, lanes: usize) -> Option<usize> {
        self.last(!self.bits & self.lane_bits(lanes))
    }

    pub const fn count_ones(self) -> usize {
        Cast::<u32, usize>::widen(self.bits.count_ones())
    }

    /// Returns at most the first 32 lanes, packed from the least significant bit.
    pub fn to_compact_u32(self, lanes: usize) -> u32 {
        let clamped = lanes.min(32);
        let mut bits = self.bits & self.lane_bits(clamped);
        if self.stride == 4 {
            bits = (bits | (bits >> 3)) & 0x0303_0303_0303_0303;
            bits = (bits | (bits >> 6)) & 0x000f_000f_000f_000f;
            bits = (bits | (bits >> 12)) & 0x0000_00ff_0000_00ff;
            bits |= bits >> 24;
        }
        bits.truncate_to::<u32>() & low_bits(clamped).truncate_to::<u32>()
    }

    /// Visits the set lanes in input order, adding `base` to each lane index.
    #[inline]
    pub fn for_each_set(self, base: usize, mut f: impl FnMut(usize)) {
        let mut bits = self.bits;
        while let Some(lane) = self.first(bits) {
            if let Some(at) = base.checked_add(lane) {
                f(at);
            }
            bits &= bits - 1;
        }
    }

    /// Visits set lanes in input order, stopping at the first error.
    #[inline]
    pub fn try_for_each_set<E>(
        self,
        base: usize,
        mut f: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut bits = self.bits;
        while let Some(lane) = self.first(bits) {
            if let Some(at) = base.checked_add(lane) {
                f(at)?;
            }
            bits &= bits - 1;
        }
        Ok(())
    }
}

const fn low_bits(n: usize) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// One bit per structural byte in the first 64 bytes of an input.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StructuralMask {
    pub braces: u64,
    pub quotes: u64,
    pub slashes: u64,
    pub backslashes: u64,
    pub newlines: u64,
    pub any: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ScanCursorStats {
    /// Full native hardware vectors visited.
    pub vector_chunks: usize,
    /// Bytes outside those vectors, including all bytes on portable backends.
    pub tail_bytes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CountedNewlines {
    pub count: usize,
    pub stats: ScanCursorStats,
}

#[macro_use]
mod scan;

#[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
pub mod neon;
pub mod scalar_oracle;
pub mod swar;
#[cfg(target_arch = "x86_64")]
pub mod x86;

#[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
pub use neon::ByteChunk;
#[cfg(not(any(
    all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"),
    all(target_arch = "x86_64", any(target_feature = "sse2", target_feature = "avx2")),
)))]
pub use swar::ByteChunk;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub use x86::avx2::ByteChunk;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2", not(target_feature = "avx2")))]
pub use x86::sse2::ByteChunk;

/// Reports the byte-scanning backend selected at compile time.
pub const fn simd_backend_name() -> &'static str {
    if cfg!(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")) {
        "neon-16"
    } else if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
        "avx2-32"
    } else if cfg!(all(target_arch = "x86_64", target_feature = "sse2")) {
        "sse2-16"
    } else {
        "swar-8"
    }
}

pub const fn simd_width() -> usize {
    ByteChunk::WIDTH
}

pub const fn is_hardware_simd_active() -> bool {
    ByteChunk::WIDTH > 8
}

scanner_api!(is_hardware_simd_active());

#[cfg(test)]
mod tests;
