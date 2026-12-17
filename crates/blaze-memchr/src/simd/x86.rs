//! SSE2 and AVX2 byte chunks.

#![expect(
    unsafe_code,
    reason = "x86 unaligned loads read complete byte arrays and SSE2/AVX2 intrinsics carry ISA proofs"
)]

/// Zero-cost marker for the caller's ISA proof inside an `unsafe` block for both `rustc`
/// (avoiding `unused_unsafe` on targets where register intrinsics are safe) and `blaze`
/// (which requires `unsafe` for `#[target_feature]` intrinsics).
///
/// # Safety
/// The enclosing operation requires either the SSE2 module's compile-time
/// guarantee or an AVX2 proof for the current execution environment.
#[inline(always)]
const unsafe fn isa_proven() {}

/// Proof that AVX2 instructions can execute in the current environment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Avx2(());

impl Avx2 {
    /// Create a proof from a successful AVX2 feature check.
    ///
    /// # Safety
    ///
    /// AVX2 must be usable, including operating-system support for the extended
    /// register state, wherever the token or chunks created with it are used.
    /// Both are freely copyable and transferable across threads. A check on
    /// one core suffices only if the guarantee holds after thread migration
    /// and on every thread that can receive a copy.
    #[inline]
    pub const unsafe fn new_unchecked() -> Self {
        Self(())
    }

    /// Create a proof when the compilation target requires AVX2.
    #[cfg(target_feature = "avx2")]
    #[inline]
    pub const fn guaranteed() -> Self {
        Self(())
    }
}

/// Sixteen-byte chunks on targets that guarantee SSE2.
#[cfg(target_feature = "sse2")]
pub mod sse2 {
    use core::arch::x86_64::{
        __m128i, _mm_add_epi8, _mm_and_si128, _mm_andnot_si128, _mm_cmpeq_epi8, _mm_cvtsi128_si64,
        _mm_loadu_si128, _mm_max_epu8, _mm_min_epu8, _mm_movemask_epi8, _mm_or_si128,
        _mm_set1_epi8, _mm_srli_si128,
    };

    use super::super::ByteMask;
    use super::super::swar::sum_u64_bytes;
    use super::isa_proven;

    /// Sixteen bytes in one SSE2 register.
    #[derive(Clone, Copy)]
    pub struct ByteChunk(__m128i);

    impl ByteChunk {
        /// Number of bytes in a register.
        pub const WIDTH: usize = 16;

        /// Broadcast a byte to every lane.
        #[inline]
        pub fn splat(value: u8) -> Self {
            // SAFETY: This module is gated by `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_set1_epi8(i8::from_ne_bytes([value]))
            };
            Self(lanes)
        }

        /// Load the first full chunk, with no alignment requirement.
        #[inline]
        pub fn load_unaligned(bytes: &[u8]) -> Option<Self> {
            let chunk = crate::simd::load_prefix::<16>(bytes)?;
            // SAFETY: The array contains 16 readable bytes, `loadu` has no alignment requirement,
            // and SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe { _mm_loadu_si128(chunk.as_ptr().cast()) };
            Some(Self(lanes))
        }

        /// Compare lanes for equality, returning 0xff for a match and zero otherwise.
        #[inline]
        pub fn eq(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_cmpeq_epi8(self.0, other.0)
            };
            Self(lanes)
        }

        /// Compare lanes for unsigned greater-than or equality.
        #[inline]
        pub fn ge(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_cmpeq_epi8(self.0, _mm_max_epu8(self.0, other.0))
            };
            Self(lanes)
        }

        /// Compare lanes for unsigned less-than or equality.
        #[inline]
        pub fn le(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_cmpeq_epi8(self.0, _mm_min_epu8(self.0, other.0))
            };
            Self(lanes)
        }

        /// Compute the bitwise AND.
        #[inline]
        pub fn and(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_and_si128(self.0, other.0)
            };
            Self(lanes)
        }

        /// Compute the bitwise OR.
        #[inline]
        pub fn or(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_or_si128(self.0, other.0)
            };
            Self(lanes)
        }

        /// Clear bits set in `other`.
        #[inline]
        pub fn andnot(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_andnot_si128(other.0, self.0)
            };
            Self(lanes)
        }

        /// Extract the top bit of every byte as one bit per lane.
        #[inline]
        pub fn to_mask(self) -> ByteMask {
            ByteMask::new(u64::from(self.compact_mask()), 1)
        }

        /// Extract the top bit of every byte as a compact mask.
        #[inline]
        pub fn compact_mask(self) -> u32 {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let raw = unsafe {
                isa_proven();
                _mm_movemask_epi8(self.0)
            };
            u32::from_ne_bytes(raw.to_ne_bytes())
        }

        /// Check whether any lane has its top bit set.
        #[inline]
        pub fn any_non_ascii(self) -> bool {
            self.compact_mask() != 0
        }

        /// Add each pair of lanes modulo 256.
        #[inline]
        pub fn wrapping_add(self, other: Self) -> Self {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let lanes = unsafe {
                isa_proven();
                _mm_add_epi8(self.0, other.0)
            };
            Self(lanes)
        }

        /// Sum the unsigned lanes without wrapping the total.
        #[inline]
        pub fn sum_bytes(self) -> usize {
            // SAFETY: SSE2 availability is guaranteed by this module's `cfg(target_feature = "sse2")`.
            let (lo, hi) = unsafe {
                isa_proven();
                let lo = u64::from_ne_bytes(_mm_cvtsi128_si64(self.0).to_ne_bytes());
                let hi =
                    u64::from_ne_bytes(_mm_cvtsi128_si64(_mm_srli_si128::<8>(self.0)).to_ne_bytes());
                (lo, hi)
            };
            sum_u64_bytes(lo) + sum_u64_bytes(hi)
        }
    }
}

/// Thirty-two-byte chunks constructed with an AVX2 feature proof.
pub mod avx2 {
    use core::arch::x86_64::{
        __m256i, _mm_cvtsi128_si64, _mm_srli_si128, _mm256_add_epi8, _mm256_and_si256,
        _mm256_andnot_si256, _mm256_castsi256_si128, _mm256_cmpeq_epi8, _mm256_extracti128_si256,
        _mm256_loadu_si256, _mm256_max_epu8, _mm256_min_epu8, _mm256_movemask_epi8,
        _mm256_or_si256, _mm256_set1_epi8,
    };

    use super::super::ByteMask;
    use super::super::swar::sum_u64_bytes;
    pub use super::Avx2;
    use super::isa_proven;

    /// Thirty-two bytes in one AVX2 register. Construction proves feature availability.
    #[derive(Clone, Copy)]
    pub struct ByteChunk(__m256i);

    impl ByteChunk {
        /// Number of bytes in a register.
        pub const WIDTH: usize = 32;

        /// Broadcast a byte on targets that guarantee AVX2.
        #[cfg(target_feature = "avx2")]
        #[inline]
        pub fn splat(value: u8) -> Self {
            Self::splat_with(value, Avx2::guaranteed())
        }

        /// Load the first full chunk on targets that guarantee AVX2.
        #[cfg(target_feature = "avx2")]
        #[inline]
        pub fn load_unaligned(bytes: &[u8]) -> Option<Self> {
            Self::load_unaligned_with(bytes, Avx2::guaranteed())
        }

        /// Broadcast a byte to every lane with the supplied feature proof.
        #[inline]
        pub fn splat_with(value: u8, _proof: Avx2) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(value: u8) -> __m256i {
                // SAFETY: Caller supplied an AVX2 proof and this fn enables `avx2`.
                unsafe {
                    isa_proven();
                    _mm256_set1_epi8(i8::from_ne_bytes([value]))
                }
            }

            // SAFETY: The caller supplied an AVX2 feature proof.
            let lanes = unsafe { run(value) };
            Self(lanes)
        }

        /// Load the first full chunk with the supplied feature proof and no alignment requirement.
        #[inline]
        pub fn load_unaligned_with(bytes: &[u8], _proof: Avx2) -> Option<Self> {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(chunk: &[u8; 32]) -> __m256i {
                // SAFETY: The array contains 32 readable bytes and loadu has no alignment requirement.
                unsafe { _mm256_loadu_si256(chunk.as_ptr().cast()) }
            }

            let chunk = crate::simd::load_prefix::<32>(bytes)?;
            // SAFETY: The caller supplied an AVX2 feature proof.
            let lanes = unsafe { run(chunk) };
            Some(Self(lanes))
        }

        /// Compare lanes for equality, returning 0xff for a match and zero otherwise.
        #[inline]
        pub fn eq(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_cmpeq_epi8(a, b)
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Compare lanes for unsigned greater-than or equality.
        #[inline]
        pub fn ge(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_cmpeq_epi8(a, _mm256_max_epu8(a, b))
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Compare lanes for unsigned less-than or equality.
        #[inline]
        pub fn le(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_cmpeq_epi8(a, _mm256_min_epu8(a, b))
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Compute the bitwise AND.
        #[inline]
        pub fn and(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_and_si256(a, b)
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Compute the bitwise OR.
        #[inline]
        pub fn or(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_or_si256(a, b)
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Clear bits set in `other`.
        #[inline]
        pub fn andnot(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_andnot_si256(b, a)
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Add each pair of lanes modulo 256.
        #[inline]
        pub fn wrapping_add(self, other: Self) -> Self {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(a: __m256i, b: __m256i) -> __m256i {
                // SAFETY: This function enables AVX2 and the caller proved availability.
                unsafe {
                    isa_proven();
                    _mm256_add_epi8(a, b)
                }
            }

            // SAFETY: Both chunks were constructed with an AVX2 proof.
            Self(unsafe { run(self.0, other.0) })
        }

        /// Extract the top bit of every byte as one bit per lane.
        #[inline]
        pub fn to_mask(self) -> ByteMask {
            ByteMask::new(u64::from(self.compact_mask()), 1)
        }

        /// Extract the top bit of every byte as a compact mask.
        #[inline]
        pub fn compact_mask(self) -> u32 {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(value: __m256i) -> u32 {
                // SAFETY: Chunk was constructed with an AVX2 proof and this fn enables `avx2`.
                let raw = unsafe {
                    isa_proven();
                    _mm256_movemask_epi8(value)
                };
                u32::from_ne_bytes(raw.to_ne_bytes())
            }

            // SAFETY: The chunk was constructed with an AVX2 proof.
            unsafe { run(self.0) }
        }

        /// Check whether any lane has its top bit set.
        #[inline]
        pub fn any_non_ascii(self) -> bool {
            self.compact_mask() != 0
        }

        /// Sum the unsigned lanes without wrapping the total.
        #[inline]
        pub fn sum_bytes(self) -> usize {
            #[inline]
            #[target_feature(enable = "avx2")]
            unsafe fn run(value: __m256i) -> [u64; 4] {
                // SAFETY: Chunk was constructed with an AVX2 proof and this fn enables `avx2`.
                unsafe {
                    isa_proven();
                    let low = _mm256_castsi256_si128(value);
                    let high = _mm256_extracti128_si256::<1>(value);
                    [
                        u64::from_ne_bytes(_mm_cvtsi128_si64(low).to_ne_bytes()),
                        u64::from_ne_bytes(
                            _mm_cvtsi128_si64(_mm_srli_si128::<8>(low)).to_ne_bytes(),
                        ),
                        u64::from_ne_bytes(_mm_cvtsi128_si64(high).to_ne_bytes()),
                        u64::from_ne_bytes(
                            _mm_cvtsi128_si64(_mm_srli_si128::<8>(high)).to_ne_bytes(),
                        ),
                    ]
                }
            }

            // SAFETY: The chunk was constructed with an AVX2 proof.
            let [a, b, c, d] = unsafe { run(self.0) };
            sum_u64_bytes(a) + sum_u64_bytes(b) + sum_u64_bytes(c) + sum_u64_bytes(d)
        }
    }
}
