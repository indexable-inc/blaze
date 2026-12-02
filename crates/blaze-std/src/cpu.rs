//! Zero-cost CPU ISA capability proofs ([`Neon`]) and safe register SIMD primitives
//! (`#![no_std]`, zero runtime dispatch overhead on Apple Silicon & AArch64).
//!
//! # Capability-gated safe SIMD
//!
//! Calling raw `core::arch::aarch64` intrinsics scatters `unsafe` blocks across user SIMD code
//! because each intrinsic requires proving CPU feature availability and memory safety.
//!
//! [`Neon`] solves both once at the boundary:
//! - [`Neon`] is a zero-sized (`size_of::<Neon>() == 0`), `Copy`, unforgeable proof token minted
//!   only by [`Neon::detect`].
//! - On AArch64 (`target_arch = "aarch64"` with mandatory Armv8-A `neon`), [`Neon::detect`] is a
//!   `const fn` returning `Some(Neon)` — **0 ns, branchless, zero TLS, zero ambient globals**
//!   (Rule 75). On targets without NEON, it returns `None`.
//! - Every register SIMD operation takes `self: Neon` (ready for `using cpu: Neon` and
//!   `bstd::context::CxBundle`) and fixed-size arrays (`&[T; 16]`, `&[T; 4]`), aligned wrappers
//!   ([`Align16`]), or bounds-checked slices, making user SIMD code **100% safe Rust**
//!   (`#![forbid(unsafe_code)]`).
//! - All `unsafe` intrinsic calls are isolated inside the small audited `neon_core` submodule with
//!   explicit `// SAFETY:` invariants.

use core::{fmt, mem::{align_of, size_of}};

/// Zero-cost 16-byte aligned wrapper for statically aligned NEON vector loads and stores.
#[repr(C, align(16))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Align16<T>(pub T);

/// Unforgeable zero-sized capability proof that the CPU supports ARM64 Advanced SIMD (NEON).
///
/// Obtained exclusively via [`Neon::detect`] (const `Some` on Apple Silicon and Linux AArch64;
/// `None` on targets without NEON). Passing `Neon` by value costs 0 bytes and 0 instructions, and
/// works both as an explicit argument and with `using cpu: Neon`.
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Neon {
    _priv: (),
}

const _: () = assert!(size_of::<Neon>() == 0);

impl Neon {
    /// Detects ARM64 NEON support and returns the zero-sized [`Neon`] proof token if supported.
    ///
    /// On AArch64 targets with mandatory Armv8-A NEON (Apple Silicon, Linux ARM64), this is a
    /// compile-time constant `Some(Neon)` — 0 ns, zero branches.
    #[inline(always)]
    pub const fn detect() -> Option<Neon> {
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        {
            Some(Neon { _priv: () })
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
        {
            None
        }
    }

    /// Returns `true` when [`Neon::detect`] succeeds on this target.
    #[inline(always)]
    pub const fn is_supported() -> bool {
        Self::detect().is_some()
    }
}

/// 128-bit vector of 16 unsigned 8-bit lanes (`uint8x16_t` on AArch64 NEON).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct U8x16(neon_core::RawU8x16);

/// 128-bit vector of 4 signed 32-bit lanes (`int32x4_t` on AArch64 NEON).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct I32x4(neon_core::RawI32x4);

/// 128-bit vector of 4 unsigned 32-bit lanes (`uint32x4_t` on AArch64 NEON).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct U32x4(neon_core::RawU32x4);

/// 128-bit vector of 4 IEEE 754 `f32` lanes (`float32x4_t` on AArch64 NEON).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct F32x4(neon_core::RawF32x4);

const _: () = {
    assert!(size_of::<U8x16>() == 16 && align_of::<U8x16>() == 16);
    assert!(size_of::<I32x4>() == 16 && align_of::<I32x4>() == 16);
    assert!(size_of::<U32x4>() == 16 && align_of::<U32x4>() == 16);
    assert!(size_of::<F32x4>() == 16 && align_of::<F32x4>() == 16);
};

impl fmt::Debug for U8x16 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(neon) = Neon::detect() {
            f.debug_tuple("U8x16").field(&neon.to_array_u8x16(*self)).finish()
        } else {
            f.write_str("U8x16(..)")
        }
    }
}

impl fmt::Debug for I32x4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(neon) = Neon::detect() {
            f.debug_tuple("I32x4").field(&neon.to_array_i32x4(*self)).finish()
        } else {
            f.write_str("I32x4(..)")
        }
    }
}

impl fmt::Debug for U32x4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(neon) = Neon::detect() {
            f.debug_tuple("U32x4").field(&neon.to_array_u32x4(*self)).finish()
        } else {
            f.write_str("U32x4(..)")
        }
    }
}

impl fmt::Debug for F32x4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(neon) = Neon::detect() {
            f.debug_tuple("F32x4").field(&neon.to_array_f32x4(*self)).finish()
        } else {
            f.write_str("F32x4(..)")
        }
    }
}

// =================================================================================================
// Audited AArch64 NEON Intrinsic Core (the ONLY `unsafe` in this module)
// =================================================================================================

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[allow(
    unused_unsafe,
    reason = "blaze's type checker requires `unsafe` to call `#[target_feature(enable = \"neon\")]` intrinsics; rustc treats them as safe on +neon targets"
)]
mod neon_core {
    use core::arch::aarch64::{
        float32x4_t, int32x4_t, uint8x16_t, uint32x4_t, vaddq_f32, vaddq_s32, vaddq_u8,
        vaddq_u32, vaddvq_s32, vaddvq_u8, vaddvq_u32, vandq_u8, vandq_u32, vceqq_f32, vceqq_s32,
        vceqq_u8, vceqq_u32, vcltzq_s8, vcltzq_s32, vdupq_n_f32, vdupq_n_s32, vdupq_n_u8,
        vdupq_n_u32, veorq_u8, vfmaq_f32, vget_high_f32, vget_lane_f32, vget_low_f32,
        vgetq_lane_f32, vgetq_lane_u8, vld1q_f32, vld1q_s32, vld1q_u8, vld1q_u32, vmaxq_s32,
        vmaxq_u8, vmaxq_u32, vmaxvq_s32, vmaxvq_u8, vmaxvq_u32, vminq_s32, vminq_u8, vminq_u32,
        vminvq_s32, vminvq_u8, vminvq_u32, vmulq_f32, vmulq_s32, vmulq_u32, vorrq_u8, vpaddq_f32,
        vpaddq_u8, vqaddq_s32, vqaddq_u8, vqaddq_u32, vqsubq_s32, vqsubq_u8, vqsubq_u32,
        vqtbl1q_u8, vreinterpretq_s8_u8, vreinterpretq_s32_u32, vst1q_f32, vst1q_s32, vst1q_u8,
        vst1q_u32, vsubq_f32, vsubq_s32, vsubq_u8, vsubq_u32,
    };
    use core::intrinsics::simd::{simd_maximum_number_nsz, simd_minimum_number_nsz};

    pub type RawU8x16 = uint8x16_t;
    pub type RawI32x4 = int32x4_t;
    pub type RawU32x4 = uint32x4_t;
    pub type RawF32x4 = float32x4_t;

    // Every function in `neon_core` is private to `bstd::cpu` and invoked exclusively by methods
    // taking `self: Neon`, which statically proves ARM64 NEON ISA availability.

    // --- U8x16 ---

    #[inline(always)]
    pub fn splat_u8(v: u8) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register splat.
        unsafe { vdupq_n_u8(v) }
    }

    #[inline(always)]
    pub fn load_u8(src: &[u8; 16]) -> RawU8x16 {
        // SAFETY: `src` is a valid reference to 16 readable bytes; `vld1q_u8` has no alignment
        // requirement, and `Neon` capability guarantees NEON ISA availability.
        unsafe { vld1q_u8(src.as_ptr()) }
    }

    #[inline(always)]
    pub fn store_u8(dst: &mut [u8; 16], v: RawU8x16) {
        // SAFETY: `dst` is a valid unique reference to 16 writable bytes; `vst1q_u8` has no
        // alignment requirement, and `Neon` capability guarantees NEON ISA availability.
        unsafe { vst1q_u8(dst.as_mut_ptr(), v) }
    }

    #[inline(always)]
    pub fn add_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vaddq_u8(a, b) }
    }

    #[inline(always)]
    pub fn sub_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vsubq_u8(a, b) }
    }

    #[inline(always)]
    pub fn sat_add_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqaddq_u8(a, b) }
    }

    #[inline(always)]
    pub fn sat_sub_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqsubq_u8(a, b) }
    }

    #[inline(always)]
    pub fn min_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vminq_u8(a, b) }
    }

    #[inline(always)]
    pub fn max_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmaxq_u8(a, b) }
    }

    #[inline(always)]
    pub fn cmpeq_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vceqq_u8(a, b) }
    }

    #[inline(always)]
    pub fn and_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vandq_u8(a, b) }
    }

    #[inline(always)]
    pub fn or_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vorrq_u8(a, b) }
    }

    #[inline(always)]
    pub fn xor_u8(a: RawU8x16, b: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { veorq_u8(a, b) }
    }

    #[inline(always)]
    pub fn tbl16(table: RawU8x16, indices: RawU8x16) -> RawU8x16 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register `TBL` lookup.
        unsafe { vqtbl1q_u8(table, indices) }
    }

    #[inline(always)]
    pub fn movemask_u8(v: RawU8x16) -> u16 {
        const WEIGHTS: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
        let weights = load_u8(&WEIGHTS);
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register bitmask extraction.
        unsafe {
            // Smear bit 7 of each byte into `0xFF` / `0x00` via signed `< 0`, then weight & pairwise-add.
            let msb_mask = vcltzq_s8(vreinterpretq_s8_u8(v));
            let weighted = vandq_u8(msb_mask, weights);
            let p1 = vpaddq_u8(weighted, weighted);
            let p2 = vpaddq_u8(p1, p1);
            let p3 = vpaddq_u8(p2, p2);
            let lo = vgetq_lane_u8::<0>(p3);
            let hi = vgetq_lane_u8::<1>(p3);
            u16::from(lo) | (u16::from(hi) << 8)
        }
    }

    #[inline(always)]
    pub fn hadd_u8(v: RawU8x16) -> u8 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vaddvq_u8(v) }
    }

    #[inline(always)]
    pub fn hmin_u8(v: RawU8x16) -> u8 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vminvq_u8(v) }
    }

    #[inline(always)]
    pub fn hmax_u8(v: RawU8x16) -> u8 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vmaxvq_u8(v) }
    }

    // --- I32x4 ---

    #[inline(always)]
    pub fn splat_i32(v: i32) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register splat.
        unsafe { vdupq_n_s32(v) }
    }

    #[inline(always)]
    pub fn load_i32(src: &[i32; 4]) -> RawI32x4 {
        // SAFETY: `src` is a valid reference to 4 readable `i32`s; `vld1q_s32` requires only
        // element alignment (4 B, guaranteed by `&[i32; 4]`) and NEON is proven by `Neon`.
        unsafe { vld1q_s32(src.as_ptr()) }
    }

    #[inline(always)]
    pub fn store_i32(dst: &mut [i32; 4], v: RawI32x4) {
        // SAFETY: `dst` is a valid unique reference to 4 writable `i32`s; `vst1q_s32` requires
        // only element alignment and NEON is proven by `Neon`.
        unsafe { vst1q_s32(dst.as_mut_ptr(), v) }
    }

    #[inline(always)]
    pub fn add_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vaddq_s32(a, b) }
    }

    #[inline(always)]
    pub fn sub_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vsubq_s32(a, b) }
    }

    #[inline(always)]
    pub fn sat_add_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqaddq_s32(a, b) }
    }

    #[inline(always)]
    pub fn sat_sub_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqsubq_s32(a, b) }
    }

    #[inline(always)]
    pub fn mul_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmulq_s32(a, b) }
    }

    #[inline(always)]
    pub fn min_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vminq_s32(a, b) }
    }

    #[inline(always)]
    pub fn max_i32(a: RawI32x4, b: RawI32x4) -> RawI32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmaxq_s32(a, b) }
    }

    #[inline(always)]
    pub fn cmpeq_i32(a: RawI32x4, b: RawI32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vceqq_s32(a, b) }
    }

    #[inline(always)]
    pub fn movemask_i32(v: RawI32x4) -> u8 {
        const WEIGHTS: [u32; 4] = [1, 2, 4, 8];
        let weights = load_u32(&WEIGHTS);
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register bitmask extraction.
        unsafe {
            let msb_mask = vcltzq_s32(v);
            vaddvq_u32(vandq_u32(msb_mask, weights)) as u8
        }
    }

    #[inline(always)]
    pub fn hadd_i32(v: RawI32x4) -> i32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vaddvq_s32(v) }
    }

    #[inline(always)]
    pub fn hmin_i32(v: RawI32x4) -> i32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vminvq_s32(v) }
    }

    #[inline(always)]
    pub fn hmax_i32(v: RawI32x4) -> i32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vmaxvq_s32(v) }
    }

    // --- U32x4 ---

    #[inline(always)]
    pub fn splat_u32(v: u32) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register splat.
        unsafe { vdupq_n_u32(v) }
    }

    #[inline(always)]
    pub fn load_u32(src: &[u32; 4]) -> RawU32x4 {
        // SAFETY: `src` is a valid reference to 4 readable `u32`s and NEON is proven by `Neon`.
        unsafe { vld1q_u32(src.as_ptr()) }
    }

    #[inline(always)]
    pub fn store_u32(dst: &mut [u32; 4], v: RawU32x4) {
        // SAFETY: `dst` is a valid unique reference to 4 writable `u32`s and NEON is proven by `Neon`.
        unsafe { vst1q_u32(dst.as_mut_ptr(), v) }
    }

    #[inline(always)]
    pub fn add_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vaddq_u32(a, b) }
    }

    #[inline(always)]
    pub fn sub_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vsubq_u32(a, b) }
    }

    #[inline(always)]
    pub fn sat_add_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqaddq_u32(a, b) }
    }

    #[inline(always)]
    pub fn sat_sub_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vqsubq_u32(a, b) }
    }

    #[inline(always)]
    pub fn mul_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmulq_u32(a, b) }
    }

    #[inline(always)]
    pub fn min_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vminq_u32(a, b) }
    }

    #[inline(always)]
    pub fn max_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmaxq_u32(a, b) }
    }

    #[inline(always)]
    pub fn cmpeq_u32(a: RawU32x4, b: RawU32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vceqq_u32(a, b) }
    }

    #[inline(always)]
    pub fn movemask_u32(v: RawU32x4) -> u8 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reinterpret.
        movemask_i32(unsafe { vreinterpretq_s32_u32(v) })
    }

    #[inline(always)]
    pub fn hadd_u32(v: RawU32x4) -> u32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vaddvq_u32(v) }
    }

    #[inline(always)]
    pub fn hmin_u32(v: RawU32x4) -> u32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vminvq_u32(v) }
    }

    #[inline(always)]
    pub fn hmax_u32(v: RawU32x4) -> u32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register reduction.
        unsafe { vmaxvq_u32(v) }
    }

    // --- F32x4 ---

    #[inline(always)]
    pub fn splat_f32(v: f32) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register splat.
        unsafe { vdupq_n_f32(v) }
    }

    #[inline(always)]
    pub fn load_f32(src: &[f32; 4]) -> RawF32x4 {
        // SAFETY: `src` is a valid reference to 4 readable `f32`s and NEON is proven by `Neon`.
        unsafe { vld1q_f32(src.as_ptr()) }
    }

    #[inline(always)]
    pub fn store_f32(dst: &mut [f32; 4], v: RawF32x4) {
        // SAFETY: `dst` is a valid unique reference to 4 writable `f32`s and NEON is proven by `Neon`.
        unsafe { vst1q_f32(dst.as_mut_ptr(), v) }
    }

    #[inline(always)]
    pub fn add_f32(a: RawF32x4, b: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vaddq_f32(a, b) }
    }

    #[inline(always)]
    pub fn sub_f32(a: RawF32x4, b: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vsubq_f32(a, b) }
    }

    #[inline(always)]
    pub fn mul_f32(a: RawF32x4, b: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vmulq_f32(a, b) }
    }

    #[inline(always)]
    pub fn fma_f32(a: RawF32x4, b: RawF32x4, acc: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; ARM `vfmaq_f32(acc, a, b)`
        // computes `a * b + acc` without intermediate rounding.
        unsafe { vfmaq_f32(acc, a, b) }
    }

    #[inline(always)]
    pub fn min_f32(a: RawF32x4, b: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register `FMINNM` op.
        unsafe { simd_minimum_number_nsz(a, b) }
    }

    #[inline(always)]
    pub fn max_f32(a: RawF32x4, b: RawF32x4) -> RawF32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register `FMAXNM` op.
        unsafe { simd_maximum_number_nsz(a, b) }
    }

    #[inline(always)]
    pub fn cmpeq_f32(a: RawF32x4, b: RawF32x4) -> RawU32x4 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pure register op.
        unsafe { vceqq_f32(a, b) }
    }

    #[inline(always)]
    pub fn hadd_f32(v: RawF32x4) -> f32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; two pairwise `FADDP.4S`
        // reductions compute `(v[0] + v[1]) + (v[2] + v[3])`.
        unsafe {
            let p1 = vpaddq_f32(v, v);
            let p2 = vpaddq_f32(p1, p1);
            vgetq_lane_f32::<0>(p2)
        }
    }

    #[inline(always)]
    pub fn hmin_f32(v: RawF32x4) -> f32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pairwise `FMINNM`.
        unsafe {
            let pair = simd_minimum_number_nsz(vget_low_f32(v), vget_high_f32(v));
            vget_lane_f32::<0>(pair).min(vget_lane_f32::<1>(pair))
        }
    }

    #[inline(always)]
    pub fn hmax_f32(v: RawF32x4) -> f32 {
        // SAFETY: `Neon` capability guarantees NEON ISA support; pairwise `FMAXNM`.
        unsafe {
            let pair = simd_maximum_number_nsz(vget_low_f32(v), vget_high_f32(v));
            vget_lane_f32::<0>(pair).max(vget_lane_f32::<1>(pair))
        }
    }
}

// Non-NEON target stubs: `Neon::detect()` always returns `None` on these targets, so no `Neon`
// token can ever be constructed in safe code. Keeping the same 16-byte aligned representation
// allows user code referencing `bstd::cpu::{Neon, U8x16, I32x4, U32x4, F32x4}` to compile
// cleanly across all architectures without viral `#[cfg]` guards.
#[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
mod neon_core {
    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub struct RawU8x16([u8; 16]);

    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub struct RawI32x4([i32; 4]);

    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub struct RawU32x4([u32; 4]);

    #[repr(C, align(16))]
    #[derive(Clone, Copy)]
    pub struct RawF32x4([f32; 4]);

    const UNREACHABLE_MSG: &str = "bstd::cpu::Neon cannot be constructed on targets without NEON";

    pub fn splat_u8(_: u8) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn load_u8(_: &[u8; 16]) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn store_u8(_: &mut [u8; 16], _: RawU8x16) { unreachable!("{UNREACHABLE_MSG}") }
    pub fn add_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sub_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_add_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_sub_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn min_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn max_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn cmpeq_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn and_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn or_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn xor_u8(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn tbl16(_: RawU8x16, _: RawU8x16) -> RawU8x16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn movemask_u8(_: RawU8x16) -> u16 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hadd_u8(_: RawU8x16) -> u8 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmin_u8(_: RawU8x16) -> u8 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmax_u8(_: RawU8x16) -> u8 { unreachable!("{UNREACHABLE_MSG}") }

    pub fn splat_i32(_: i32) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn load_i32(_: &[i32; 4]) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn store_i32(_: &mut [i32; 4], _: RawI32x4) { unreachable!("{UNREACHABLE_MSG}") }
    pub fn add_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sub_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_add_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_sub_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn mul_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn min_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn max_i32(_: RawI32x4, _: RawI32x4) -> RawI32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn cmpeq_i32(_: RawI32x4, _: RawI32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn movemask_i32(_: RawI32x4) -> u8 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hadd_i32(_: RawI32x4) -> i32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmin_i32(_: RawI32x4) -> i32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmax_i32(_: RawI32x4) -> i32 { unreachable!("{UNREACHABLE_MSG}") }

    pub fn splat_u32(_: u32) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn load_u32(_: &[u32; 4]) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn store_u32(_: &mut [u32; 4], _: RawU32x4) { unreachable!("{UNREACHABLE_MSG}") }
    pub fn add_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sub_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_add_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sat_sub_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn mul_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn min_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn max_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn cmpeq_u32(_: RawU32x4, _: RawU32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn movemask_u32(_: RawU32x4) -> u8 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hadd_u32(_: RawU32x4) -> u32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmin_u32(_: RawU32x4) -> u32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmax_u32(_: RawU32x4) -> u32 { unreachable!("{UNREACHABLE_MSG}") }

    pub fn splat_f32(_: f32) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn load_f32(_: &[f32; 4]) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn store_f32(_: &mut [f32; 4], _: RawF32x4) { unreachable!("{UNREACHABLE_MSG}") }
    pub fn add_f32(_: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn sub_f32(_: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn mul_f32(_: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn fma_f32(_: RawF32x4, _: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn min_f32(_: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn max_f32(_: RawF32x4, _: RawF32x4) -> RawF32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn cmpeq_f32(_: RawF32x4, _: RawF32x4) -> RawU32x4 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hadd_f32(_: RawF32x4) -> f32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmin_f32(_: RawF32x4) -> f32 { unreachable!("{UNREACHABLE_MSG}") }
    pub fn hmax_f32(_: RawF32x4) -> f32 { unreachable!("{UNREACHABLE_MSG}") }
}

// =================================================================================================
// 100% Safe Zero-Cost NEON API (ready for explicit `Neon` and `using cpu: Neon`)
// =================================================================================================

impl Neon {
    // --- U8x16 loads, stores & splats ---

    /// Broadcasts `v` into all 16 lanes of a [`U8x16`].
    #[inline(always)]
    pub fn splat_u8x16(self, v: u8) -> U8x16 {
        U8x16(neon_core::splat_u8(v))
    }

    /// Unaligned load of 16 bytes into a [`U8x16`] register.
    #[inline(always)]
    pub fn load_u8x16(self, src: &[u8; 16]) -> U8x16 {
        U8x16(neon_core::load_u8(src))
    }

    /// 16-byte aligned load of 16 bytes into a [`U8x16`] register.
    #[inline(always)]
    pub fn load_u8x16_aligned(self, src: &Align16<[u8; 16]>) -> U8x16 {
        U8x16(neon_core::load_u8(&src.0))
    }

    /// Checked unaligned load of the first 16 bytes of `src`; returns `None` if `src.len() < 16`.
    #[inline(always)]
    pub fn load_u8x16_slice(self, src: &[u8]) -> Option<U8x16> {
        let arr: &[u8; 16] = src.get(..16)?.try_into().ok()?;
        Some(self.load_u8x16(arr))
    }

    /// Unaligned store of a [`U8x16`] register into 16 bytes.
    #[inline(always)]
    pub fn store_u8x16(self, dst: &mut [u8; 16], v: U8x16) {
        neon_core::store_u8(dst, v.0);
    }

    /// 16-byte aligned store of a [`U8x16`] register.
    #[inline(always)]
    pub fn store_u8x16_aligned(self, dst: &mut Align16<[u8; 16]>, v: U8x16) {
        neon_core::store_u8(&mut dst.0, v.0);
    }

    /// Checked unaligned store into the first 16 bytes of `dst`; returns `false` if `dst.len() < 16`.
    #[inline(always)]
    pub fn store_u8x16_slice(self, dst: &mut [u8], v: U8x16) -> bool {
        let Some(head) = dst.get_mut(..16) else {
            return false;
        };
        let Ok(arr) = <&mut [u8; 16]>::try_from(head) else {
            return false;
        };
        self.store_u8x16(arr, v);
        true
    }

    /// Extracts all 16 lanes of `v` into `[u8; 16]`.
    #[inline(always)]
    pub fn to_array_u8x16(self, v: U8x16) -> [u8; 16] {
        let mut out = [0u8; 16];
        self.store_u8x16(&mut out, v);
        out
    }

    // --- U8x16 register ops ---

    /// Lane-wise wrapping addition (`a + b`).
    #[inline(always)]
    pub fn add_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::add_u8(a.0, b.0))
    }

    /// Lane-wise wrapping subtraction (`a - b`).
    #[inline(always)]
    pub fn sub_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::sub_u8(a.0, b.0))
    }

    /// Lane-wise saturating unsigned addition (`vqaddq_u8`).
    #[inline(always)]
    pub fn sat_add_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::sat_add_u8(a.0, b.0))
    }

    /// Lane-wise saturating unsigned subtraction (`vqsubq_u8`).
    #[inline(always)]
    pub fn sat_sub_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::sat_sub_u8(a.0, b.0))
    }

    /// Lane-wise unsigned minimum (`vminq_u8`).
    #[inline(always)]
    pub fn min_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::min_u8(a.0, b.0))
    }

    /// Lane-wise unsigned maximum (`vmaxq_u8`).
    #[inline(always)]
    pub fn max_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::max_u8(a.0, b.0))
    }

    /// Lane-wise equality mask (`0xFF` where `a[i] == b[i]`, else `0x00`).
    #[inline(always)]
    pub fn cmpeq_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::cmpeq_u8(a.0, b.0))
    }

    /// Lane-wise bitwise AND (`a & b`).
    #[inline(always)]
    pub fn and_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::and_u8(a.0, b.0))
    }

    /// Lane-wise bitwise OR (`a | b`).
    #[inline(always)]
    pub fn or_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::or_u8(a.0, b.0))
    }

    /// Lane-wise bitwise XOR (`a ^ b`).
    #[inline(always)]
    pub fn xor_u8x16(self, a: U8x16, b: U8x16) -> U8x16 {
        U8x16(neon_core::xor_u8(a.0, b.0))
    }

    /// 16-byte register table lookup (`vqtbl1q_u8` / `TBL`): for each lane `i`, yields
    /// `table[indices[i]]` when `indices[i] < 16`, or `0` when `indices[i] >= 16`.
    ///
    /// This is the exact single-instruction SIMD primitive powering Teddy multi-pattern search,
    /// nibble classifiers, and vectorized lexers.
    #[inline(always)]
    pub fn tbl16(self, table: U8x16, indices: U8x16) -> U8x16 {
        U8x16(neon_core::tbl16(table.0, indices.0))
    }

    /// Extracts the most-significant bit (bit 7) of each of the 16 byte lanes into a `u16`
    /// bitmask (lane `i` -> bit `i`), matching x86 `pmovmskb` semantics.
    #[inline(always)]
    pub fn movemask_u8x16(self, v: U8x16) -> u16 {
        neon_core::movemask_u8(v.0)
    }

    /// Horizontal wrapping sum across all 16 byte lanes (`vaddvq_u8`).
    #[inline(always)]
    pub fn hadd_u8x16(self, v: U8x16) -> u8 {
        neon_core::hadd_u8(v.0)
    }

    /// Horizontal minimum across all 16 byte lanes (`vminvq_u8`).
    #[inline(always)]
    pub fn hmin_u8x16(self, v: U8x16) -> u8 {
        neon_core::hmin_u8(v.0)
    }

    /// Horizontal maximum across all 16 byte lanes (`vmaxvq_u8`).
    #[inline(always)]
    pub fn hmax_u8x16(self, v: U8x16) -> u8 {
        neon_core::hmax_u8(v.0)
    }

    // --- I32x4 loads, stores & register ops ---

    /// Broadcasts `v` into all 4 lanes of an [`I32x4`].
    #[inline(always)]
    pub fn splat_i32x4(self, v: i32) -> I32x4 {
        I32x4(neon_core::splat_i32(v))
    }

    /// Unaligned load of 4 `i32`s into an [`I32x4`] register.
    #[inline(always)]
    pub fn load_i32x4(self, src: &[i32; 4]) -> I32x4 {
        I32x4(neon_core::load_i32(src))
    }

    /// 16-byte aligned load of 4 `i32`s into an [`I32x4`] register.
    #[inline(always)]
    pub fn load_i32x4_aligned(self, src: &Align16<[i32; 4]>) -> I32x4 {
        I32x4(neon_core::load_i32(&src.0))
    }

    /// Checked load of the first 4 `i32`s of `src`; returns `None` if `src.len() < 4`.
    #[inline(always)]
    pub fn load_i32x4_slice(self, src: &[i32]) -> Option<I32x4> {
        let arr: &[i32; 4] = src.get(..4)?.try_into().ok()?;
        Some(self.load_i32x4(arr))
    }

    /// Unaligned store of an [`I32x4`] register into 4 `i32`s.
    #[inline(always)]
    pub fn store_i32x4(self, dst: &mut [i32; 4], v: I32x4) {
        neon_core::store_i32(dst, v.0);
    }

    /// 16-byte aligned store of an [`I32x4`] register.
    #[inline(always)]
    pub fn store_i32x4_aligned(self, dst: &mut Align16<[i32; 4]>, v: I32x4) {
        neon_core::store_i32(&mut dst.0, v.0);
    }

    /// Checked store into the first 4 `i32`s of `dst`; returns `false` if `dst.len() < 4`.
    #[inline(always)]
    pub fn store_i32x4_slice(self, dst: &mut [i32], v: I32x4) -> bool {
        let Some(head) = dst.get_mut(..4) else {
            return false;
        };
        let Ok(arr) = <&mut [i32; 4]>::try_from(head) else {
            return false;
        };
        self.store_i32x4(arr, v);
        true
    }

    /// Extracts all 4 lanes of `v` into `[i32; 4]`.
    #[inline(always)]
    pub fn to_array_i32x4(self, v: I32x4) -> [i32; 4] {
        let mut out = [0i32; 4];
        self.store_i32x4(&mut out, v);
        out
    }

    /// Lane-wise wrapping addition (`a + b`).
    #[inline(always)]
    pub fn add_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::add_i32(a.0, b.0))
    }

    /// Lane-wise wrapping subtraction (`a - b`).
    #[inline(always)]
    pub fn sub_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::sub_i32(a.0, b.0))
    }

    /// Lane-wise saturating signed addition (`vqaddq_s32`).
    #[inline(always)]
    pub fn sat_add_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::sat_add_i32(a.0, b.0))
    }

    /// Lane-wise saturating signed subtraction (`vqsubq_s32`).
    #[inline(always)]
    pub fn sat_sub_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::sat_sub_i32(a.0, b.0))
    }

    /// Lane-wise wrapping multiplication (`a * b`).
    #[inline(always)]
    pub fn mul_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::mul_i32(a.0, b.0))
    }

    /// Lane-wise signed minimum (`vminq_s32`).
    #[inline(always)]
    pub fn min_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::min_i32(a.0, b.0))
    }

    /// Lane-wise signed maximum (`vmaxq_s32`).
    #[inline(always)]
    pub fn max_i32x4(self, a: I32x4, b: I32x4) -> I32x4 {
        I32x4(neon_core::max_i32(a.0, b.0))
    }

    /// Lane-wise equality mask (`0xFFFF_FFFF` where `a[i] == b[i]`, else `0`).
    #[inline(always)]
    pub fn cmpeq_i32x4(self, a: I32x4, b: I32x4) -> U32x4 {
        U32x4(neon_core::cmpeq_i32(a.0, b.0))
    }

    /// Extracts the sign bit (bit 31) of each of the 4 `i32` lanes into bits `0..4` of a `u8`.
    #[inline(always)]
    pub fn movemask_i32x4(self, v: I32x4) -> u8 {
        neon_core::movemask_i32(v.0)
    }

    /// Horizontal wrapping sum across all 4 `i32` lanes (`vaddvq_s32`).
    #[inline(always)]
    pub fn hadd_i32x4(self, v: I32x4) -> i32 {
        neon_core::hadd_i32(v.0)
    }

    /// Horizontal signed minimum across all 4 `i32` lanes (`vminvq_s32`).
    #[inline(always)]
    pub fn hmin_i32x4(self, v: I32x4) -> i32 {
        neon_core::hmin_i32(v.0)
    }

    /// Horizontal signed maximum across all 4 `i32` lanes (`vmaxvq_s32`).
    #[inline(always)]
    pub fn hmax_i32x4(self, v: I32x4) -> i32 {
        neon_core::hmax_i32(v.0)
    }

    /// Wrapping 4-lane `i32` dot product: `sum_i (a[i] * b[i])`.
    #[inline(always)]
    pub fn dot_i32x4(self, a: I32x4, b: I32x4) -> i32 {
        self.hadd_i32x4(self.mul_i32x4(a, b))
    }

    // --- U32x4 loads, stores & register ops ---

    /// Broadcasts `v` into all 4 lanes of a [`U32x4`].
    #[inline(always)]
    pub fn splat_u32x4(self, v: u32) -> U32x4 {
        U32x4(neon_core::splat_u32(v))
    }

    /// Unaligned load of 4 `u32`s into a [`U32x4`] register.
    #[inline(always)]
    pub fn load_u32x4(self, src: &[u32; 4]) -> U32x4 {
        U32x4(neon_core::load_u32(src))
    }

    /// 16-byte aligned load of 4 `u32`s into a [`U32x4`] register.
    #[inline(always)]
    pub fn load_u32x4_aligned(self, src: &Align16<[u32; 4]>) -> U32x4 {
        U32x4(neon_core::load_u32(&src.0))
    }

    /// Checked load of the first 4 `u32`s of `src`; returns `None` if `src.len() < 4`.
    #[inline(always)]
    pub fn load_u32x4_slice(self, src: &[u32]) -> Option<U32x4> {
        let arr: &[u32; 4] = src.get(..4)?.try_into().ok()?;
        Some(self.load_u32x4(arr))
    }

    /// Unaligned store of a [`U32x4`] register into 4 `u32`s.
    #[inline(always)]
    pub fn store_u32x4(self, dst: &mut [u32; 4], v: U32x4) {
        neon_core::store_u32(dst, v.0);
    }

    /// 16-byte aligned store of a [`U32x4`] register.
    #[inline(always)]
    pub fn store_u32x4_aligned(self, dst: &mut Align16<[u32; 4]>, v: U32x4) {
        neon_core::store_u32(&mut dst.0, v.0);
    }

    /// Checked store into the first 4 `u32`s of `dst`; returns `false` if `dst.len() < 4`.
    #[inline(always)]
    pub fn store_u32x4_slice(self, dst: &mut [u32], v: U32x4) -> bool {
        let Some(head) = dst.get_mut(..4) else {
            return false;
        };
        let Ok(arr) = <&mut [u32; 4]>::try_from(head) else {
            return false;
        };
        self.store_u32x4(arr, v);
        true
    }

    /// Extracts all 4 lanes of `v` into `[u32; 4]`.
    #[inline(always)]
    pub fn to_array_u32x4(self, v: U32x4) -> [u32; 4] {
        let mut out = [0u32; 4];
        self.store_u32x4(&mut out, v);
        out
    }

    /// Lane-wise wrapping unsigned addition (`a + b`).
    #[inline(always)]
    pub fn add_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::add_u32(a.0, b.0))
    }

    /// Lane-wise wrapping unsigned subtraction (`a - b`).
    #[inline(always)]
    pub fn sub_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::sub_u32(a.0, b.0))
    }

    /// Lane-wise saturating unsigned addition (`vqaddq_u32`).
    #[inline(always)]
    pub fn sat_add_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::sat_add_u32(a.0, b.0))
    }

    /// Lane-wise saturating unsigned subtraction (`vqsubq_u32`).
    #[inline(always)]
    pub fn sat_sub_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::sat_sub_u32(a.0, b.0))
    }

    /// Lane-wise wrapping unsigned multiplication (`a * b`).
    #[inline(always)]
    pub fn mul_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::mul_u32(a.0, b.0))
    }

    /// Lane-wise unsigned minimum (`vminq_u32`).
    #[inline(always)]
    pub fn min_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::min_u32(a.0, b.0))
    }

    /// Lane-wise unsigned maximum (`vmaxq_u32`).
    #[inline(always)]
    pub fn max_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::max_u32(a.0, b.0))
    }

    /// Lane-wise equality mask (`0xFFFF_FFFF` where `a[i] == b[i]`, else `0`).
    #[inline(always)]
    pub fn cmpeq_u32x4(self, a: U32x4, b: U32x4) -> U32x4 {
        U32x4(neon_core::cmpeq_u32(a.0, b.0))
    }

    /// Extracts bit 31 of each of the 4 `u32` lanes into bits `0..4` of a `u8`
    /// (pairs directly with [`Self::cmpeq_i32x4`], [`Self::cmpeq_u32x4`], and [`Self::cmpeq_f32x4`]).
    #[inline(always)]
    pub fn movemask_u32x4(self, v: U32x4) -> u8 {
        neon_core::movemask_u32(v.0)
    }

    /// Horizontal wrapping sum across all 4 `u32` lanes (`vaddvq_u32`).
    #[inline(always)]
    pub fn hadd_u32(self, v: U32x4) -> u32 {
        neon_core::hadd_u32(v.0)
    }

    /// Horizontal unsigned minimum across all 4 `u32` lanes (`vminvq_u32`).
    #[inline(always)]
    pub fn hmin_u32(self, v: U32x4) -> u32 {
        neon_core::hmin_u32(v.0)
    }

    /// Horizontal unsigned maximum across all 4 `u32` lanes (`vmaxvq_u32`).
    #[inline(always)]
    pub fn hmax_u32(self, v: U32x4) -> u32 {
        neon_core::hmax_u32(v.0)
    }

    // --- F32x4 loads, stores & register ops ---

    /// Broadcasts `v` into all 4 lanes of an [`F32x4`].
    #[inline(always)]
    pub fn splat_f32x4(self, v: f32) -> F32x4 {
        F32x4(neon_core::splat_f32(v))
    }

    /// Unaligned load of 4 `f32`s into an [`F32x4`] register.
    #[inline(always)]
    pub fn load_f32x4(self, src: &[f32; 4]) -> F32x4 {
        F32x4(neon_core::load_f32(src))
    }

    /// 16-byte aligned load of 4 `f32`s into an [`F32x4`] register.
    #[inline(always)]
    pub fn load_f32x4_aligned(self, src: &Align16<[f32; 4]>) -> F32x4 {
        F32x4(neon_core::load_f32(&src.0))
    }

    /// Checked load of the first 4 `f32`s of `src`; returns `None` if `src.len() < 4`.
    #[inline(always)]
    pub fn load_f32x4_slice(self, src: &[f32]) -> Option<F32x4> {
        let arr: &[f32; 4] = src.get(..4)?.try_into().ok()?;
        Some(self.load_f32x4(arr))
    }

    /// Unaligned store of an [`F32x4`] register into 4 `f32`s.
    #[inline(always)]
    pub fn store_f32x4(self, dst: &mut [f32; 4], v: F32x4) {
        neon_core::store_f32(dst, v.0);
    }

    /// 16-byte aligned store of an [`F32x4`] register.
    #[inline(always)]
    pub fn store_f32x4_aligned(self, dst: &mut Align16<[f32; 4]>, v: F32x4) {
        neon_core::store_f32(&mut dst.0, v.0);
    }

    /// Checked store into the first 4 `f32`s of `dst`; returns `false` if `dst.len() < 4`.
    #[inline(always)]
    pub fn store_f32x4_slice(self, dst: &mut [f32], v: F32x4) -> bool {
        let Some(head) = dst.get_mut(..4) else {
            return false;
        };
        let Ok(arr) = <&mut [f32; 4]>::try_from(head) else {
            return false;
        };
        self.store_f32x4(arr, v);
        true
    }

    /// Extracts all 4 lanes of `v` into `[f32; 4]`.
    #[inline(always)]
    pub fn to_array_f32x4(self, v: F32x4) -> [f32; 4] {
        let mut out = [0.0f32; 4];
        self.store_f32x4(&mut out, v);
        out
    }

    /// Lane-wise IEEE 754 `f32` addition (`a + b`).
    #[inline(always)]
    pub fn add_f32x4(self, a: F32x4, b: F32x4) -> F32x4 {
        F32x4(neon_core::add_f32(a.0, b.0))
    }

    /// Lane-wise IEEE 754 `f32` subtraction (`a - b`).
    #[inline(always)]
    pub fn sub_f32x4(self, a: F32x4, b: F32x4) -> F32x4 {
        F32x4(neon_core::sub_f32(a.0, b.0))
    }

    /// Lane-wise IEEE 754 `f32` multiplication (`a * b`).
    #[inline(always)]
    pub fn mul_f32x4(self, a: F32x4, b: F32x4) -> F32x4 {
        F32x4(neon_core::mul_f32(a.0, b.0))
    }

    /// Lane-wise fused multiply-add: `a * b + acc` without intermediate rounding (`vfmaq_f32`).
    #[inline(always)]
    pub fn fma_f32x4(self, a: F32x4, b: F32x4, acc: F32x4) -> F32x4 {
        F32x4(neon_core::fma_f32(a.0, b.0, acc.0))
    }

    /// Lane-wise IEEE 754 `minNum` (`vminnmq_f32`, matching `f32::min`).
    #[inline(always)]
    pub fn min_f32x4(self, a: F32x4, b: F32x4) -> F32x4 {
        F32x4(neon_core::min_f32(a.0, b.0))
    }

    /// Lane-wise IEEE 754 `maxNum` (`vmaxnmq_f32`, matching `f32::max`).
    #[inline(always)]
    pub fn max_f32x4(self, a: F32x4, b: F32x4) -> F32x4 {
        F32x4(neon_core::max_f32(a.0, b.0))
    }

    /// Lane-wise equality mask (`0xFFFF_FFFF` where `a[i] == b[i]`, else `0`).
    #[inline(always)]
    pub fn cmpeq_f32x4(self, a: F32x4, b: F32x4) -> U32x4 {
        U32x4(neon_core::cmpeq_f32(a.0, b.0))
    }

    /// Pairwise horizontal sum across all 4 `f32` lanes: `(v[0] + v[1]) + (v[2] + v[3])`.
    #[inline(always)]
    pub fn hadd_f32(self, v: F32x4) -> f32 {
        neon_core::hadd_f32(v.0)
    }

    /// Horizontal IEEE `minNum` across all 4 `f32` lanes: `v[0].min(v[2]).min(v[1].min(v[3]))`.
    #[inline(always)]
    pub fn hmin_f32(self, v: F32x4) -> f32 {
        neon_core::hmin_f32(v.0)
    }

    /// Horizontal IEEE `maxNum` across all 4 `f32` lanes: `v[0].max(v[2]).max(v[1].max(v[3]))`.
    #[inline(always)]
    pub fn hmax_f32(self, v: F32x4) -> f32 {
        neon_core::hmax_f32(v.0)
    }

    /// 4-lane `f32` dot product: `(a[0]*b[0] + a[1]*b[1]) + (a[2]*b[2] + a[3]*b[3])`.
    #[inline(always)]
    pub fn dot_f32x4(self, a: F32x4, b: F32x4) -> f32 {
        self.hadd_f32(self.mul_f32x4(a, b))
    }
}

// =================================================================================================
// 100% Safe User-Code Unit & `blaze-sim` Property Tests (`#![forbid(unsafe_code)]`)
// =================================================================================================

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use core::mem::{align_of, size_of};

    use blaze_sim::{Config, Tape};

    use super::{Align16, F32x4, I32x4, Neon, U8x16, U32x4};

    fn draw_u8x16(tape: &Tape, label: &'static str) -> [u8; 16] {
        let mut out = [0u8; 16];
        for lane in &mut out {
            *lane = tape.int_in(0..=255, label) as u8;
        }
        out
    }

    fn draw_i32x4(tape: &Tape, label: &'static str) -> [i32; 4] {
        let mut out = [0i32; 4];
        for lane in &mut out {
            let mode = tape.below(6, label);
            *lane = match mode {
                0 => i32::MIN,
                1 => i32::MAX,
                2 => 0,
                3 => -1,
                4 => tape.int_in(-10_000..=10_000, label) as i32,
                _ => tape.next_u64(label) as i32,
            };
        }
        out
    }

    fn draw_u32x4(tape: &Tape, label: &'static str) -> [u32; 4] {
        let mut out = [0u32; 4];
        for lane in &mut out {
            let mode = tape.below(5, label);
            *lane = match mode {
                0 => 0,
                1 => u32::MAX,
                2 => 1,
                3 => tape.int_in(0..=100_000, label) as u32,
                _ => tape.next_u64(label) as u32,
            };
        }
        out
    }

    fn draw_finite_f32x4(tape: &Tape, label: &'static str) -> [f32; 4] {
        let mut out = [0.0f32; 4];
        for lane in &mut out {
            // Bounded exact-ish rational values covering negatives, zeros, sub-units, and magnitudes.
            let num = tape.int_in(-2048..=2048, label) as f32;
            let shift = tape.below(5, label) as i32;
            let scale = match shift {
                0 => 1.0f32,
                1 => 0.5,
                2 => 0.125,
                3 => 0.0625,
                _ => 4.0,
            };
            *lane = num * scale;
        }
        out
    }

    fn assert_f32_eq_bits(lhs: f32, rhs: f32) {
        if lhs.is_nan() && rhs.is_nan() {
            return;
        }
        // Treat +0.0 and -0.0 as equal numerically, otherwise require exact IEEE bit equality.
        if lhs == 0.0 && rhs == 0.0 {
            return;
        }
        assert_eq!(lhs.to_bits(), rhs.to_bits(), "f32 mismatch: lhs={lhs} rhs={rhs}");
    }

    #[test]
    fn neon_capability_layout_and_detection() {
        assert_eq!(size_of::<Neon>(), 0);
        assert_eq!(size_of::<U8x16>(), 16);
        assert_eq!(align_of::<U8x16>(), 16);
        assert_eq!(size_of::<I32x4>(), 16);
        assert_eq!(align_of::<I32x4>(), 16);
        assert_eq!(size_of::<U32x4>(), 16);
        assert_eq!(align_of::<U32x4>(), 16);
        assert_eq!(size_of::<F32x4>(), 16);
        assert_eq!(align_of::<F32x4>(), 16);
        assert_eq!(align_of::<Align16<[u8; 16]>>(), 16);

        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        {
            assert!(Neon::is_supported());
            assert!(Neon::detect().is_some());
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
        {
            assert!(!Neon::is_supported());
            assert!(Neon::detect().is_none());
        }
    }

    #[test]
    fn neon_aligned_unaligned_and_slice_loads_stores() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        // Short slices MUST be cleanly rejected without panicking.
        assert!(neon.load_u8x16_slice(&[1, 2, 3]).is_none());
        assert!(neon.load_i32x4_slice(&[1, 2, 3]).is_none());
        assert!(neon.load_u32x4_slice(&[1, 2]).is_none());
        assert!(neon.load_f32x4_slice(&[1.0]).is_none());

        let mut short_u8 = [0u8; 15];
        assert!(!neon.store_u8x16_slice(&mut short_u8, neon.splat_u8x16(7)));
        let mut short_i32 = [0i32; 3];
        assert!(!neon.store_i32x4_slice(&mut short_i32, neon.splat_i32x4(7)));
        let mut short_u32 = [0u32; 3];
        assert!(!neon.store_u32x4_slice(&mut short_u32, neon.splat_u32x4(7)));
        let mut short_f32 = [0.0f32; 3];
        assert!(!neon.store_f32x4_slice(&mut short_f32, neon.splat_f32x4(7.0)));

        // Unaligned byte buffer offset by 1..3 bytes + aligned `Align16` round trips.
        let raw_bytes: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(13).wrapping_add(5));
        let v_unaligned = neon.load_u8x16_slice(&raw_bytes[3..]).expect("17 bytes >= 16");
        let mut aligned_u8 = Align16([0u8; 16]);
        neon.store_u8x16_aligned(&mut aligned_u8, v_unaligned);
        assert_eq!(aligned_u8.0, raw_bytes[3..19]);
        let v_reloaded = neon.load_u8x16_aligned(&aligned_u8);
        assert_eq!(neon.to_array_u8x16(v_reloaded), raw_bytes[3..19]);

        let mut dst_slice = [0u8; 20];
        assert!(neon.store_u8x16_slice(&mut dst_slice[1..], v_reloaded));
        assert_eq!(&dst_slice[1..17], &raw_bytes[3..19]);

        // Aligned i32x4, u32x4, f32x4 round trips.
        let src_i32 = Align16([-9, 42, i32::MIN, i32::MAX]);
        let mut dst_i32 = Align16([0i32; 4]);
        neon.store_i32x4_aligned(&mut dst_i32, neon.load_i32x4_aligned(&src_i32));
        assert_eq!(dst_i32, src_i32);

        let src_u32 = Align16([0, 7, 999_999, u32::MAX]);
        let mut dst_u32 = Align16([0u32; 4]);
        neon.store_u32x4_aligned(&mut dst_u32, neon.load_u32x4_aligned(&src_u32));
        assert_eq!(dst_u32, src_u32);

        let src_f32 = Align16([-3.5, 0.25, 128.0, -0.125]);
        let mut dst_f32 = Align16([0.0f32; 4]);
        neon.store_f32x4_aligned(&mut dst_f32, neon.load_f32x4_aligned(&src_f32));
        assert_eq!(dst_f32.0, src_f32.0);
    }

    #[test]
    fn neon_teddy_tbl16_and_movemask_nibble_classifier() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        // Classic Teddy / lexer low-nibble classification using `tbl16` + `cmpeq` + `movemask`:
        // Classify ASCII whitespace/digits in 16 bytes with zero `unsafe`.
        let lut_arr: [u8; 16] = [
            0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80,
            0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80,
        ];
        // Indices include in-range (0..16) and out-of-range (>= 16, which MUST yield 0).
        let idx_arr: [u8; 16] = [0, 7, 15, 16, 255, 6, 14, 17, 7, 8, 15, 200, 3, 7, 128, 15];
        let lut = neon.load_u8x16(&lut_arr);
        let idx = neon.load_u8x16(&idx_arr);
        let looked = neon.tbl16(lut, idx);

        let expected: [u8; 16] = core::array::from_fn(|i| {
            let k = idx_arr[i] as usize;
            if k < 16 { lut_arr[k] } else { 0 }
        });
        assert_eq!(neon.to_array_u8x16(looked), expected);

        // `movemask_u8x16` extracts bit 7 of each lane: lanes 1 (0x80), 2 (0x80), 8 (0x80),
        // 10 (0x80), 13 (0x80), 15 (0x80).
        let mask = neon.movemask_u8x16(looked);
        assert_eq!(mask, (1 << 1) | (1 << 2) | (1 << 8) | (1 << 10) | (1 << 13) | (1 << 15));

        // Compare against `0x80` and verify identical bitmask.
        let eq_mask = neon.movemask_u8x16(neon.cmpeq_u8x16(looked, neon.splat_u8x16(0x80)));
        assert_eq!(eq_mask, mask);
    }

    /// `blaze-sim` property test: every safe `U8x16` NEON operation matches exact scalar reference
    /// across 256 randomized vectors.
    #[test]
    fn neon_u8x16_matches_scalar_oracle_256_cases() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        blaze_sim::check(Config::cases(256), |tape| {
            let a = draw_u8x16(tape, "a");
            let b = draw_u8x16(tape, "b");
            let va = neon.load_u8x16(&a);
            let vb = neon.load_u8x16(&b);

            let exp_add: [u8; 16] = core::array::from_fn(|i| a[i].wrapping_add(b[i]));
            let exp_sub: [u8; 16] = core::array::from_fn(|i| a[i].wrapping_sub(b[i]));
            let exp_sat_add: [u8; 16] = core::array::from_fn(|i| a[i].saturating_add(b[i]));
            let exp_sat_sub: [u8; 16] = core::array::from_fn(|i| a[i].saturating_sub(b[i]));
            let exp_min: [u8; 16] = core::array::from_fn(|i| a[i].min(b[i]));
            let exp_max: [u8; 16] = core::array::from_fn(|i| a[i].max(b[i]));
            let exp_eq: [u8; 16] = core::array::from_fn(|i| if a[i] == b[i] { 0xFF } else { 0x00 });
            let exp_and: [u8; 16] = core::array::from_fn(|i| a[i] & b[i]);
            let exp_or: [u8; 16] = core::array::from_fn(|i| a[i] | b[i]);
            let exp_xor: [u8; 16] = core::array::from_fn(|i| a[i] ^ b[i]);
            let exp_tbl: [u8; 16] = core::array::from_fn(|i| {
                let k = b[i] as usize;
                if k < 16 { a[k] } else { 0 }
            });
            let mut exp_movemask = 0u16;
            for (i, &byte) in a.iter().enumerate() {
                if (byte & 0x80) != 0 {
                    exp_movemask |= 1u16 << i;
                }
            }
            let exp_hadd = a.iter().copied().fold(0u8, u8::wrapping_add);
            let exp_hmin = a.iter().copied().min().unwrap_or(0);
            let exp_hmax = a.iter().copied().max().unwrap_or(0);

            assert_eq!(neon.to_array_u8x16(neon.add_u8x16(va, vb)), exp_add);
            assert_eq!(neon.to_array_u8x16(neon.sub_u8x16(va, vb)), exp_sub);
            assert_eq!(neon.to_array_u8x16(neon.sat_add_u8x16(va, vb)), exp_sat_add);
            assert_eq!(neon.to_array_u8x16(neon.sat_sub_u8x16(va, vb)), exp_sat_sub);
            assert_eq!(neon.to_array_u8x16(neon.min_u8x16(va, vb)), exp_min);
            assert_eq!(neon.to_array_u8x16(neon.max_u8x16(va, vb)), exp_max);
            assert_eq!(neon.to_array_u8x16(neon.cmpeq_u8x16(va, vb)), exp_eq);
            assert_eq!(neon.to_array_u8x16(neon.and_u8x16(va, vb)), exp_and);
            assert_eq!(neon.to_array_u8x16(neon.or_u8x16(va, vb)), exp_or);
            assert_eq!(neon.to_array_u8x16(neon.xor_u8x16(va, vb)), exp_xor);
            assert_eq!(neon.to_array_u8x16(neon.tbl16(va, vb)), exp_tbl);
            assert_eq!(neon.movemask_u8x16(va), exp_movemask);
            assert_eq!(neon.hadd_u8x16(va), exp_hadd);
            assert_eq!(neon.hmin_u8x16(va), exp_hmin);
            assert_eq!(neon.hmax_u8x16(va), exp_hmax);
        });
    }

    /// `blaze-sim` property test: every safe `I32x4` & `U32x4` NEON operation matches exact scalar
    /// reference across 256 randomized vectors.
    #[test]
    fn neon_i32x4_and_u32x4_match_scalar_oracle_256_cases() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        blaze_sim::check(Config::cases(256), |tape| {
            let a = draw_i32x4(tape, "ia");
            let b = draw_i32x4(tape, "ib");
            let va = neon.load_i32x4(&a);
            let vb = neon.load_i32x4(&b);

            let exp_add: [i32; 4] = core::array::from_fn(|i| a[i].wrapping_add(b[i]));
            let exp_sub: [i32; 4] = core::array::from_fn(|i| a[i].wrapping_sub(b[i]));
            let exp_sat_add: [i32; 4] = core::array::from_fn(|i| a[i].saturating_add(b[i]));
            let exp_sat_sub: [i32; 4] = core::array::from_fn(|i| a[i].saturating_sub(b[i]));
            let exp_mul: [i32; 4] = core::array::from_fn(|i| a[i].wrapping_mul(b[i]));
            let exp_min: [i32; 4] = core::array::from_fn(|i| a[i].min(b[i]));
            let exp_max: [i32; 4] = core::array::from_fn(|i| a[i].max(b[i]));
            let exp_eq: [u32; 4] = core::array::from_fn(|i| if a[i] == b[i] { u32::MAX } else { 0 });
            let mut exp_mm = 0u8;
            let mut exp_eq_mm = 0u8;
            for i in 0..4 {
                if a[i] < 0 {
                    exp_mm |= 1u8 << i;
                }
                if a[i] == b[i] {
                    exp_eq_mm |= 1u8 << i;
                }
            }
            let exp_hadd = a.iter().copied().fold(0i32, i32::wrapping_add);
            let exp_hmin = a.iter().copied().min().unwrap_or(0);
            let exp_hmax = a.iter().copied().max().unwrap_or(0);
            let exp_dot = (0..4).fold(0i32, |acc, i| acc.wrapping_add(a[i].wrapping_mul(b[i])));

            assert_eq!(neon.to_array_i32x4(neon.add_i32x4(va, vb)), exp_add);
            assert_eq!(neon.to_array_i32x4(neon.sub_i32x4(va, vb)), exp_sub);
            assert_eq!(neon.to_array_i32x4(neon.sat_add_i32x4(va, vb)), exp_sat_add);
            assert_eq!(neon.to_array_i32x4(neon.sat_sub_i32x4(va, vb)), exp_sat_sub);
            assert_eq!(neon.to_array_i32x4(neon.mul_i32x4(va, vb)), exp_mul);
            assert_eq!(neon.to_array_i32x4(neon.min_i32x4(va, vb)), exp_min);
            assert_eq!(neon.to_array_i32x4(neon.max_i32x4(va, vb)), exp_max);
            let eq_vec = neon.cmpeq_i32x4(va, vb);
            assert_eq!(neon.to_array_u32x4(eq_vec), exp_eq);
            assert_eq!(neon.movemask_i32x4(va), exp_mm);
            assert_eq!(neon.movemask_u32x4(eq_vec), exp_eq_mm);
            assert_eq!(neon.hadd_i32x4(va), exp_hadd);
            assert_eq!(neon.hmin_i32x4(va), exp_hmin);
            assert_eq!(neon.hmax_i32x4(va), exp_hmax);
            assert_eq!(neon.dot_i32x4(va, vb), exp_dot);

            // U32x4 ops
            let ua = draw_u32x4(tape, "ua");
            let ub = draw_u32x4(tape, "ub");
            let vua = neon.load_u32x4(&ua);
            let vub = neon.load_u32x4(&ub);

            let exp_uadd: [u32; 4] = core::array::from_fn(|i| ua[i].wrapping_add(ub[i]));
            let exp_usub: [u32; 4] = core::array::from_fn(|i| ua[i].wrapping_sub(ub[i]));
            let exp_usat_add: [u32; 4] = core::array::from_fn(|i| ua[i].saturating_add(ub[i]));
            let exp_usat_sub: [u32; 4] = core::array::from_fn(|i| ua[i].saturating_sub(ub[i]));
            let exp_umul: [u32; 4] = core::array::from_fn(|i| ua[i].wrapping_mul(ub[i]));
            let exp_umin: [u32; 4] = core::array::from_fn(|i| ua[i].min(ub[i]));
            let exp_umax: [u32; 4] = core::array::from_fn(|i| ua[i].max(ub[i]));
            let exp_ueq: [u32; 4] = core::array::from_fn(|i| if ua[i] == ub[i] { u32::MAX } else { 0 });
            let exp_uhadd = ua.iter().copied().fold(0u32, u32::wrapping_add);
            let exp_uhmin = ua.iter().copied().min().unwrap_or(0);
            let exp_uhmax = ua.iter().copied().max().unwrap_or(0);

            assert_eq!(neon.to_array_u32x4(neon.add_u32x4(vua, vub)), exp_uadd);
            assert_eq!(neon.to_array_u32x4(neon.sub_u32x4(vua, vub)), exp_usub);
            assert_eq!(neon.to_array_u32x4(neon.sat_add_u32x4(vua, vub)), exp_usat_add);
            assert_eq!(neon.to_array_u32x4(neon.sat_sub_u32x4(vua, vub)), exp_usat_sub);
            assert_eq!(neon.to_array_u32x4(neon.mul_u32x4(vua, vub)), exp_umul);
            assert_eq!(neon.to_array_u32x4(neon.min_u32x4(vua, vub)), exp_umin);
            assert_eq!(neon.to_array_u32x4(neon.max_u32x4(vua, vub)), exp_umax);
            assert_eq!(neon.to_array_u32x4(neon.cmpeq_u32x4(vua, vub)), exp_ueq);
            assert_eq!(neon.hadd_u32(vua), exp_uhadd);
            assert_eq!(neon.hmin_u32(vua), exp_uhmin);
            assert_eq!(neon.hmax_u32(vua), exp_uhmax);
        });
    }

    /// `blaze-sim` property test: every safe `F32x4` NEON operation (`add`, `sub`, `mul`, `fma`,
    /// `min`, `max`, `cmpeq`, `hadd_f32`, `hmin_f32`, `hmax_f32`, `dot_f32x4`) matches exact
    /// scalar reference across 256 randomized vectors.
    #[test]
    fn neon_f32x4_matches_scalar_oracle_256_cases() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        blaze_sim::check(Config::cases(256), |tape| {
            let a = draw_finite_f32x4(tape, "fa");
            let b = draw_finite_f32x4(tape, "fb");
            let c = draw_finite_f32x4(tape, "fc");
            let va = neon.load_f32x4(&a);
            let vb = neon.load_f32x4(&b);
            let vc = neon.load_f32x4(&c);

            let got_add = neon.to_array_f32x4(neon.add_f32x4(va, vb));
            let got_sub = neon.to_array_f32x4(neon.sub_f32x4(va, vb));
            let got_mul = neon.to_array_f32x4(neon.mul_f32x4(va, vb));
            let got_fma = neon.to_array_f32x4(neon.fma_f32x4(va, vb, vc));
            let got_min = neon.to_array_f32x4(neon.min_f32x4(va, vb));
            let got_max = neon.to_array_f32x4(neon.max_f32x4(va, vb));
            let got_eq = neon.to_array_u32x4(neon.cmpeq_f32x4(va, vb));

            for i in 0..4 {
                assert_f32_eq_bits(got_add[i], a[i] + b[i]);
                assert_f32_eq_bits(got_sub[i], a[i] - b[i]);
                assert_f32_eq_bits(got_mul[i], a[i] * b[i]);
                assert_f32_eq_bits(got_fma[i], a[i].mul_add(b[i], c[i]));
                assert_f32_eq_bits(got_min[i], a[i].min(b[i]));
                assert_f32_eq_bits(got_max[i], a[i].max(b[i]));
                assert_eq!(got_eq[i], if a[i] == b[i] { u32::MAX } else { 0 });
            }

            let exp_hadd = (a[0] + a[1]) + (a[2] + a[3]);
            let exp_hmin = a[0].min(a[2]).min(a[1].min(a[3]));
            let exp_hmax = a[0].max(a[2]).max(a[1].max(a[3]));
            let exp_dot = (a[0] * b[0] + a[1] * b[1]) + (a[2] * b[2] + a[3] * b[3]);

            assert_f32_eq_bits(neon.hadd_f32(va), exp_hadd);
            assert_f32_eq_bits(neon.hmin_f32(va), exp_hmin);
            assert_f32_eq_bits(neon.hmax_f32(va), exp_hmax);
            assert_f32_eq_bits(neon.dot_f32x4(va, vb), exp_dot);
        });
    }

    #[test]
    fn neon_f32x4_special_values_nan_inf_signed_zero() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        let a = [f32::NAN, -0.0, f32::INFINITY, f32::NEG_INFINITY];
        let b = [5.0, 0.0, 1.0, -1.0];
        let va = neon.load_f32x4(&a);
        let vb = neon.load_f32x4(&b);

        // `minNum`/`maxNum`: NaN paired with a finite number returns the finite number (like `f32::min`/`max`).
        let mins = neon.to_array_f32x4(neon.min_f32x4(va, vb));
        let maxs = neon.to_array_f32x4(neon.max_f32x4(va, vb));
        assert_eq!(mins[0], 5.0);
        assert_eq!(maxs[0], 5.0);
        assert_eq!(mins[2], 1.0);
        assert_eq!(maxs[2], f32::INFINITY);
        assert_eq!(mins[3], f32::NEG_INFINITY);
        assert_eq!(maxs[3], -1.0);

        // `cmpeq_f32x4`: `NaN == 5.0` is false (0), `-0.0 == +0.0` is true (0xFFFF_FFFF).
        let eq = neon.to_array_u32x4(neon.cmpeq_f32x4(va, vb));
        assert_eq!(eq, [0, u32::MAX, 0, 0]);
        assert_eq!(neon.movemask_u32x4(neon.cmpeq_f32x4(va, vb)), 0b0010);
    }

    #[test]
    fn neon_works_with_bstd_context_bundle_and_bstd_ghost() {
        let Some(neon) = Neon::detect() else {
            return;
        };

        // Demonstrates capability threading through `bstd::context::HasContext<Neon>` (zero-TLS
        // portable `using cpu: Neon` bridge) with `#![forbid(unsafe_code)]`.
        fn dot_with_cx<C: crate::context::HasContext<Neon, S>, S>(
            cx: &C,
            a: &[f32; 4],
            b: &[f32; 4],
        ) -> f32 {
            let cpu = *cx.get_context();
            cpu.dot_f32x4(cpu.load_f32x4(a), cpu.load_f32x4(b))
        }

        let bundle = crate::context::CxBundle::new(neon);
        let result = dot_with_cx(&bundle, &[1.0, 2.0, 3.0, 4.0], &[5.0, 6.0, 7.0, 8.0]);
        assert_eq!(result, 70.0);

        // Verify `bstd::ghost` re-export works seamlessly alongside `bstd::cpu::Neon` in safe code.
        crate::ghost::GhostToken::new(|mut tok| {
            let n0 = crate::ghost::GhostCell::new([1.0f32, 2.0, 3.0, 4.0]);
            let n1 = crate::ghost::GhostCell::new([5.0f32, 6.0, 7.0, 8.0]);
            let Some([v0, v1]) = crate::ghost::GhostCell::borrow_mut_disjoint([&n0, &n1], &mut tok) else {
                panic!("distinct GhostCell nodes must borrow disjointly");
            };
            let sum = neon.add_f32x4(neon.load_f32x4(v0), neon.load_f32x4(v1));
            neon.store_f32x4(v0, sum);
            assert_eq!(*n0.borrow(&tok), [6.0, 8.0, 10.0, 12.0]);
        });
    }
}
