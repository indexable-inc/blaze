//! Sub-Byte & Quantized Numerics Lowering, Exact Oracles, and ARM64 NEON Vector Helpers
//! (`blaze-lir::quant`, PL-6).
//!
//! One single source of truth (Rule 30) for:
//! 1. **Bit-exact IEEE 754 / OCP FP8 conversion oracles** (`#![no_std]`, `#![forbid(unsafe_code)]`,
//!    pure integer bit operations, 100% deterministic across CPU and GPU):
//!    - `f16` (IEEE 754 binary16) `<->` `f32`
//!    - `bf16` (bfloat16) `<->` `f32`
//!    - `f8e4m3` (OCP FP8 E4M3FN: no Inf, NaN = `0x7F`/`0xFF`, max finite `448.0`) `<->` `f32`
//!    - `f8e5m2` (OCP FP8 E5M2: Inf = `0x7C`/`0xFC`, max finite `57344.0`) `<->` `f32`
//! 2. **Sub-byte / arbitrary-width integer LIR lowering** (`u1`..`u24`, `i1`..`i24`, etc.):
//!    - Normalized machine ops (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`, `Cmp`, `Cast` zext/sext/trunc)
//!      with `Op::Assume` range proofs (`[0, (1<<bits)-1]` or `[-(1<<(bits-1)), (1<<(bits-1))-1]`).
//!    - Packed `Soa` bit-column load/store bitfield extract/insert (`u1`, `u2`, `u4`, `i4`).
//! 3. **Low-precision float LIR lowering** (`f16`, `bf16`, `f8e4m3`, `f8e5m2` conversions & arithmetic).
//! 4. **ARM64 NEON hardware-floor vector intrinsics** for `Soa` quantized columns (`fcvtl`/`fcvtl2`/
//!    `fcvtn`, `bfcvtn`, `shll`/`shll2` bf16 widen, and 16-lane `i4`/`u4` nibble unpack).

use core::alloc::Allocator;

use crate::{
    Builder, Flags, IntCond, Op, Scalar, Sink, Ty, Value,
    builder::{MemAttrs, Param, Variadic},
    func::Conv,
};

// ---------------------------------------------------------------------------
// 1. ARM64 NEON Quantized Intrinsic Names (shared with `blaze-emit`)
// ---------------------------------------------------------------------------

/// `<8 x i16>` (low 4 `f16` lanes) -> `<4 x f32>` via ARM64 NEON `fcvtl vd.4s, vn.4h`.
pub const NEON_FCVTL_4H_INTRINSIC: &str = "blaze.neon.fcvtl.4h";
/// `<8 x i16>` (high 4 `f16` lanes) -> `<4 x f32>` via ARM64 NEON `fcvtl2 vd.4s, vn.8h`.
pub const NEON_FCVTL2_8H_INTRINSIC: &str = "blaze.neon.fcvtl2.8h";
/// `<4 x f32>` -> `<8 x i16>` (low 4 `f16` lanes, high 4 zeroed) via ARM64 NEON `fcvtn vd.4h, vn.4s`.
pub const NEON_FCVTN_4S_INTRINSIC: &str = "blaze.neon.fcvtn.4s";
/// `<4 x f32>` -> `<8 x i16>` (low 4 `bf16` lanes, high 4 zeroed) via ARM64 NEON `bfcvtn vd.4h, vn.4s`.
pub const NEON_BFCVTN_4S_INTRINSIC: &str = "blaze.neon.bfcvtn.4s";
/// `<8 x i16>` (low 4 `bf16` lanes) -> `<4 x f32>` via ARM64 NEON `shll vd.4s, vn.4h, #16`.
pub const NEON_BF16_WIDEN_LO_INTRINSIC: &str = "blaze.neon.bf16.widen.lo";
/// `<8 x i16>` (high 4 `bf16` lanes) -> `<4 x f32>` via ARM64 NEON `shll2 vd.4s, vn.8h, #16`.
pub const NEON_BF16_WIDEN_HI_INTRINSIC: &str = "blaze.neon.bf16.widen.hi";
/// `<16 x i8>` packed `i4` SoA bytes -> `<16 x i8>` sign-extended low nibbles (`shl #4; sshr #4`).
pub const NEON_UNPACK_I4_LO_INTRINSIC: &str = "blaze.neon.unpack.i4.lo";
/// `<16 x i8>` packed `i4` SoA bytes -> `<16 x i8>` sign-extended high nibbles (`sshr #4`).
pub const NEON_UNPACK_I4_HI_INTRINSIC: &str = "blaze.neon.unpack.i4.hi";
/// `<16 x i8>` packed `u4` SoA bytes -> `<16 x i8>` zero-extended low nibbles (`and #0x0f`).
pub const NEON_UNPACK_U4_LO_INTRINSIC: &str = "blaze.neon.unpack.u4.lo";
/// `<16 x i8>` packed `u4` SoA bytes -> `<16 x i8>` zero-extended high nibbles (`ushr #4`).
pub const NEON_UNPACK_U4_HI_INTRINSIC: &str = "blaze.neon.unpack.u4.hi";

// ---------------------------------------------------------------------------
// 2. Quantized Type Descriptors in LIR
// ---------------------------------------------------------------------------

/// Sub-byte or odd-width integer descriptor for LIR lowering (`u1`..`u24`, `i1`..`i24`, etc.).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct QuantInt {
    pub bits: u8,
    pub signed: bool,
}

impl QuantInt {
    pub const U1: Self = Self { bits: 1, signed: false };
    pub const U2: Self = Self { bits: 2, signed: false };
    pub const U4: Self = Self { bits: 4, signed: false };
    pub const I4: Self = Self { bits: 4, signed: true };
    pub const U12: Self = Self { bits: 12, signed: false };
    pub const U24: Self = Self { bits: 24, signed: false };
    pub const I24: Self = Self { bits: 24, signed: true };

    #[inline]
    pub const fn new(bits: u8, signed: bool) -> Option<Self> {
        if bits >= 1 && bits <= 64 {
            Some(Self { bits, signed })
        } else {
            None
        }
    }

    /// Smallest power-of-two LIR integer container holding `self.bits`.
    #[inline]
    pub const fn storage_ty(self) -> Ty {
        match self.bits {
            1..=8 => Ty::I8,
            9..=16 => Ty::I16,
            17..=32 => Ty::I32,
            _ => Ty::I64,
        }
    }

    /// Container width in bits (`8, 16, 32, 64`).
    #[inline]
    pub const fn storage_bits(self) -> u8 {
        match self.bits {
            1..=8 => 8,
            9..=16 => 16,
            17..=32 => 32,
            _ => 64,
        }
    }

    /// Bit mask `(1 << bits) - 1`.
    #[inline]
    pub const fn mask_u64(self) -> u64 {
        if self.bits >= 64 { u64::MAX } else { (1u64 << self.bits) - 1 }
    }

    /// Minimum value in two's complement (`0` for unsigned, `-2^(bits-1)` for signed).
    #[inline]
    pub const fn min_i64(self) -> i64 {
        if !self.signed {
            0
        } else if self.bits >= 64 {
            i64::MIN
        } else {
            -(1i64 << (self.bits - 1))
        }
    }

    /// Maximum value in two's complement (`2^bits - 1` for unsigned, `2^(bits-1) - 1` for signed).
    #[inline]
    pub const fn max_i64(self) -> i64 {
        if self.signed {
            if self.bits >= 64 { i64::MAX } else { (1i64 << (self.bits - 1)) - 1 }
        } else if self.bits >= 63 {
            i64::MAX
        } else {
            (1i64 << self.bits) - 1
        }
    }

    /// Maximum value as `u64` (valid for unsigned up to 64 bits and signed up to 64 bits).
    #[inline]
    pub const fn max_u64(self) -> u64 {
        if self.signed {
            (1u64 << (self.bits - 1)) - 1
        } else {
            self.mask_u64()
        }
    }

    /// Bit-level reference normalization inside the container width: zero-extended for unsigned,
    /// sign-extended to `storage_bits` for signed (bits above `storage_bits` zeroed, matching LIR's
    /// `Val::Int` representation).
    #[inline]
    pub const fn normalize_bits(self, raw: u64) -> u64 {
        let storage_mask = if self.storage_bits() >= 64 {
            u64::MAX
        } else {
            (1u64 << self.storage_bits()) - 1
        };
        if !self.signed {
            raw & self.mask_u64()
        } else {
            let shift = 64u32 - (self.bits as u32);
            let extended = (((raw << shift) as i64) >> shift) as u64;
            extended & storage_mask
        }
    }
}

/// Low-precision quantized floating-point format in LIR.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum QuantFloat {
    F16,
    Bf16,
    F8E4M3,
    F8E5M2,
}

/// Overflow behavior when narrowing `f32` to FP8 (`f8e4m3` / `f8e5m2`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fp8Overflow {
    /// IEEE / OCP non-saturating: `f8e4m3` overflows (and `Inf`) become NaN (`0x7F`/`0xFF`);
    /// `f8e5m2` overflows become `Inf` (`0x7C`/`0xFC`).
    Ieee,
    /// OCP saturating (`satfinite`): finite values exceeding `MAX` clamp to `+/-max_finite`
    /// (`+/-448.0` for `f8e4m3`, `+/-57344.0` for `f8e5m2`); `Inf` becomes `+/-max_finite` in
    /// `f8e4m3` (which has no Inf) and remains `+/-Inf` in `f8e5m2`; NaN stays NaN.
    SaturateFinite,
}

// ---------------------------------------------------------------------------
// 3. Exact Bit-Level Software Conversion Oracles (CPU & GPU identical)
// ---------------------------------------------------------------------------

/// Exact widening conversion from IEEE 754 `f16` bits (`u16`) to `f32` bits (`u32`).
#[inline]
pub const fn f16_to_f32_bits(h: u16) -> u32 {
    let sign = ((h & 0x8000) as u32) << 16;
    let exp = ((h >> 10) & 0x1f) as u32;
    let frac = (h & 0x03ff) as u32;
    if exp == 0x1f {
        if frac == 0 {
            sign | 0x7f80_0000
        } else {
            // Preserve payload, quiet NaN bit set.
            sign | 0x7fc0_0000 | (frac << 13)
        }
    } else if exp == 0 {
        if frac == 0 {
            sign
        } else {
            // Subnormal: `frac * 2^-24`. Normalize leading 1 into bit 10.
            let lz = frac.leading_zeros() - 21; // frac is 10-bit (1..=1023), lz in 1..=10
            let norm_frac = (frac << lz) & 0x03ff;
            let f32_exp = (127 - 14) - lz;
            sign | (f32_exp << 23) | (norm_frac << 13)
        }
    } else {
        let f32_exp = exp + (127 - 15);
        sign | (f32_exp << 23) | (frac << 13)
    }
}

/// Exact round-to-nearest-ties-to-even narrowing from `f32` bits (`u32`) to IEEE 754 `f16` bits (`u16`).
#[inline]
pub const fn f32_to_f16_bits(bits: u32) -> u16 {
    let sign16 = ((bits >> 16) & 0x8000) as u16;
    let exp32 = (bits >> 23) & 0xff;
    let frac32 = bits & 0x007f_ffff;
    if exp32 == 0xff {
        if frac32 == 0 {
            return sign16 | 0x7c00;
        }
        return sign16 | 0x7e00 | ((frac32 >> 13) as u16);
    }
    if exp32 == 0 {
        return sign16;
    }
    let mut e = (exp32 as i32) - 127;
    let sig24 = 0x0080_0000u32 | frac32;
    if e >= -14 {
        let mut mant = sig24 >> 13;
        let rem = sig24 & 0x1fff;
        if rem > 0x1000 || (rem == 0x1000 && (mant & 1) != 0) {
            mant += 1;
            if mant == 0x0800 {
                mant = 0x0400;
                e += 1;
            }
        }
        let exp16 = e + 15;
        if exp16 >= 31 {
            sign16 | 0x7c00
        } else {
            sign16 | ((exp16 as u16) << 10) | ((mant & 0x03ff) as u16)
        }
    } else if e >= -25 {
        let shift = (-1 - e) as u32; // 14..=24
        let mut mant = sig24 >> shift;
        let half = 1u32 << (shift - 1);
        let rem = sig24 & ((1u32 << shift) - 1);
        if rem > half || (rem == half && (mant & 1) != 0) {
            mant += 1;
        }
        if mant == 0x0400 {
            sign16 | 0x0400
        } else {
            sign16 | (mant as u16)
        }
    } else {
        sign16
    }
}

/// Exact widening conversion from `bf16` bits (`u16`) to `f32` bits (`u32`).
#[inline]
pub const fn bf16_to_f32_bits(b: u16) -> u32 {
    (b as u32) << 16
}

/// Exact round-to-nearest-ties-to-even narrowing from `f32` bits (`u32`) to `bf16` bits (`u16`).
#[inline]
pub const fn f32_to_bf16_bits(bits: u32) -> u16 {
    if (bits & 0x7fff_ffff) > 0x7f80_0000 {
        // NaN: preserve sign + upper payload, force quiet NaN bit so sNaN never becomes Inf.
        return ((bits >> 16) as u16) | 0x0040;
    }
    let lsb = (bits >> 16) & 1;
    let rounding_bias = 0x7fffu32 + lsb;
    (bits.wrapping_add(rounding_bias) >> 16) as u16
}

/// Exact widening conversion from OCP FP8 `f8e4m3` (E4M3FN) bits (`u8`) to `f32` bits (`u32`).
#[inline]
pub const fn f8e4m3_to_f32_bits(b: u8) -> u32 {
    let sign = ((b & 0x80) as u32) << 24;
    let exp = ((b >> 3) & 0x0f) as u32;
    let mant = (b & 0x07) as u32;
    if exp == 0x0f && mant == 0x07 {
        // Only `0x7F` and `0xFF` are NaN in E4M3FN (no Inf encoding).
        return sign | 0x7fc0_0000;
    }
    if exp == 0 {
        if mant == 0 {
            return sign;
        }
        // Subnormal: `mant * 2^-9`. `mant` in `1..=7` -> `lz` in `29..=31`, `shift` in `0..=2`.
        let shift = mant.leading_zeros() - 29;
        let norm_mant = (mant << (shift + 1)) & 0x07;
        let f32_exp = (127 - 7) - shift;
        return sign | (f32_exp << 23) | (norm_mant << 20);
    }
    let f32_exp = exp + (127 - 7);
    sign | (f32_exp << 23) | (mant << 20)
}

/// Exact widening conversion from OCP FP8 `f8e4m3` to `f16` bits (`u16`).
#[inline]
pub const fn f8e4m3_to_f16_bits(b: u8) -> u16 {
    f32_to_f16_bits(f8e4m3_to_f32_bits(b))
}

/// Exact round-to-nearest-ties-to-even narrowing from `f32` bits (`u32`) to OCP FP8 `f8e4m3` (`u8`).
#[inline]
pub const fn f32_to_f8e4m3_bits(bits: u32, mode: Fp8Overflow) -> u8 {
    let sign8 = ((bits >> 24) & 0x80) as u8;
    let exp32 = (bits >> 23) & 0xff;
    let frac32 = bits & 0x007f_ffff;
    if exp32 == 0xff {
        if frac32 != 0 {
            return sign8 | 0x7f;
        }
        return match mode {
            Fp8Overflow::Ieee => sign8 | 0x7f,
            Fp8Overflow::SaturateFinite => sign8 | 0x7e,
        };
    }
    if exp32 == 0 {
        return sign8;
    }
    let mut e = (exp32 as i32) - 127;
    let sig24 = 0x0080_0000u32 | frac32;
    if e >= -6 {
        let mut mant = sig24 >> 20;
        let rem = sig24 & 0x000f_ffff;
        if rem > 0x0008_0000 || (rem == 0x0008_0000 && (mant & 1) != 0) {
            mant += 1;
            if mant == 16 {
                mant = 8;
                e += 1;
            }
        }
        let exp4 = e + 7;
        if exp4 > 15 || (exp4 == 15 && mant >= 15) {
            match mode {
                Fp8Overflow::Ieee => sign8 | 0x7f,
                Fp8Overflow::SaturateFinite => sign8 | 0x7e,
            }
        } else {
            sign8 | ((exp4 as u8) << 3) | ((mant & 7) as u8)
        }
    } else if e >= -10 {
        let shift = (14 - e) as u32; // 21..=24
        let mut mant = sig24 >> shift;
        let half = 1u32 << (shift - 1);
        let rem = sig24 & ((1u32 << shift) - 1);
        if rem > half || (rem == half && (mant & 1) != 0) {
            mant += 1;
        }
        if mant == 8 {
            sign8 | 0x08
        } else {
            sign8 | (mant as u8)
        }
    } else {
        sign8
    }
}

/// Exact widening conversion from OCP FP8 `f8e5m2` (E5M2) bits (`u8`) to `f16` bits (`u16`).
///
/// E5M2 shares the exact 5-bit exponent (bias 15) and IEEE Inf/NaN layout of binary16, so
/// widening `f8e5m2 -> f16` is literally a zero-padding left shift by 8 bits for all 256 values!
#[inline]
pub const fn f8e5m2_to_f16_bits(b: u8) -> u16 {
    (b as u16) << 8
}

/// Exact widening conversion from OCP FP8 `f8e5m2` (E5M2) bits (`u8`) to `f32` bits (`u32`).
#[inline]
pub const fn f8e5m2_to_f32_bits(b: u8) -> u32 {
    f16_to_f32_bits(f8e5m2_to_f16_bits(b))
}

/// Exact round-to-nearest-ties-to-even narrowing from `f32` bits (`u32`) to OCP FP8 `f8e5m2` (`u8`).
#[inline]
pub const fn f32_to_f8e5m2_bits(bits: u32, mode: Fp8Overflow) -> u8 {
    let sign8 = ((bits >> 24) & 0x80) as u8;
    let exp32 = (bits >> 23) & 0xff;
    let frac32 = bits & 0x007f_ffff;
    if exp32 == 0xff {
        if frac32 == 0 {
            return sign8 | 0x7c; // Inf stays Inf in E5M2 under both modes.
        }
        // Quiet NaN with bit 1 set (`0x7e`) preserving payload bit 0.
        return sign8 | 0x7e | (((frac32 >> 21) & 1) as u8);
    }
    if exp32 == 0 {
        return sign8;
    }
    let mut e = (exp32 as i32) - 127;
    let sig24 = 0x0080_0000u32 | frac32;
    if e >= -14 {
        let mut mant = sig24 >> 21;
        let rem = sig24 & 0x001f_ffff;
        if rem > 0x0010_0000 || (rem == 0x0010_0000 && (mant & 1) != 0) {
            mant += 1;
            if mant == 8 {
                mant = 4;
                e += 1;
            }
        }
        let exp5 = e + 15;
        if exp5 >= 31 {
            match mode {
                Fp8Overflow::Ieee => sign8 | 0x7c,
                Fp8Overflow::SaturateFinite => sign8 | 0x7b,
            }
        } else {
            sign8 | ((exp5 as u8) << 2) | ((mant & 3) as u8)
        }
    } else if e >= -17 {
        let shift = (7 - e) as u32; // 22..=24
        let mut mant = sig24 >> shift;
        let half = 1u32 << (shift - 1);
        let rem = sig24 & ((1u32 << shift) - 1);
        if rem > half || (rem == half && (mant & 1) != 0) {
            mant += 1;
        }
        if mant == 4 {
            sign8 | 0x04
        } else {
            sign8 | (mant as u8)
        }
    } else {
        sign8
    }
}

// ---------------------------------------------------------------------------
// 4. Sub-Byte Integer LIR Lowering (with `Op::Assume` range proofs!)
// ---------------------------------------------------------------------------

/// Emits `Op::Assume` range facts proving `val` lies in `[0, (1<<bits)-1]` (unsigned) or
/// `[-(1<<(bits-1)), (1<<(bits-1))-1]` (signed) so downstream `bce`/egraph/opt passes can
/// exploit tight sub-byte ranges.
pub fn emit_int_range_assume<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, val: Value, spec: QuantInt) {
    let ty = spec.storage_ty();
    if !spec.signed {
        let max_c = b.iconst(ty, u128::from(spec.mask_u64()));
        let le_max = b.icmp(IntCond::Ule, val, max_c);
        b.assume(le_max);
    } else {
        let min_bits = (spec.min_i64() as u64) & ((1u128 << spec.storage_bits()) - 1) as u64;
        let max_bits = spec.max_u64();
        let min_c = b.iconst(ty, u128::from(min_bits));
        let max_c = b.iconst(ty, u128::from(max_bits));
        let ge_min = b.icmp(IntCond::Sge, val, min_c);
        let le_max = b.icmp(IntCond::Sle, val, max_c);
        b.assume(ge_min);
        b.assume(le_max);
    }
}

/// Normalizes `val` (held in `spec.storage_ty()`) to `spec.bits` — zero-extending unsigned via
/// `and` or sign-extending signed via `shl; ashr` — and emits [`emit_int_range_assume`].
pub fn emit_subbyte_normalize<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, val: Value, spec: QuantInt) -> Value {
    let ty = spec.storage_ty();
    let norm = if spec.bits == spec.storage_bits() {
        val
    } else if !spec.signed {
        let mask = b.iconst(ty, u128::from(spec.mask_u64()));
        b.binary(Op::And, Flags::NONE, val, mask)
    } else {
        let shift_amt = b.iconst(ty, u128::from(spec.storage_bits() - spec.bits));
        let shl = b.binary(Op::Shl, Flags::NONE, val, shift_amt);
        b.binary(Op::Ashr, Flags::NONE, shl, shift_amt)
    };
    emit_int_range_assume(b, norm, spec);
    norm
}

/// Lowers a sub-byte / odd-width binary operation (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`)
/// cleanly to storage-width LIR ops, normalizing and emitting `Op::Assume` range facts.
pub fn emit_subbyte_binop<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    op: Op,
    lhs: Value,
    rhs: Value,
    spec: QuantInt,
) -> Value {
    let raw = b.binary(op, Flags::NONE, lhs, rhs);
    match op {
        // Under the zero/sign-extended invariant, bitwise `And`, `Or`, `Xor` already preserve it!
        Op::And | Op::Or | Op::Xor => {
            emit_int_range_assume(b, raw, spec);
            raw
        }
        _ => emit_subbyte_normalize(b, raw, spec),
    }
}

/// Lowers a sub-byte / odd-width comparison directly to `Op::Icmp` (no normalization needed
/// under the extended invariant).
#[inline]
pub fn emit_subbyte_cmp<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    cond: IntCond,
    lhs: Value,
    rhs: Value,
) -> Value {
    b.icmp(cond, lhs, rhs)
}

/// Lowers a cast between two arbitrary-width integers `from -> to` (zero-extend, sign-extend,
/// or truncate across storage widths, followed by normalization and `Op::Assume` range proof).
pub fn emit_subbyte_cast<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    val: Value,
    from: QuantInt,
    to: QuantInt,
) -> Value {
    let from_bits = from.storage_bits();
    let to_bits = to.storage_bits();
    let to_ty = to.storage_ty();
    let resized = if to_bits > from_bits {
        let ext_op = if from.signed { Op::Sext } else { Op::Zext };
        b.convert(ext_op, Flags::NONE, to_ty, val)
    } else if to_bits < from_bits {
        b.convert(Op::Trunc, Flags::NONE, to_ty, val)
    } else {
        val
    };
    emit_subbyte_normalize(b, resized, to)
}

/// Lowers a packed `Soa` sub-byte column load for `u1`, `u2`, `u4`, or `i4` (`bits in {1, 2, 4}`):
/// computes `byte_off = elem_idx >> shift`, `bit_off = (elem_idx & elem_mask) * bits`, loads
/// one byte, shifts right by `bit_off`, and normalizes with `Op::Assume` range proof.
pub fn emit_packed_soa_load<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    base_ptr: Value,
    elem_idx: Value,
    spec: QuantInt,
) -> Option<Value> {
    let (stride_shift, elem_mask, bit_shift): (u64, u64, u64) = match spec.bits {
        1 => (3, 7, 0),
        2 => (2, 3, 1),
        4 => (1, 1, 2),
        _ => return None,
    };
    let s_shift = b.iconst(Ty::I64, u128::from(stride_shift));
    let byte_off = b.binary(Op::Lshr, Flags::NONE, elem_idx, s_shift);
    let ptr = b.ptr_add(Flags::NONE, base_ptr, byte_off);
    let packed = b.load(Ty::I8, Flags::NONE, ptr, 0, MemAttrs::default());

    let e_mask = b.iconst(Ty::I64, u128::from(elem_mask));
    let lane = b.binary(Op::And, Flags::NONE, elem_idx, e_mask);
    let bit_off64 = if bit_shift == 0 {
        lane
    } else {
        let bs = b.iconst(Ty::I64, u128::from(bit_shift));
        b.binary(Op::Shl, Flags::NONE, lane, bs)
    };
    let bit_off8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, bit_off64);
    let shifted = b.binary(Op::Lshr, Flags::NONE, packed, bit_off8);
    Some(emit_subbyte_normalize(b, shifted, spec))
}

/// Lowers a packed `Soa` sub-byte column store for `u1`, `u2`, `u4`, or `i4` (`bits in {1, 2, 4}`):
/// performs exact bitfield insert (`(old & !(mask << bit_off)) | ((val & mask) << bit_off)`).
pub fn emit_packed_soa_store<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    base_ptr: Value,
    elem_idx: Value,
    val: Value,
    spec: QuantInt,
) -> Option<()> {
    let (stride_shift, elem_mask, bit_shift): (u64, u64, u64) = match spec.bits {
        1 => (3, 7, 0),
        2 => (2, 3, 1),
        4 => (1, 1, 2),
        _ => return None,
    };
    let s_shift = b.iconst(Ty::I64, u128::from(stride_shift));
    let byte_off = b.binary(Op::Lshr, Flags::NONE, elem_idx, s_shift);
    let ptr = b.ptr_add(Flags::NONE, base_ptr, byte_off);
    let old = b.load(Ty::I8, Flags::NONE, ptr, 0, MemAttrs::default());

    let e_mask = b.iconst(Ty::I64, u128::from(elem_mask));
    let lane = b.binary(Op::And, Flags::NONE, elem_idx, e_mask);
    let bit_off64 = if bit_shift == 0 {
        lane
    } else {
        let bs = b.iconst(Ty::I64, u128::from(bit_shift));
        b.binary(Op::Shl, Flags::NONE, lane, bs)
    };
    let bit_off8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, bit_off64);

    let field_mask = b.iconst(Ty::I8, u128::from(spec.mask_u64()));
    let shifted_mask = b.binary(Op::Shl, Flags::NONE, field_mask, bit_off8);
    let inv_mask = b.unary(Op::Not, Flags::NONE, shifted_mask);
    let cleared = b.binary(Op::And, Flags::NONE, old, inv_mask);

    let masked_val = b.binary(Op::And, Flags::NONE, val, field_mask);
    let positioned = b.binary(Op::Shl, Flags::NONE, masked_val, bit_off8);
    let merged = b.binary(Op::Or, Flags::NONE, cleared, positioned);
    b.store(Flags::NONE, merged, ptr, 0, MemAttrs::default());
    Some(())
}

// ---------------------------------------------------------------------------
// 5. Low-Precision Float LIR Lowering (`f16`, `bf16`, `f8e4m3`, `f8e5m2`)
// ---------------------------------------------------------------------------

/// Lowers `f16 -> f32` via native LIR `Op::Fpext` (compiles to hardware `fcvt s, h` on arm64).
#[inline]
pub fn emit_f16_to_f32<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, val: Value) -> Value {
    b.convert(Op::Fpext, Flags::NONE, Ty::F32, val)
}

/// Lowers `f32 -> f16` via native LIR `Op::Fptrunc` (compiles to hardware `fcvt h, s` on arm64).
#[inline]
pub fn emit_f32_to_f16<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, val: Value) -> Value {
    b.convert(Op::Fptrunc, Flags::NONE, Ty::F16, val)
}

/// Lowers `bf16` (held as `Ty::I16`) -> `Ty::F32` via zero-extend + `shl 16` + `bitcast`.
pub fn emit_bf16_to_f32<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, bf16_bits: Value) -> Value {
    let wide = b.convert(Op::Zext, Flags::NONE, Ty::I32, bf16_bits);
    let c16 = b.iconst(Ty::I32, 16);
    let shifted = b.binary(Op::Shl, Flags::NONE, wide, c16);
    b.convert(Op::Bitcast, Flags::NONE, Ty::F32, shifted)
}

/// Lowers `Ty::F32` -> `bf16` (`Ty::I16`) using branchless IEEE round-to-nearest-ties-to-even
/// with NaN quietening (bit-exact with [`f32_to_bf16_bits`]).
pub fn emit_f32_to_bf16<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, val: Value) -> Value {
    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I32, val);
    let abs_mask = b.iconst(Ty::I32, 0x7fff_ffff);
    let inf_bits = b.iconst(Ty::I32, 0x7f80_0000);
    let abs = b.binary(Op::And, Flags::NONE, bits, abs_mask);
    let is_nan = b.icmp(IntCond::Ugt, abs, inf_bits);

    let c16 = b.iconst(Ty::I32, 16);
    let hi = b.binary(Op::Lshr, Flags::NONE, bits, c16);
    let c1 = b.iconst(Ty::I32, 1);
    let lsb = b.binary(Op::And, Flags::NONE, hi, c1);
    let c7fff = b.iconst(Ty::I32, 0x7fff);
    let bias = b.binary(Op::Add, Flags::NONE, c7fff, lsb);
    let rounded32 = b.binary(Op::Add, Flags::NONE, bits, bias);
    let rounded = b.binary(Op::Lshr, Flags::NONE, rounded32, c16);

    let qnan_bit = b.iconst(Ty::I32, 0x0040);
    let qnan = b.binary(Op::Or, Flags::NONE, hi, qnan_bit);
    let res32 = b.select(Flags::NONE, is_nan, qnan, rounded);
    b.convert(Op::Trunc, Flags::NONE, Ty::I16, res32)
}

/// Lowers OCP FP8 `f8e5m2` (`Ty::I8`) -> `Ty::F32` via exact zero-padded `f16` (`u16 << 8`)
/// followed by native `Op::Fpext` to `f32` (100% bit-exact for all 256 E5M2 values!).
pub fn emit_f8e5m2_to_f32<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, e5m2_bits: Value) -> Value {
    let w16 = b.convert(Op::Zext, Flags::NONE, Ty::I16, e5m2_bits);
    let c8 = b.iconst(Ty::I16, 8);
    let h_bits = b.binary(Op::Shl, Flags::NONE, w16, c8);
    let h = b.convert(Op::Bitcast, Flags::NONE, Ty::F16, h_bits);
    b.convert(Op::Fpext, Flags::NONE, Ty::F32, h)
}

/// Lowers OCP FP8 `f8e4m3` (`Ty::I8`) -> `Ty::F32` in pure branchless LIR (bit-exact with
/// [`f8e4m3_to_f32_bits`] across all 256 encodings, including subnormals & E4M3FN no-Inf NaN).
pub fn emit_f8e4m3_to_f32<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, e4m3_bits: Value) -> Value {
    let w32 = b.convert(Op::Zext, Flags::NONE, Ty::I32, e4m3_bits);
    let c7f = b.iconst(Ty::I32, 0x7f);
    let c80 = b.iconst(Ty::I32, 0x80);
    let c24 = b.iconst(Ty::I32, 24);
    let c23 = b.iconst(Ty::I32, 23);
    let c20 = b.iconst(Ty::I32, 20);
    let c3 = b.iconst(Ty::I32, 3);
    let c7 = b.iconst(Ty::I32, 7);
    let c0 = b.iconst(Ty::I32, 0);

    let sign_raw = b.binary(Op::And, Flags::NONE, w32, c80);
    let sign = b.binary(Op::Shl, Flags::NONE, sign_raw, c24);
    let mag = b.binary(Op::And, Flags::NONE, w32, c7f);
    let exp = b.binary(Op::Lshr, Flags::NONE, mag, c3);
    let mant = b.binary(Op::And, Flags::NONE, mag, c7);

    // Normal path: `sign | ((exp + 120) << 23) | (mant << 20)`
    let c120 = b.iconst(Ty::I32, 120);
    let norm_exp = b.binary(Op::Add, Flags::NONE, exp, c120);
    let norm_exp_sh = b.binary(Op::Shl, Flags::NONE, norm_exp, c23);
    let norm_mant_sh = b.binary(Op::Shl, Flags::NONE, mant, c20);
    let norm_body = b.binary(Op::Or, Flags::NONE, norm_exp_sh, norm_mant_sh);
    let norm_res = b.binary(Op::Or, Flags::NONE, sign, norm_body);

    // Subnormal path (`exp == 0 && mant != 0`): `lz = clz(mant) - 29` (0..=2 for mant 1..=7).
    // Guard `mant == 0` with `1` so `clz` never produces 32 -> underflow in `sub`.
    let is_zero_mag = b.icmp(IntCond::Eq, mag, c0);
    let c1 = b.iconst(Ty::I32, 1);
    let safe_mant = b.select(Flags::NONE, is_zero_mag, c1, mant);
    let lz = b.unary(Op::Clz, Flags::NONE, safe_mant);
    let c29 = b.iconst(Ty::I32, 29);
    let shift = b.binary(Op::Sub, Flags::NONE, lz, c29);
    let shift_plus1 = b.binary(Op::Add, Flags::NONE, shift, c1);
    let sub_mant_raw = b.binary(Op::Shl, Flags::NONE, safe_mant, shift_plus1);
    let sub_mant = b.binary(Op::And, Flags::NONE, sub_mant_raw, c7);
    let sub_exp = b.binary(Op::Sub, Flags::NONE, c120, shift);
    let sub_exp_sh = b.binary(Op::Shl, Flags::NONE, sub_exp, c23);
    let sub_mant_sh = b.binary(Op::Shl, Flags::NONE, sub_mant, c20);
    let sub_body = b.binary(Op::Or, Flags::NONE, sub_exp_sh, sub_mant_sh);
    let sub_res = b.binary(Op::Or, Flags::NONE, sign, sub_body);

    // Combine: zero -> `sign`, NaN (`mag == 0x7f`) -> `sign | 0x7fc0_0000`, exp==0 -> `sub_res`, else `norm_res`.
    let is_exp0 = b.icmp(IntCond::Eq, exp, c0);
    let is_nan = b.icmp(IntCond::Eq, mag, c7f);
    let qnan_bits = b.iconst(Ty::I32, 0x7fc0_0000);
    let nan_res = b.binary(Op::Or, Flags::NONE, sign, qnan_bits);

    let exp0_res = b.select(Flags::NONE, is_zero_mag, sign, sub_res);
    let finite_res = b.select(Flags::NONE, is_exp0, exp0_res, norm_res);
    let final_bits = b.select(Flags::NONE, is_nan, nan_res, finite_res);
    b.convert(Op::Bitcast, Flags::NONE, Ty::F32, final_bits)
}

/// Lowers `Ty::F32` -> OCP FP8 `f8e4m3` (`Ty::I8`) in pure branchless LIR (bit-exact with
/// [`f32_to_f8e4m3_bits`] across normals, subnormals, ties-to-even, overflow, Inf, and NaN).
pub fn emit_f32_to_f8e4m3<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    val: Value,
    mode: Fp8Overflow,
) -> Value {
    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I32, val);
    let c24 = b.iconst(Ty::I32, 24);
    let c23 = b.iconst(Ty::I32, 23);
    let c20 = b.iconst(Ty::I32, 20);
    let c80 = b.iconst(Ty::I32, 0x80);
    let cff = b.iconst(Ty::I32, 0xff);
    let c0 = b.iconst(Ty::I32, 0);
    let c1 = b.iconst(Ty::I32, 1);
    let c3 = b.iconst(Ty::I32, 3);
    let c7 = b.iconst(Ty::I32, 7);
    let c8 = b.iconst(Ty::I32, 8);
    let c15 = b.iconst(Ty::I32, 15);
    let c16 = b.iconst(Ty::I32, 16);
    let frac_mask = b.iconst(Ty::I32, 0x007f_ffff);
    let imp_bit = b.iconst(Ty::I32, 0x0080_0000);

    let sign_raw = b.binary(Op::Lshr, Flags::NONE, bits, c24);
    let sign8 = b.binary(Op::And, Flags::NONE, sign_raw, c80);
    let exp_raw = b.binary(Op::Lshr, Flags::NONE, bits, c23);
    let exp32 = b.binary(Op::And, Flags::NONE, exp_raw, cff);
    let frac32 = b.binary(Op::And, Flags::NONE, bits, frac_mask);
    let sig24 = b.binary(Op::Or, Flags::NONE, imp_bit, frac32);

    let c127 = b.iconst(Ty::I32, 127);
    let e = b.binary(Op::Sub, Flags::NONE, exp32, c127);

    // Normal path (`e >= -6`):
    let mant0 = b.binary(Op::Lshr, Flags::NONE, sig24, c20);
    let rem_mask = b.iconst(Ty::I32, 0x000f_ffff);
    let half_c = b.iconst(Ty::I32, 0x0008_0000);
    let rem = b.binary(Op::And, Flags::NONE, sig24, rem_mask);
    let gt_half = b.icmp(IntCond::Ugt, rem, half_c);
    let eq_half = b.icmp(IntCond::Eq, rem, half_c);
    let mant_odd = b.binary(Op::And, Flags::NONE, mant0, c1);
    let is_odd = b.icmp(IntCond::Ne, mant_odd, c0);
    let tie_odd = b.binary(Op::And, Flags::NONE, eq_half, is_odd);
    let round_up = b.binary(Op::Or, Flags::NONE, gt_half, tie_odd);
    let round_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, round_up);
    let mant1 = b.binary(Op::Add, Flags::NONE, mant0, round_inc);
    let carry = b.icmp(IntCond::Eq, mant1, c16);
    let norm_mant = b.select(Flags::NONE, carry, c8, mant1);
    let carry_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, carry);
    let e_adj = b.binary(Op::Add, Flags::NONE, e, carry_inc);
    let exp4 = b.binary(Op::Add, Flags::NONE, e_adj, c7);

    let ovf_exp = b.icmp(IntCond::Sgt, exp4, c15);
    let eq_15 = b.icmp(IntCond::Eq, exp4, c15);
    let ge_15 = b.icmp(IntCond::Uge, norm_mant, c15);
    let ovf_nan = b.binary(Op::And, Flags::NONE, eq_15, ge_15);
    let is_ovf = b.binary(Op::Or, Flags::NONE, ovf_exp, ovf_nan);

    let ovf_payload = b.iconst(
        Ty::I32,
        match mode {
            Fp8Overflow::Ieee => 0x7f,
            Fp8Overflow::SaturateFinite => 0x7e,
        },
    );
    let ovf_res = b.binary(Op::Or, Flags::NONE, sign8, ovf_payload);
    let exp4_sh = b.binary(Op::Shl, Flags::NONE, exp4, c3);
    let frac3 = b.binary(Op::And, Flags::NONE, norm_mant, c7);
    let norm_pack0 = b.binary(Op::Or, Flags::NONE, exp4_sh, frac3);
    let norm_pack = b.binary(Op::Or, Flags::NONE, sign8, norm_pack0);
    let norm_final = b.select(Flags::NONE, is_ovf, ovf_res, norm_pack);

    // Subnormal path (`-10 <= e <= -7`): `shift = clamp(14 - e, 21, 24)`.
    let c14 = b.iconst(Ty::I32, 14);
    let c21 = b.iconst(Ty::I32, 21);
    let raw_shift = b.binary(Op::Sub, Flags::NONE, c14, e);
    let lo_clamp = b.binary(Op::Smax, Flags::NONE, raw_shift, c21);
    let shift = b.binary(Op::Smin, Flags::NONE, lo_clamp, c24);
    let smant0 = b.binary(Op::Lshr, Flags::NONE, sig24, shift);
    let shift_m1 = b.binary(Op::Sub, Flags::NONE, shift, c1);
    let shalf = b.binary(Op::Shl, Flags::NONE, c1, shift_m1);
    let smask_hi = b.binary(Op::Shl, Flags::NONE, c1, shift);
    let smask = b.binary(Op::Sub, Flags::NONE, smask_hi, c1);
    let srem = b.binary(Op::And, Flags::NONE, sig24, smask);
    let s_gt = b.icmp(IntCond::Ugt, srem, shalf);
    let s_eq = b.icmp(IntCond::Eq, srem, shalf);
    let smant_odd = b.binary(Op::And, Flags::NONE, smant0, c1);
    let s_odd = b.icmp(IntCond::Ne, smant_odd, c0);
    let s_tie = b.binary(Op::And, Flags::NONE, s_eq, s_odd);
    let s_up = b.binary(Op::Or, Flags::NONE, s_gt, s_tie);
    let s_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, s_up);
    let smant1 = b.binary(Op::Add, Flags::NONE, smant0, s_inc);
    // Note: if `smant1 == 8` (`0x08`), `sign8 | 0x08` IS the smallest normal (`exp4=1, frac=0`)!
    let sub_final = b.binary(Op::Or, Flags::NONE, sign8, smant1);

    // Combine ranges:
    let neg6 = b.iconst(Ty::I32, (-6i32 as u32) as u128);
    let neg10 = b.iconst(Ty::I32, (-10i32 as u32) as u128);
    let is_normal = b.icmp(IntCond::Sge, e, neg6);
    let is_subnormal = b.icmp(IntCond::Sge, e, neg10);
    let is_exp0 = b.icmp(IntCond::Eq, exp32, c0);
    let is_expff = b.icmp(IntCond::Eq, exp32, cff);
    let is_frac_nz = b.icmp(IntCond::Ne, frac32, c0);

    let sub_or_zero = b.select(Flags::NONE, is_subnormal, sub_final, sign8);
    let fin0 = b.select(Flags::NONE, is_normal, norm_final, sub_or_zero);
    let fin = b.select(Flags::NONE, is_exp0, sign8, fin0);

    let c7f = b.iconst(Ty::I32, 0x7f);
    let nan_res = b.binary(Op::Or, Flags::NONE, sign8, c7f);
    let special = b.select(Flags::NONE, is_frac_nz, nan_res, ovf_res);
    let res32 = b.select(Flags::NONE, is_expff, special, fin);
    b.convert(Op::Trunc, Flags::NONE, Ty::I8, res32)
}

/// Lowers `Ty::F32` -> OCP FP8 `f8e5m2` (`Ty::I8`) in pure branchless LIR (bit-exact with
/// [`f32_to_f8e5m2_bits`] across normals, subnormals, ties-to-even, overflow, Inf, and NaN).
pub fn emit_f32_to_f8e5m2<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    val: Value,
    mode: Fp8Overflow,
) -> Value {
    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I32, val);
    let c24 = b.iconst(Ty::I32, 24);
    let c23 = b.iconst(Ty::I32, 23);
    let c22 = b.iconst(Ty::I32, 22);
    let c21 = b.iconst(Ty::I32, 21);
    let c80 = b.iconst(Ty::I32, 0x80);
    let cff = b.iconst(Ty::I32, 0xff);
    let c0 = b.iconst(Ty::I32, 0);
    let c1 = b.iconst(Ty::I32, 1);
    let c2 = b.iconst(Ty::I32, 2);
    let c3 = b.iconst(Ty::I32, 3);
    let c4 = b.iconst(Ty::I32, 4);
    let c7 = b.iconst(Ty::I32, 7);
    let c8 = b.iconst(Ty::I32, 8);
    let c15 = b.iconst(Ty::I32, 15);
    let c31 = b.iconst(Ty::I32, 31);
    let frac_mask = b.iconst(Ty::I32, 0x007f_ffff);
    let imp_bit = b.iconst(Ty::I32, 0x0080_0000);

    let sign_raw = b.binary(Op::Lshr, Flags::NONE, bits, c24);
    let sign8 = b.binary(Op::And, Flags::NONE, sign_raw, c80);
    let exp_raw = b.binary(Op::Lshr, Flags::NONE, bits, c23);
    let exp32 = b.binary(Op::And, Flags::NONE, exp_raw, cff);
    let frac32 = b.binary(Op::And, Flags::NONE, bits, frac_mask);
    let sig24 = b.binary(Op::Or, Flags::NONE, imp_bit, frac32);

    let c127 = b.iconst(Ty::I32, 127);
    let e = b.binary(Op::Sub, Flags::NONE, exp32, c127);

    // Normal path (`e >= -14`):
    let mant0 = b.binary(Op::Lshr, Flags::NONE, sig24, c21);
    let rem_mask = b.iconst(Ty::I32, 0x001f_ffff);
    let half_c = b.iconst(Ty::I32, 0x0010_0000);
    let rem = b.binary(Op::And, Flags::NONE, sig24, rem_mask);
    let gt_half = b.icmp(IntCond::Ugt, rem, half_c);
    let eq_half = b.icmp(IntCond::Eq, rem, half_c);
    let mant_odd = b.binary(Op::And, Flags::NONE, mant0, c1);
    let is_odd = b.icmp(IntCond::Ne, mant_odd, c0);
    let tie_odd = b.binary(Op::And, Flags::NONE, eq_half, is_odd);
    let round_up = b.binary(Op::Or, Flags::NONE, gt_half, tie_odd);
    let round_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, round_up);
    let mant1 = b.binary(Op::Add, Flags::NONE, mant0, round_inc);
    let carry = b.icmp(IntCond::Eq, mant1, c8);
    let norm_mant = b.select(Flags::NONE, carry, c4, mant1);
    let carry_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, carry);
    let e_adj = b.binary(Op::Add, Flags::NONE, e, carry_inc);
    let exp5 = b.binary(Op::Add, Flags::NONE, e_adj, c15);

    let is_ovf = b.icmp(IntCond::Sge, exp5, c31);
    let ovf_payload = b.iconst(
        Ty::I32,
        match mode {
            Fp8Overflow::Ieee => 0x7c,
            Fp8Overflow::SaturateFinite => 0x7b,
        },
    );
    let ovf_res = b.binary(Op::Or, Flags::NONE, sign8, ovf_payload);
    let exp5_sh = b.binary(Op::Shl, Flags::NONE, exp5, c2);
    let frac2 = b.binary(Op::And, Flags::NONE, norm_mant, c3);
    let norm_pack0 = b.binary(Op::Or, Flags::NONE, exp5_sh, frac2);
    let norm_pack = b.binary(Op::Or, Flags::NONE, sign8, norm_pack0);
    let norm_final = b.select(Flags::NONE, is_ovf, ovf_res, norm_pack);

    // Subnormal path (`-17 <= e <= -15`): `shift = clamp(7 - e, 22, 24)`.
    let raw_shift = b.binary(Op::Sub, Flags::NONE, c7, e);
    let lo_clamp = b.binary(Op::Smax, Flags::NONE, raw_shift, c22);
    let shift = b.binary(Op::Smin, Flags::NONE, lo_clamp, c24);
    let smant0 = b.binary(Op::Lshr, Flags::NONE, sig24, shift);
    let shift_m1 = b.binary(Op::Sub, Flags::NONE, shift, c1);
    let shalf = b.binary(Op::Shl, Flags::NONE, c1, shift_m1);
    let smask_hi = b.binary(Op::Shl, Flags::NONE, c1, shift);
    let smask = b.binary(Op::Sub, Flags::NONE, smask_hi, c1);
    let srem = b.binary(Op::And, Flags::NONE, sig24, smask);
    let s_gt = b.icmp(IntCond::Ugt, srem, shalf);
    let s_eq = b.icmp(IntCond::Eq, srem, shalf);
    let smant_odd = b.binary(Op::And, Flags::NONE, smant0, c1);
    let s_odd = b.icmp(IntCond::Ne, smant_odd, c0);
    let s_tie = b.binary(Op::And, Flags::NONE, s_eq, s_odd);
    let s_up = b.binary(Op::Or, Flags::NONE, s_gt, s_tie);
    let s_inc = b.convert(Op::Zext, Flags::NONE, Ty::I32, s_up);
    let smant1 = b.binary(Op::Add, Flags::NONE, smant0, s_inc);
    // Note: if `smant1 == 4` (`0x04`), `sign8 | 0x04` IS the smallest normal (`exp5=1, frac=0`)!
    let sub_final = b.binary(Op::Or, Flags::NONE, sign8, smant1);

    let neg14 = b.iconst(Ty::I32, (-14i32 as u32) as u128);
    let neg17 = b.iconst(Ty::I32, (-17i32 as u32) as u128);
    let is_normal = b.icmp(IntCond::Sge, e, neg14);
    let is_subnormal = b.icmp(IntCond::Sge, e, neg17);
    let is_exp0 = b.icmp(IntCond::Eq, exp32, c0);
    let is_expff = b.icmp(IntCond::Eq, exp32, cff);
    let is_frac_nz = b.icmp(IntCond::Ne, frac32, c0);

    let sub_or_zero = b.select(Flags::NONE, is_subnormal, sub_final, sign8);
    let fin0 = b.select(Flags::NONE, is_normal, norm_final, sub_or_zero);
    let fin = b.select(Flags::NONE, is_exp0, sign8, fin0);

    let c7c = b.iconst(Ty::I32, 0x7c);
    let c7e = b.iconst(Ty::I32, 0x7e);
    let inf_res = b.binary(Op::Or, Flags::NONE, sign8, c7c);
    let payload_bit = b.binary(Op::Lshr, Flags::NONE, frac32, c21);
    let payload_bit1 = b.binary(Op::And, Flags::NONE, payload_bit, c1);
    let nan_pay = b.binary(Op::Or, Flags::NONE, c7e, payload_bit1);
    let nan_res = b.binary(Op::Or, Flags::NONE, sign8, nan_pay);
    let special = b.select(Flags::NONE, is_frac_nz, nan_res, inf_res);
    let res32 = b.select(Flags::NONE, is_expff, special, fin);
    b.convert(Op::Trunc, Flags::NONE, Ty::I8, res32)
}

/// Lowers quantized float binary arithmetic (`Op::Fadd`, `Op::Fsub`, `Op::Fmul`, `Op::Fdiv`)
/// by widening to `f32`, performing the operation, and narrowing back to `fmt`.
pub fn emit_quant_float_binop<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    fmt: QuantFloat,
    op: Op,
    lhs: Value,
    rhs: Value,
    mode: Fp8Overflow,
) -> Value {
    let (a, c) = match fmt {
        QuantFloat::F16 => (emit_f16_to_f32(b, lhs), emit_f16_to_f32(b, rhs)),
        QuantFloat::Bf16 => (emit_bf16_to_f32(b, lhs), emit_bf16_to_f32(b, rhs)),
        QuantFloat::F8E4M3 => (emit_f8e4m3_to_f32(b, lhs), emit_f8e4m3_to_f32(b, rhs)),
        QuantFloat::F8E5M2 => (emit_f8e5m2_to_f32(b, lhs), emit_f8e5m2_to_f32(b, rhs)),
    };
    let r = b.binary(op, Flags::NONE, a, c);
    match fmt {
        QuantFloat::F16 => emit_f32_to_f16(b, r),
        QuantFloat::Bf16 => emit_f32_to_bf16(b, r),
        QuantFloat::F8E4M3 => emit_f32_to_f8e4m3(b, r, mode),
        QuantFloat::F8E5M2 => emit_f32_to_f8e5m2(b, r, mode),
    }
}

// ---------------------------------------------------------------------------
// 6. ARM64 NEON Vector Lowering Helpers for `Soa` Quantized Columns
// ---------------------------------------------------------------------------

fn emit_neon_unary_vec<A: Allocator + Clone, S: Sink<A>>(
    b: &mut Builder<A, S>,
    name: &str,
    in_ty: Ty,
    out_ty: Ty,
    arg: Value,
) -> Value {
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(in_ty)], &[Param::of(out_ty)]);
    let id = b.intrinsic(name, sig);
    b.target_intrinsic(id, &[arg])
}

/// Emits ARM64 NEON `fcvtl vd.4s, vn.4h` (`<8 x i16>` low 4 `f16` lanes -> `<4 x f32>`).
pub fn emit_neon_f16_to_f32_lo<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v8h: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::I16, 8)?;
    let out_ty = Ty::vector(Scalar::F32, 4)?;
    Some(emit_neon_unary_vec(b, NEON_FCVTL_4H_INTRINSIC, in_ty, out_ty, v8h))
}

/// Emits ARM64 NEON `fcvtl2 vd.4s, vn.8h` (`<8 x i16>` high 4 `f16` lanes -> `<4 x f32>`).
pub fn emit_neon_f16_to_f32_hi<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v8h: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::I16, 8)?;
    let out_ty = Ty::vector(Scalar::F32, 4)?;
    Some(emit_neon_unary_vec(b, NEON_FCVTL2_8H_INTRINSIC, in_ty, out_ty, v8h))
}

/// Emits ARM64 NEON `fcvtn vd.4h, vn.4s` (`<4 x f32>` -> `<8 x i16>` low 4 `f16` lanes).
pub fn emit_neon_f32_to_f16<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v4f: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::F32, 4)?;
    let out_ty = Ty::vector(Scalar::I16, 8)?;
    Some(emit_neon_unary_vec(b, NEON_FCVTN_4S_INTRINSIC, in_ty, out_ty, v4f))
}

/// Emits ARM64 NEON `bfcvtn vd.4h, vn.4s` (`<4 x f32>` -> `<8 x i16>` low 4 `bf16` lanes).
pub fn emit_neon_f32_to_bf16<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v4f: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::F32, 4)?;
    let out_ty = Ty::vector(Scalar::I16, 8)?;
    Some(emit_neon_unary_vec(b, NEON_BFCVTN_4S_INTRINSIC, in_ty, out_ty, v4f))
}

/// Emits ARM64 NEON `shll vd.4s, vn.4h, #16` (`<8 x i16>` low 4 `bf16` lanes -> `<4 x f32>`).
pub fn emit_neon_bf16_to_f32_lo<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v8h: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::I16, 8)?;
    let out_ty = Ty::vector(Scalar::F32, 4)?;
    Some(emit_neon_unary_vec(b, NEON_BF16_WIDEN_LO_INTRINSIC, in_ty, out_ty, v8h))
}

/// Emits ARM64 NEON `shll2 vd.4s, vn.8h, #16` (`<8 x i16>` high 4 `bf16` lanes -> `<4 x f32>`).
pub fn emit_neon_bf16_to_f32_hi<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v8h: Value) -> Option<Value> {
    let in_ty = Ty::vector(Scalar::I16, 8)?;
    let out_ty = Ty::vector(Scalar::F32, 4)?;
    Some(emit_neon_unary_vec(b, NEON_BF16_WIDEN_HI_INTRINSIC, in_ty, out_ty, v8h))
}

/// Emits ARM64 NEON vector bit-unpack for 16 packed `i4` low nibbles (`shl #4; sshr #4`).
pub fn emit_neon_unpack_i4_lo<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v16b: Value) -> Option<Value> {
    let v_ty = Ty::vector(Scalar::I8, 16)?;
    Some(emit_neon_unary_vec(b, NEON_UNPACK_I4_LO_INTRINSIC, v_ty, v_ty, v16b))
}

/// Emits ARM64 NEON vector bit-unpack for 16 packed `i4` high nibbles (`sshr #4`).
pub fn emit_neon_unpack_i4_hi<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v16b: Value) -> Option<Value> {
    let v_ty = Ty::vector(Scalar::I8, 16)?;
    Some(emit_neon_unary_vec(b, NEON_UNPACK_I4_HI_INTRINSIC, v_ty, v_ty, v16b))
}

/// Emits ARM64 NEON vector bit-unpack for 16 packed `u4` low nibbles (`and #0x0f`).
pub fn emit_neon_unpack_u4_lo<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v16b: Value) -> Option<Value> {
    let v_ty = Ty::vector(Scalar::I8, 16)?;
    Some(emit_neon_unary_vec(b, NEON_UNPACK_U4_LO_INTRINSIC, v_ty, v_ty, v16b))
}

/// Emits ARM64 NEON vector bit-unpack for 16 packed `u4` high nibbles (`ushr #4`).
pub fn emit_neon_unpack_u4_hi<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, v16b: Value) -> Option<Value> {
    let v_ty = Ty::vector(Scalar::I8, 16)?;
    Some(emit_neon_unary_vec(b, NEON_UNPACK_U4_HI_INTRINSIC, v_ty, v_ty, v16b))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use blaze_sim::{Broke, Config};

    use super::*;
    use crate::{
        BlockKind, Builder, Full, Op, Ty,
        eval::{Outcome, Val, run_in},
        func::SlotKind,
        verify,
    };

    fn new_builder(params: &[Ty], ret: Ty) -> Builder<TestHeap, Full> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let p_recs: [Param; 2] = match params {
            [a] => [Param::of(*a), Param::of(Ty::NONE)],
            [a, c] => [Param::of(*a), Param::of(*c)],
            _ => [Param::of(Ty::NONE), Param::of(Ty::NONE)],
        };
        let sig = b.sig(Conv::C, Variadic::No, &p_recs[..params.len()], &[Param::of(ret)]);
        b.set_signature(sig);
        b
    }

    fn eval_u32_fn(
        build: impl FnOnce(&mut Builder<TestHeap, Full>, Value) -> Value,
        arg: u32,
        in_ty: Ty,
        out_ty: Ty,
    ) -> u128 {
        let mut b = new_builder(&[in_ty], out_ty);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(in_ty);
        let res = build(&mut b, p);
        b.ret(&[res]);
        let func = b.finish_checked().expect("build quantized lir fn");
        verify(func.view()).expect("verify quantized lir fn");
        match run_in(func.view(), &[Val::Int(u128::from(arg))], 10_000, TestHeap)
            .expect("eval quantized lir fn")
        {
            Outcome::Returned(vs) => match vs[0] {
                Val::Int(v) => v,
                other => panic!("unexpected val {other:?}"),
            },
            other => panic!("unexpected outcome {other:?}"),
        }
    }

    #[test]
    fn subbyte_u4_i4_wrapping_signext_cast_and_assume_facts() {
        // Test u4 and i4 add/sub/mul wrapping + sign extension + Op::Assume emission!
        for spec in [QuantInt::U4, QuantInt::I4, QuantInt::U1, QuantInt::U12, QuantInt::U24] {
            let mut b = new_builder(&[spec.storage_ty(), spec.storage_ty()], spec.storage_ty());
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(spec.storage_ty());
            let c = b.param(spec.storage_ty());
            let sum = emit_subbyte_binop(&mut b, Op::Add, a, c, spec);
            b.ret(&[sum]);
            let func = b.finish_checked().expect("build subbyte add");
            verify(func.view()).expect("verify subbyte add");

            // Confirm `Op::Assume` range proof was emitted!
            let assume_count = func.view().ops.iter().filter(|&&op| op == Op::Assume as u8).count();
            assert!(
                assume_count >= if spec.signed { 2 } else { 1 },
                "expected Op::Assume range facts for {spec:?}, got {assume_count}"
            );

            // Exhaustive oracle check for u4 and i4!
            if spec.bits == 4 {
                for x in 0u64..16 {
                    let nx = spec.normalize_bits(x);
                    for y in 0u64..16 {
                        let ny = spec.normalize_bits(y);
                        let expected = spec.normalize_bits(nx.wrapping_add(ny));
                        let got = match run_in(
                            func.view(),
                            &[Val::Int(u128::from(nx)), Val::Int(u128::from(ny))],
                            10_000,
                            TestHeap,
                        )
                        .expect("eval subbyte add")
                        {
                            Outcome::Returned(vs) => match vs[0] {
                                Val::Int(v) => v as u64,
                                other => panic!("{other:?}"),
                            },
                            other => panic!("{other:?}"),
                        };
                        assert_eq!(got, expected, "spec={spec:?} x={x} y={y}");
                    }
                }
            }
        }

        // Cross-width cast: `i4` (-3 = 0xfd in i8) -> `i24` (-3 = 0xffff_fffd in i32).
        let cast_val = eval_u32_fn(
            |b, p| emit_subbyte_cast(b, p, QuantInt::I4, QuantInt::I24),
            0xfd,
            Ty::I8,
            Ty::I32,
        );
        assert_eq!(cast_val as u32, (-3i32) as u32);
    }

    #[test]
    fn packed_soa_bitfield_load_store_roundtrip_u1_u2_u4_i4() {
        for spec in [QuantInt::U1, QuantInt::U2, QuantInt::U4, QuantInt::I4] {
            let mut b = new_builder(&[Ty::I64, Ty::I8], Ty::I8);
            let slot = b.slot(16, 1, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let idx = b.param(Ty::I64);
            let val = b.param(Ty::I8);
            let base = b.slot_addr(slot);
            // Zero-init the byte first so no uninit bits pollute the RMW load!
            let zero = b.iconst(Ty::I8, 0);
            let shift = b.iconst(Ty::I64, match spec.bits { 1 => 3, 2 => 2, _ => 1 });
            let off = b.binary(Op::Lshr, Flags::NONE, idx, shift);
            let p = b.ptr_add(Flags::NONE, base, off);
            b.store(Flags::NONE, zero, p, 0, MemAttrs::default());
            emit_packed_soa_store(&mut b, base, idx, val, spec).expect("store");
            let loaded = emit_packed_soa_load(&mut b, base, idx, spec).expect("load");
            b.ret(&[loaded]);
            let func = b.finish_checked().expect("build packed load/store");
            verify(func.view()).expect("verify packed load/store");

            for elem in 0u64..16 {
                for raw in 0u64..(1u64 << spec.bits) {
                    let norm = spec.normalize_bits(raw);
                    let got = match run_in(
                        func.view(),
                        &[Val::Int(u128::from(elem)), Val::Int(u128::from(norm))],
                        10_000,
                        TestHeap,
                    )
                    .expect("eval packed")
                    {
                        Outcome::Returned(vs) => match vs[0] {
                            Val::Int(v) => v as u64,
                            other => panic!("{other:?}"),
                        },
                        other => panic!("{other:?}"),
                    };
                    assert_eq!(got, norm, "packed round-trip failed spec={spec:?} elem={elem} raw={raw}");
                }
            }
        }
    }

    #[test]
    fn exhaustive_f16_bf16_f8e4m3_f8e5m2_bit_exact_lir_oracles() {
        // 1. Exhaustive all 256 `f8e4m3` -> `f32` LIR vs Rust oracle + round-trip!
        for b8 in 0u16..=255 {
            let b8 = b8 as u8;
            let expected = f8e4m3_to_f32_bits(b8);
            let got = eval_u32_fn(|b, p| emit_f8e4m3_to_f32(b, p), u32::from(b8), Ty::I8, Ty::F32) as u32;
            assert_eq!(got, expected, "f8e4m3_to_f32 mismatch at 0x{b8:02x}");

            // Exact round-trip for every finite f8e4m3 value!
            let rt_ieee = eval_u32_fn(
                |b, p| emit_f32_to_f8e4m3(b, p, Fp8Overflow::Ieee),
                expected,
                Ty::F32,
                Ty::I8,
            ) as u8;
            assert_eq!(rt_ieee, b8, "f8e4m3 IEEE round-trip mismatch at 0x{b8:02x}");
            let rt_sat = eval_u32_fn(
                |b, p| emit_f32_to_f8e4m3(b, p, Fp8Overflow::SaturateFinite),
                expected,
                Ty::F32,
                Ty::I8,
            ) as u8;
            assert_eq!(rt_sat, b8, "f8e4m3 Sat round-trip mismatch at 0x{b8:02x}");
        }

        // 2. Exhaustive all 256 `f8e5m2` -> `f32` LIR vs Rust oracle + round-trip!
        for b8 in 0u16..=255 {
            let b8 = b8 as u8;
            let expected = f8e5m2_to_f32_bits(b8);
            let got = eval_u32_fn(|b, p| emit_f8e5m2_to_f32(b, p), u32::from(b8), Ty::I8, Ty::F32) as u32;
            // For NaN (0x7d..=0x7f, 0xfd..=0xff), verify both are NaN; for all others, bit-exact!
            if (b8 & 0x7f) > 0x7c {
                assert!((got & 0x7fff_ffff) > 0x7f80_0000, "expected NaN at 0x{b8:02x}");
            } else {
                assert_eq!(got, expected, "f8e5m2_to_f32 mismatch at 0x{b8:02x}");
                let rt = eval_u32_fn(
                    |b, p| emit_f32_to_f8e5m2(b, p, Fp8Overflow::Ieee),
                    expected,
                    Ty::F32,
                    Ty::I8,
                ) as u8;
                assert_eq!(rt, b8, "f8e5m2 round-trip mismatch at 0x{b8:02x}");
            }
        }

        // 3. Edge cases for `f8e4m3` (no Inf, max 448.0, tie 464.0 -> 448.0, 464.5 -> overflow/sat)!
        assert_eq!(f8e4m3_to_f32_bits(0x7e), 448.0f32.to_bits());
        assert_eq!(f8e4m3_to_f32_bits(0xfe), (-448.0f32).to_bits());
        assert_eq!(f8e4m3_to_f32_bits(0x01), (1.0f32 / 512.0).to_bits());
        assert_eq!(f32_to_f8e4m3_bits(464.0f32.to_bits(), Fp8Overflow::Ieee), 0x7e); // tie-to-even!
        assert_eq!(f32_to_f8e4m3_bits(464.5f32.to_bits(), Fp8Overflow::Ieee), 0x7f); // overflow -> NaN
        assert_eq!(f32_to_f8e4m3_bits(464.5f32.to_bits(), Fp8Overflow::SaturateFinite), 0x7e); // sat -> 448
        assert_eq!(f32_to_f8e4m3_bits(f32::INFINITY.to_bits(), Fp8Overflow::Ieee), 0x7f);
        assert_eq!(f32_to_f8e4m3_bits(f32::INFINITY.to_bits(), Fp8Overflow::SaturateFinite), 0x7e);

        // 4. Edge cases for `f8e5m2` (max 57344.0, Inf 0x7c, sat 0x7b, subnormal 2^-16)!
        assert_eq!(f8e5m2_to_f32_bits(0x7b), 57344.0f32.to_bits());
        assert_eq!(f8e5m2_to_f32_bits(0x7c), f32::INFINITY.to_bits());
        assert_eq!(f32_to_f8e5m2_bits(65536.0f32.to_bits(), Fp8Overflow::Ieee), 0x7c);
        assert_eq!(f32_to_f8e5m2_bits(65536.0f32.to_bits(), Fp8Overflow::SaturateFinite), 0x7b);
        assert_eq!(f32_to_f8e5m2_bits(f32::INFINITY.to_bits(), Fp8Overflow::SaturateFinite), 0x7c);

        // 5. `bf16` <-> `f32` LIR vs oracle (ties-to-even, -0.0, +/-Inf, sNaN -> qNaN)!
        for bits in [
            0x0000_0000u32,
            0x8000_0000,
            0x3f80_0000, // 1.0
            0x3f80_8000, // 1.0 + 0.5 ulp (even LSB=0 -> rounds to 0x3f80)
            0x3f81_8000, // odd LSB=1 -> rounds to 0x3f82
            0x3f80_8001, // just above tie -> 0x3f81
            0x7f7f_ffff, // max f32 -> +Inf bf16 (0x7f80)
            0x7f80_0000, // +Inf
            0xff80_0000, // -Inf
            0x7f80_0001, // sNaN -> quietened NaN (0x7fc0)
        ] {
            let expected = f32_to_bf16_bits(bits);
            let got = eval_u32_fn(|b, p| emit_f32_to_bf16(b, p), bits, Ty::F32, Ty::I16) as u16;
            assert_eq!(got, expected, "bf16 mismatch for 0x{bits:08x}");
            let back = eval_u32_fn(|b, p| emit_bf16_to_f32(b, p), u32::from(got), Ty::I16, Ty::F32) as u32;
            assert_eq!(back, bf16_to_f32_bits(got));
        }

        // 6. `f16` <-> `f32` LIR (`Op::Fpext`/`Op::Fptrunc`) vs software oracle!
        for h in [0x0000u16, 0x8000, 0x0001, 0x03ff, 0x0400, 0x3c00, 0x7bff, 0x7c00, 0xfc00, 0x7e00] {
            let expected = f16_to_f32_bits(h);
            let got = eval_u32_fn(|b, p| emit_f16_to_f32(b, p), u32::from(h), Ty::F16, Ty::F32) as u32;
            assert_eq!(got, expected, "f16_to_f32 mismatch for 0x{h:04x}");
            if (h & 0x7fff) <= 0x7c00 {
                let rt = eval_u32_fn(|b, p| emit_f32_to_f16(b, p), expected, Ty::F32, Ty::F16) as u16;
                assert_eq!(rt, h, "f32_to_f16 round-trip mismatch for 0x{h:04x}");
            }
        }
    }

    #[test]
    fn sim_f32_to_fp8_bf16_f16_lir_matches_bit_exact_oracle() {
        // Build reusable LIR functions once, then fuzz with `blaze-sim`!
        let build_fn = |in_ty: Ty, out_ty: Ty, f: fn(&mut Builder<TestHeap, Full>, Value) -> Value| {
            let mut b = new_builder(&[in_ty], out_ty);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(in_ty);
            let r = f(&mut b, p);
            b.ret(&[r]);
            let func = b.finish_checked().expect("finish");
            verify(func.view()).expect("verify");
            func
        };

        let f_e4m3_ieee = build_fn(Ty::F32, Ty::I8, |b, p| emit_f32_to_f8e4m3(b, p, Fp8Overflow::Ieee));
        let f_e4m3_sat = build_fn(Ty::F32, Ty::I8, |b, p| emit_f32_to_f8e4m3(b, p, Fp8Overflow::SaturateFinite));
        let f_e5m2_ieee = build_fn(Ty::F32, Ty::I8, |b, p| emit_f32_to_f8e5m2(b, p, Fp8Overflow::Ieee));
        let f_e5m2_sat = build_fn(Ty::F32, Ty::I8, |b, p| emit_f32_to_f8e5m2(b, p, Fp8Overflow::SaturateFinite));
        let f_bf16 = build_fn(Ty::F32, Ty::I16, emit_f32_to_bf16);
        let f_f16 = build_fn(Ty::F32, Ty::F16, emit_f32_to_f16);

        let run1 = |func: &crate::Func<TestHeap>, bits: u32| -> u32 {
            match run_in(func.view(), &[Val::Int(u128::from(bits))], 10_000, TestHeap).expect("eval") {
                Outcome::Returned(vs) => match vs[0] {
                    Val::Int(v) => v as u32,
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            }
        };

        blaze_sim::check(Config::cases(256), |t| -> Result<(), Broke> {
            // Bias exponents around subnormal/normal/overflow boundaries of FP8, F16, and BF16!
            let sign = if t.coin("neg") { 1u32 << 31 } else { 0 };
            let exp: u32 = match t.range(0..5, "exp_bucket") {
                0 => 0,
                1 => u32::try_from(t.range(100..145, "fp8_f16_exp")).unwrap_or(127),
                2 => u32::try_from(t.range(1..255, "any_exp")).unwrap_or(127),
                3 => 255,
                _ => u32::try_from(t.range(115..137, "e4m3_exp")).unwrap_or(127),
            };
            let frac = u32::try_from(t.range(0..(1u64 << 23), "frac")).unwrap_or(0);
            let bits = sign | (exp << 23) | frac;

            let got_e4i = run1(&f_e4m3_ieee, bits) as u8;
            let exp_e4i = f32_to_f8e4m3_bits(bits, Fp8Overflow::Ieee);
            if got_e4i != exp_e4i {
                return Err(Broke::Oracle(std::format!(
                    "f32->f8e4m3(Ieee) 0x{bits:08x}: lir=0x{got_e4i:02x} oracle=0x{exp_e4i:02x}"
                )));
            }
            let got_e4s = run1(&f_e4m3_sat, bits) as u8;
            let exp_e4s = f32_to_f8e4m3_bits(bits, Fp8Overflow::SaturateFinite);
            if got_e4s != exp_e4s {
                return Err(Broke::Oracle(std::format!(
                    "f32->f8e4m3(Sat) 0x{bits:08x}: lir=0x{got_e4s:02x} oracle=0x{exp_e4s:02x}"
                )));
            }
            let got_e5i = run1(&f_e5m2_ieee, bits) as u8;
            let exp_e5i = f32_to_f8e5m2_bits(bits, Fp8Overflow::Ieee);
            if got_e5i != exp_e5i {
                return Err(Broke::Oracle(std::format!(
                    "f32->f8e5m2(Ieee) 0x{bits:08x}: lir=0x{got_e5i:02x} oracle=0x{exp_e5i:02x}"
                )));
            }
            let got_e5s = run1(&f_e5m2_sat, bits) as u8;
            let exp_e5s = f32_to_f8e5m2_bits(bits, Fp8Overflow::SaturateFinite);
            if got_e5s != exp_e5s {
                return Err(Broke::Oracle(std::format!(
                    "f32->f8e5m2(Sat) 0x{bits:08x}: lir=0x{got_e5s:02x} oracle=0x{exp_e5s:02x}"
                )));
            }
            let got_bf = run1(&f_bf16, bits) as u16;
            let exp_bf = f32_to_bf16_bits(bits);
            if got_bf != exp_bf {
                return Err(Broke::Oracle(std::format!(
                    "f32->bf16 0x{bits:08x}: lir=0x{got_bf:04x} oracle=0x{exp_bf:04x}"
                )));
            }
            let got_h = run1(&f_f16, bits) as u16;
            let exp_h = f32_to_f16_bits(bits);
            // For NaN, both must be NaN (payload/sign may vary in soft IEEE evaluator).
            let both_nan = (got_h & 0x7fff) > 0x7c00 && (exp_h & 0x7fff) > 0x7c00;
            if !both_nan && got_h != exp_h {
                return Err(Broke::Oracle(std::format!(
                    "f32->f16 0x{bits:08x}: lir=0x{got_h:04x} oracle=0x{exp_h:04x}"
                )));
            }
            Ok(())
        });
    }

    #[test]
    fn quantized_float_arithmetic_and_subbyte_bitwise_cmp_ops() {
        // Verify `emit_quant_float_binop` across `f16`, `bf16`, `f8e4m3`, `f8e5m2`: `1.5 + 2.5 = 4.0`.
        let check_add = |fmt: QuantFloat, ty: Ty, a_bits: u32, b_bits: u32, exp_bits: u32| {
            let mut b = new_builder(&[ty, ty], ty);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(ty);
            let c = b.param(ty);
            let r = emit_quant_float_binop(&mut b, fmt, Op::Fadd, a, c, Fp8Overflow::SaturateFinite);
            b.ret(&[r]);
            let func = b.finish_checked().expect("quant float add finish");
            verify(func.view()).expect("quant float add verify");
            let got = match run_in(
                func.view(),
                &[Val::Int(u128::from(a_bits)), Val::Int(u128::from(b_bits))],
                10_000,
                TestHeap,
            )
            .expect("eval quant float add")
            {
                Outcome::Returned(vs) => match vs[0] {
                    Val::Int(v) => v as u32,
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            };
            assert_eq!(got, exp_bits, "1.5 + 2.5 mismatch for {fmt:?}");
        };
        check_add(
            QuantFloat::F16,
            Ty::F16,
            u32::from(f32_to_f16_bits(1.5f32.to_bits())),
            u32::from(f32_to_f16_bits(2.5f32.to_bits())),
            u32::from(f32_to_f16_bits(4.0f32.to_bits())),
        );
        check_add(
            QuantFloat::Bf16,
            Ty::I16,
            u32::from(f32_to_bf16_bits(1.5f32.to_bits())),
            u32::from(f32_to_bf16_bits(2.5f32.to_bits())),
            u32::from(f32_to_bf16_bits(4.0f32.to_bits())),
        );
        check_add(
            QuantFloat::F8E4M3,
            Ty::I8,
            u32::from(f32_to_f8e4m3_bits(1.5f32.to_bits(), Fp8Overflow::SaturateFinite)),
            u32::from(f32_to_f8e4m3_bits(2.5f32.to_bits(), Fp8Overflow::SaturateFinite)),
            u32::from(f32_to_f8e4m3_bits(4.0f32.to_bits(), Fp8Overflow::SaturateFinite)),
        );
        check_add(
            QuantFloat::F8E5M2,
            Ty::I8,
            u32::from(f32_to_f8e5m2_bits(1.5f32.to_bits(), Fp8Overflow::SaturateFinite)),
            u32::from(f32_to_f8e5m2_bits(2.5f32.to_bits(), Fp8Overflow::SaturateFinite)),
            u32::from(f32_to_f8e5m2_bits(4.0f32.to_bits(), Fp8Overflow::SaturateFinite)),
        );

        // Verify `emit_subbyte_binop` (`Mul`, `Xor`) and `emit_subbyte_cmp` (`Slt`) on `i4`.
        let mut b = new_builder(&[Ty::I8, Ty::I8], Ty::I1);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(Ty::I8);
        let c = b.param(Ty::I8);
        let prod = emit_subbyte_binop(&mut b, Op::Mul, a, c, QuantInt::I4);
        let xored = emit_subbyte_binop(&mut b, Op::Xor, prod, c, QuantInt::I4);
        let lt = emit_subbyte_cmp(&mut b, IntCond::Slt, xored, a);
        b.ret(&[lt]);
        let func = b.finish_checked().expect("i4 mul/xor/cmp finish");
        verify(func.view()).expect("i4 mul/xor/cmp verify");
        // a = 3, c = -2 (0xfe) -> prod = -6 (0xfa), xored = -6 ^ -2 = 4 (0x04), 4 < 3 -> false (0)
        let got = match run_in(func.view(), &[Val::Int(3), Val::Int(0xfe)], 10_000, TestHeap).expect("eval") {
            Outcome::Returned(vs) => match vs[0] {
                Val::Int(v) => v,
                other => panic!("{other:?}"),
            },
            other => panic!("{other:?}"),
        };
        assert_eq!(got, 0);
    }
}
