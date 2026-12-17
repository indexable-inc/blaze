//! Native sub-byte, arbitrary-width integer, and quantized low-precision float primitives
//! (`blaze-ty::quant_ty`, PL-6).
//!
//! Provides one canonical source of truth for:
//! 1. [`SubByteInt`]: arbitrary-width signed/unsigned integers (`u1`..`u7`, `i1`..`i7`, plus
//!    odd-width `u9`..`u24` / `i9`..`i24` and generally `1..=127` excluding standard widths
//!    `8, 16, 32, 64`), with exact `bit_width`, `storage_bytes`, `align`, `min_value`,
//!    `max_value`, `bit_mask`, `niche_count`, and sub-byte packing properties.
//! 2. [`SmallFloat`]: low-precision floating-point primitives — IEEE 754 `f16` (binary16),
//!    `bf16` (bfloat16), OCP FP8 `f8e4m3` (E4M3FN, no Inf), and OCP FP8 `f8e5m2` (E5M2) —
//!    with exact format parameters, storage bytes, alignment, and finite extrema.
//! 3. [`NumericTy`] & [`classify_cast`]: lossless widening vs. explicit narrowing / precision /
//!    sign-change cast rules shared by `blaze-ty`, `blaze-typeck`, `SoaLayoutPlan`, and
//!    `blaze-lir` lowering (Rule 30: one concept, one home).

use core::fmt;

use blaze_int::Cast;

use crate::ids::{FloatTy, IntTy, UintTy};

/// An arbitrary-width integer primitive outside the standard byte widths (`8, 16, 32, 64, 128`).
///
/// Covers sub-byte widths (`u1`..`u7`, `i1`..`i7`, e.g. `u1`, `u2`, `u4`, `i4`) and odd-width
/// integers (`u9`..`u24`, `i9`..`i24`, and up to `127` bits under `#![blaze::arbitrary_ints]`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubByteInt {
    /// Exact value bit width (`1..=127`, excluding `8, 16, 32, 64`).
    pub bits: u8,
    /// `true` for two's-complement signed (`i<N>`), `false` for unsigned (`u<N>`).
    pub signed: bool,
}

impl SubByteInt {
    pub const U1: Self = Self { bits: 1, signed: false };
    pub const U2: Self = Self { bits: 2, signed: false };
    pub const U3: Self = Self { bits: 3, signed: false };
    pub const U4: Self = Self { bits: 4, signed: false };
    pub const U5: Self = Self { bits: 5, signed: false };
    pub const U6: Self = Self { bits: 6, signed: false };
    pub const U7: Self = Self { bits: 7, signed: false };
    pub const U12: Self = Self { bits: 12, signed: false };
    pub const U24: Self = Self { bits: 24, signed: false };

    pub const I1: Self = Self { bits: 1, signed: true };
    pub const I2: Self = Self { bits: 2, signed: true };
    pub const I3: Self = Self { bits: 3, signed: true };
    pub const I4: Self = Self { bits: 4, signed: true };
    pub const I5: Self = Self { bits: 5, signed: true };
    pub const I6: Self = Self { bits: 6, signed: true };
    pub const I7: Self = Self { bits: 7, signed: true };
    pub const I12: Self = Self { bits: 12, signed: true };
    pub const I24: Self = Self { bits: 24, signed: true };

    /// Whether `bits` is a valid non-standard arbitrary integer width (`1..=127`, not `8|16|32|64`).
    #[inline]
    pub const fn is_valid_width(bits: u8) -> bool {
        bits >= 1 && bits <= 127 && !matches!(bits, 8 | 16 | 32 | 64)
    }

    /// Constructs a validated [`SubByteInt`], returning `None` if `bits` is `0`, `> 127`, or a
    /// standard machine width (`8, 16, 32, 64`).
    #[inline]
    pub const fn new(bits: u8, signed: bool) -> Option<Self> {
        if Self::is_valid_width(bits) {
            Some(Self { bits, signed })
        } else {
            None
        }
    }

    /// Constructs an unsigned arbitrary-width integer `u<bits>`.
    #[inline]
    pub const fn unsigned(bits: u8) -> Option<Self> {
        Self::new(bits, false)
    }

    /// Constructs a signed arbitrary-width integer `i<bits>`.
    #[inline]
    pub const fn signed(bits: u8) -> Option<Self> {
        Self::new(bits, true)
    }

    /// Parses a primitive spelling such as `"u1"`, `"u4"`, `"i4"`, `"u12"`, `"u24"`, `"i24"`.
    /// Rejects leading zeroes (`"u04"`), standard widths (`"u8"`, `"i32"`), and invalid widths.
    pub fn from_name(name: &str) -> Option<Self> {
        let (&prefix, digits) = name.as_bytes().split_first()?;
        let signed = match prefix {
            b'u' => false,
            b'i' => true,
            _ => return None,
        };
        if digits.is_empty() || digits.len() > 3 || digits[0] == b'0' {
            return None;
        }
        let mut bits: u8 = 0;
        for &d in digits {
            if !d.is_ascii_digit() {
                return None;
            }
            bits = bits.checked_mul(10)?.checked_add(d - b'0')?;
        }
        Self::new(bits, signed)
    }

    /// Exact logical bit width of values of this type.
    #[inline]
    pub const fn bit_width(self) -> u8 {
        assert!(Self::is_valid_width(self.bits), "invalid arbitrary integer width");
        self.bits
    }

    /// Whether this integer is signed (`i<N>`).
    #[inline]
    pub const fn is_signed(self) -> bool {
        self.signed
    }

    /// Whether this type has width strictly less than one byte (`1..=7` bits) and is eligible
    /// for automatic bit-granularity packing inside `Soa<T>` columns.
    #[inline]
    pub const fn is_sub_byte(self) -> bool {
        self.bits >= 1 && self.bits < 8
    }

    /// Number of elements packed per byte in a dense bit-packed column when `bits` divides `8`
    /// (`1 -> 8`, `2 -> 4`, `4 -> 2`); `None` for non-power-of-two widths (`3, 5, 6, 7`, or `> 8`).
    #[inline]
    pub const fn elems_per_byte(self) -> Option<u8> {
        match self.bits {
            1 => Some(8),
            2 => Some(4),
            4 => Some(2),
            _ => None,
        }
    }

    /// Log2 of [`Self::elems_per_byte`] for shift-based addressing (`1 -> 3`, `2 -> 2`, `4 -> 1`).
    #[inline]
    pub const fn pack_stride_shift(self) -> Option<u8> {
        match self.bits {
            1 => Some(3),
            2 => Some(2),
            4 => Some(1),
            _ => None,
        }
    }

    /// Smallest power-of-two machine container width in bits (`8, 16, 32, 64, 128`).
    #[inline]
    pub const fn storage_bits(self) -> u8 {
        match self.bit_width() {
            1..=8 => 8,
            9..=16 => 16,
            17..=32 => 32,
            33..=64 => 64,
            65..=127 => 128,
            0 | 128..=255 => unreachable!(),
        }
    }

    /// Standalone ABI storage size in bytes (smallest power-of-two byte container: `1, 2, 4, 8, 16`).
    #[inline]
    pub const fn storage_bytes(self) -> u32 {
        Cast::<u8, u32>::widen(self.storage_bits() / 8)
    }

    /// Standalone ABI alignment in bytes on 64-bit targets (equals [`Self::storage_bytes`]).
    #[inline]
    pub const fn align(self) -> u32 {
        self.storage_bytes()
    }

    /// Minimum representable value as `i128`: `0` for unsigned, `-2^(bits-1)` for signed.
    #[inline]
    pub const fn min_value(self) -> i128 {
        let bits = self.bit_width();
        if self.signed {
            -(1i128 << (bits - 1))
        } else {
            0
        }
    }

    /// Maximum representable value as `i128`: `2^bits - 1` for unsigned, `2^(bits-1) - 1` for signed.
    #[inline]
    pub const fn max_value(self) -> i128 {
        // Form the mask unsigned so u127 never evaluates i128::MIN - 1.
        let mask = self.bit_mask();
        (if self.signed { mask >> 1 } else { mask }).cast_signed()
    }

    /// Low `bits`-wide mask `(1 << bits) - 1`.
    #[inline]
    pub const fn bit_mask(self) -> u128 {
        (1u128 << self.bit_width()) - 1
    }

    /// Unused niche bit patterns in the standalone container (`2^storage_bits - 2^bits`).
    ///
    /// Guarantees `Option<u7>` and `Option<u1>` stay 1 byte, `Option<u12>` stays 2 bytes,
    /// `Option<u24>` stays 4 bytes.
    #[inline]
    pub const fn niche_count(self) -> u128 {
        let sb = self.storage_bits();
        let valid = 1u128 << self.bits;
        if sb >= 128 {
            // 2^128 - 2^bits = (u128::MAX - valid) + 1
            (u128::MAX - valid) + 1
        } else {
            (1u128 << sb) - valid
        }
    }

    /// Compact payload code stored in `blaze-ty::Tys` column `a`.
    #[inline]
    pub const fn code(self) -> u32 {
        u32::from_le_bytes([self.bit_width(), if self.signed { 1 } else { 0 }, 0, 0])
    }

    /// Decodes a [`Self::code`] payload back into a validated [`SubByteInt`].
    #[inline]
    pub const fn of_code(code: u32) -> Option<Self> {
        if code > 0x1ff {
            return None;
        }
        let signed = (code >> 8) != 0;
        let [bits, ..] = code.to_le_bytes();
        Self::new(bits, signed)
    }
}

impl fmt::Display for SubByteInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let prefix = if self.signed { 'i' } else { 'u' };
        write!(f, "{prefix}{}", self.bits)
    }
}

/// Low-precision / quantized floating-point primitives.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SmallFloat {
    /// IEEE 754 binary16: 1 sign, 5 exponent (bias 15), 10 fraction bits; 2 B, align 2.
    F16,
    /// Brain floating-point (bfloat16): 1 sign, 8 exponent (bias 127), 7 fraction bits; 2 B, align 2.
    Bf16,
    /// OCP FP8 E4M3FN: 1 sign, 4 exponent (bias 7), 3 fraction bits; NO infinity (NaN is `0x7F`/`0xFF`),
    /// max finite `448.0`; 1 B, align 1.
    F8E4M3,
    /// OCP FP8 E5M2: 1 sign, 5 exponent (bias 15), 2 fraction bits; IEEE-style Inf (`0x7C`/`0xFC`)
    /// and NaN (`0x7D..=0x7F`), max finite `57344.0`; 1 B, align 1.
    F8E5M2,
}

impl SmallFloat {
    pub const ALL: [Self; 4] = [Self::F16, Self::Bf16, Self::F8E4M3, Self::F8E5M2];

    /// Parses `"f16"`, `"bf16"`, `"f8e4m3"`, or `"f8e5m2"`.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "f16" => Some(Self::F16),
            "bf16" => Some(Self::Bf16),
            "f8e4m3" => Some(Self::F8E4M3),
            "f8e5m2" => Some(Self::F8E5M2),
            _ => None,
        }
    }

    /// Canonical primitive spelling.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::F8E4M3 => "f8e4m3",
            Self::F8E5M2 => "f8e5m2",
        }
    }

    /// Total width in bits (`8` or `16`).
    #[inline]
    pub const fn bit_width(self) -> u8 {
        match self {
            Self::F16 | Self::Bf16 => 16,
            Self::F8E4M3 | Self::F8E5M2 => 8,
        }
    }

    /// Storage size in bytes (`1` for FP8, `2` for `f16`/`bf16`).
    #[inline]
    pub const fn storage_bytes(self) -> u32 {
        match self {
            Self::F16 | Self::Bf16 => 2,
            Self::F8E4M3 | Self::F8E5M2 => 1,
        }
    }

    /// Natural ABI alignment in bytes (`1` for FP8, `2` for `f16`/`bf16`).
    #[inline]
    pub const fn align(self) -> u32 {
        self.storage_bytes()
    }

    /// Number of exponent bits.
    #[inline]
    pub const fn exp_bits(self) -> u8 {
        match self {
            Self::F16 => 5,
            Self::Bf16 => 8,
            Self::F8E4M3 => 4,
            Self::F8E5M2 => 5,
        }
    }

    /// Number of explicit fraction (mantissa) bits (precision `p = frac_bits + 1`).
    #[inline]
    pub const fn frac_bits(self) -> u8 {
        match self {
            Self::F16 => 10,
            Self::Bf16 => 7,
            Self::F8E4M3 => 3,
            Self::F8E5M2 => 2,
        }
    }

    /// Exponent bias (`2^(exp_bits - 1) - 1`).
    #[inline]
    pub const fn exp_bias(self) -> i32 {
        match self {
            Self::F16 => 15,
            Self::Bf16 => 127,
            Self::F8E4M3 => 7,
            Self::F8E5M2 => 15,
        }
    }

    /// Whether this format has infinity encodings (`false` for OCP E4M3FN).
    #[inline]
    pub const fn has_inf(self) -> bool {
        !matches!(self, Self::F8E4M3)
    }

    /// Exact maximum finite positive value as `f32`.
    #[inline]
    pub const fn max_finite_f32(self) -> f32 {
        match self {
            Self::F16 => 65504.0,
            // bf16 max finite: 0x7f7f -> 0x7f7f_0000
            Self::Bf16 => f32::from_bits(0x7f7f_0000),
            // E4M3FN max finite: 0x7e = 1.75 * 2^8 = 448.0
            Self::F8E4M3 => 448.0,
            // E5M2 max finite: 0x7b = 1.75 * 2^15 = 57344.0
            Self::F8E5M2 => 57344.0,
        }
    }

    /// Exact minimum positive normal value as `f32`.
    #[inline]
    pub const fn min_positive_normal_f32(self) -> f32 {
        match self {
            // 2^-14
            Self::F16 | Self::F8E5M2 => f32::from_bits((127 - 14) << 23),
            // 2^-126
            Self::Bf16 => f32::from_bits(1 << 23),
            // 2^-6
            Self::F8E4M3 => f32::from_bits((127 - 6) << 23),
        }
    }

    /// Exact minimum positive subnormal value as `f32`.
    #[inline]
    pub const fn min_positive_subnormal_f32(self) -> f32 {
        match self {
            // 2^-24
            Self::F16 => f32::from_bits((127 - 24) << 23),
            // 2^-133
            Self::Bf16 => f32::from_bits(0x0001_0000),
            // 2^-9
            Self::F8E4M3 => f32::from_bits((127 - 9) << 23),
            // 2^-16
            Self::F8E5M2 => f32::from_bits((127 - 16) << 23),
        }
    }

    /// Compact payload code stored in `blaze-ty::Tys` column `a`.
    #[inline]
    pub const fn code(self) -> u32 {
        match self {
            Self::F16 => 0,
            Self::Bf16 => 1,
            Self::F8E4M3 => 2,
            Self::F8E5M2 => 3,
        }
    }

    /// Decodes a [`Self::code`] payload back into a [`SmallFloat`].
    #[inline]
    pub const fn of_code(code: u32) -> Option<Self> {
        match code {
            0 => Some(Self::F16),
            1 => Some(Self::Bf16),
            2 => Some(Self::F8E4M3),
            3 => Some(Self::F8E5M2),
            _ => None,
        }
    }
}

impl fmt::Display for SmallFloat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Unified primitive numeric type covering standard Rust integers/floats and PL-6 quantized types.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NumericTy {
    Int(IntTy),
    Uint(UintTy),
    Float(FloatTy),
    SubByteInt(SubByteInt),
    SmallFloat(SmallFloat),
}

/// Classification of a numeric cast `src -> dst`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CastKind {
    /// Same canonical numeric type (no-op).
    Identity,
    /// Strictly lossless value-preserving widening (e.g. `u4 -> u8`, `i4 -> i8`, `u4 -> i8`,
    /// `f8e4m3 -> f16 -> f32`, `f8e5m2 -> f16 -> f32`, `bf16 -> f32`).
    LosslessWiden,
    /// Explicit narrowing / truncation (requires `as`, wrapping, or saturating op).
    ExplicitNarrow,
    /// Explicit signedness reinterpretation / potential negative or overflow change.
    ExplicitSignChange,
    /// Explicit floating-point precision or range loss (requires rounding / saturation).
    ExplicitFloatLossy,
    /// Explicit float-to-integer conversion (truncation/saturation, NaN -> 0).
    ExplicitFloatToInt,
    /// Explicit integer-to-float conversion where precision may round.
    ExplicitIntToFloat,
}

impl CastKind {
    /// Whether the cast preserves every possible source value without loss.
    #[inline]
    pub const fn is_lossless(self) -> bool {
        matches!(self, Self::Identity | Self::LosslessWiden)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FloatSpec {
    exp_bits: u8,
    frac_bits: u8,
    bias: i32,
    has_inf: bool,
    max_exp: i32,
    min_subnormal_exp: i32,
}

impl FloatSpec {
    const fn of_small(sf: SmallFloat) -> Self {
        match sf {
            SmallFloat::F16 => Self {
                exp_bits: 5,
                frac_bits: 10,
                bias: 15,
                has_inf: true,
                max_exp: 15,
                min_subnormal_exp: -24,
            },
            SmallFloat::Bf16 => Self {
                exp_bits: 8,
                frac_bits: 7,
                bias: 127,
                has_inf: true,
                max_exp: 127,
                min_subnormal_exp: -133,
            },
            SmallFloat::F8E4M3 => Self {
                exp_bits: 4,
                frac_bits: 3,
                bias: 7,
                has_inf: false,
                // E4M3FN exp=15, mant=6 => 1.75 * 2^8
                max_exp: 8,
                min_subnormal_exp: -9,
            },
            SmallFloat::F8E5M2 => Self {
                exp_bits: 5,
                frac_bits: 2,
                bias: 15,
                has_inf: true,
                max_exp: 15,
                min_subnormal_exp: -16,
            },
        }
    }

    const fn of_std(f: FloatTy) -> Self {
        match f {
            FloatTy::F16 => Self::of_small(SmallFloat::F16),
            FloatTy::F32 => Self {
                exp_bits: 8,
                frac_bits: 23,
                bias: 127,
                has_inf: true,
                max_exp: 127,
                min_subnormal_exp: -149,
            },
            FloatTy::F64 => Self {
                exp_bits: 11,
                frac_bits: 52,
                bias: 1023,
                has_inf: true,
                max_exp: 1023,
                min_subnormal_exp: -1074,
            },
            FloatTy::F128 => Self {
                exp_bits: 15,
                frac_bits: 112,
                bias: 16383,
                has_inf: true,
                max_exp: 16383,
                min_subnormal_exp: -16494,
            },
        }
    }

    /// True iff every finite value (including subnormals) and infinity (if present) of `self` is
    /// exactly representable in `dst`.
    const fn lossless_into(self, dst: Self) -> bool {
        if self.has_inf && !dst.has_inf {
            return false;
        }
        // Every normal value of `self` needs at least `self.frac_bits` fraction bits in `dst`
        // (and when `self` has a larger max exponent or smaller min subnormal exponent, `dst`
        // must cover both).
        let self_min_normal = 1 - self.bias;
        let dst_min_normal = 1 - dst.bias;
        let covers_normals = self.frac_bits <= dst.frac_bits
            && self.max_exp <= dst.max_exp
            && self_min_normal >= dst_min_normal;
        let covers_subnormals = self.min_subnormal_exp >= dst.min_subnormal_exp
            && (self.min_subnormal_exp >= dst_min_normal
                || (self.frac_bits <= dst.frac_bits && self.bias == dst.bias));
        covers_normals && covers_subnormals
    }
}

impl NumericTy {
    /// Parses any primitive numeric type name (`u1`..`u128`, `i1`..`i128`, `usize`, `isize`,
    /// `f8e4m3`, `f8e5m2`, `bf16`, `f16`, `f32`, `f64`, `f128`).
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "isize" => Some(Self::Int(IntTy::Isize)),
            "i8" => Some(Self::Int(IntTy::I8)),
            "i16" => Some(Self::Int(IntTy::I16)),
            "i32" => Some(Self::Int(IntTy::I32)),
            "i64" => Some(Self::Int(IntTy::I64)),
            "i128" => Some(Self::Int(IntTy::I128)),
            "usize" => Some(Self::Uint(UintTy::Usize)),
            "u8" => Some(Self::Uint(UintTy::U8)),
            "u16" => Some(Self::Uint(UintTy::U16)),
            "u32" => Some(Self::Uint(UintTy::U32)),
            "u64" => Some(Self::Uint(UintTy::U64)),
            "u128" => Some(Self::Uint(UintTy::U128)),
            "f16" => Some(Self::Float(FloatTy::F16)),
            "f32" => Some(Self::Float(FloatTy::F32)),
            "f64" => Some(Self::Float(FloatTy::F64)),
            "f128" => Some(Self::Float(FloatTy::F128)),
            _ => {
                if let Some(sf) = SmallFloat::from_name(name) {
                    Some(Self::SmallFloat(sf).canonical())
                } else {
                    SubByteInt::from_name(name).map(Self::SubByteInt)
                }
            }
        }
    }

    /// Canonicalizes `SmallFloat::F16` to `Float(FloatTy::F16)` so `f16` has one canonical form.
    #[inline]
    pub const fn canonical(self) -> Self {
        match self {
            Self::SmallFloat(SmallFloat::F16) => Self::Float(FloatTy::F16),
            Self::Int(_) | Self::Uint(_) | Self::Float(_) | Self::SubByteInt(_)
            | Self::SmallFloat(SmallFloat::Bf16 | SmallFloat::F8E4M3 | SmallFloat::F8E5M2) => self,
        }
    }

    /// Exact logical bit width (`ptr_bits` used only for `isize`/`usize`).
    #[inline]
    pub const fn bit_width(self, ptr_bits: u8) -> u8 {
        match self {
            Self::Int(IntTy::Isize) | Self::Uint(UintTy::Usize) => {
                assert!(matches!(ptr_bits, 8 | 16 | 32 | 64 | 128), "invalid pointer width");
                ptr_bits
            }
            Self::Int(IntTy::I8) | Self::Uint(UintTy::U8) => 8,
            Self::Int(IntTy::I16) | Self::Uint(UintTy::U16) | Self::Float(FloatTy::F16) => 16,
            Self::Int(IntTy::I32) | Self::Uint(UintTy::U32) | Self::Float(FloatTy::F32) => 32,
            Self::Int(IntTy::I64) | Self::Uint(UintTy::U64) | Self::Float(FloatTy::F64) => 64,
            Self::Int(IntTy::I128) | Self::Uint(UintTy::U128) | Self::Float(FloatTy::F128) => 128,
            Self::SubByteInt(sb) => sb.bit_width(),
            Self::SmallFloat(sf) => sf.bit_width(),
        }
    }

    /// Standalone storage size in bytes.
    #[inline]
    pub const fn storage_bytes(self, ptr_bits: u8) -> u32 {
        match self {
            Self::SubByteInt(sb) => sb.storage_bytes(),
            Self::SmallFloat(sf) => sf.storage_bytes(),
            Self::Int(_) | Self::Uint(_) | Self::Float(_) => Cast::<u8, u32>::widen(self.bit_width(ptr_bits)) / 8,
        }
    }

    /// Standalone natural alignment in bytes on 64-bit targets.
    #[inline]
    pub const fn align(self, ptr_bits: u8) -> u32 {
        self.storage_bytes(ptr_bits)
    }

    const fn as_int_bits(self, ptr_bits: u8) -> Option<(u8, bool)> {
        match self {
            Self::Int(_) => Some((self.bit_width(ptr_bits), true)),
            Self::Uint(_) => Some((self.bit_width(ptr_bits), false)),
            Self::SubByteInt(sb) => Some((sb.bit_width(), sb.signed)),
            Self::Float(_) | Self::SmallFloat(_) => None,
        }
    }

    const fn as_float_spec(self) -> Option<FloatSpec> {
        match self {
            Self::Float(f) => Some(FloatSpec::of_std(f)),
            Self::SmallFloat(sf) => Some(FloatSpec::of_small(sf)),
            Self::Int(_) | Self::Uint(_) | Self::SubByteInt(_) => None,
        }
    }
}

/// Classifies a cast from `src` to `dst` on a target with pointer width `ptr_bits` (typically 64).
pub const fn classify_cast(src: NumericTy, dst: NumericTy, ptr_bits: u8) -> CastKind {
    let src = src.canonical();
    let dst = dst.canonical();
    // Validate public width fields even for identity casts.
    let src_int = src.as_int_bits(ptr_bits);
    let dst_int = dst.as_int_bits(ptr_bits);
    if matches!(
        (src, dst),
        (NumericTy::Int(a), NumericTy::Int(b)) if a.code() == b.code()
    ) || matches!(
        (src, dst),
        (NumericTy::Uint(a), NumericTy::Uint(b)) if a.code() == b.code()
    ) || matches!(
        (src, dst),
        (NumericTy::Float(a), NumericTy::Float(b)) if a.code() == b.code()
    ) || matches!(
        (src, dst),
        (NumericTy::SubByteInt(a), NumericTy::SubByteInt(b)) if a.bits == b.bits && a.signed == b.signed
    ) || matches!(
        (src, dst),
        (NumericTy::SmallFloat(a), NumericTy::SmallFloat(b)) if a.code() == b.code()
    ) {
        return CastKind::Identity;
    }

    match (src_int, dst_int) {
        (Some((sb, s_signed)), Some((db, d_signed))) => match (s_signed, d_signed) {
            (false, false) | (true, true) => {
                // usize/isize may have exactly the fixed-width destination's range.
                if sb <= db {
                    CastKind::LosslessWiden
                } else {
                    CastKind::ExplicitNarrow
                }
            }
            // Unsigned `u<sb>` fits losslessly in signed `i<db>` iff `sb < db`.
            (false, true) => {
                if sb < db {
                    CastKind::LosslessWiden
                } else {
                    CastKind::ExplicitSignChange
                }
            }
            // Signed -> unsigned can never represent negative values losslessly.
            (true, false) => CastKind::ExplicitSignChange,
        },
        (None, None) => {
            if let (Some(sf), Some(df)) = (src.as_float_spec(), dst.as_float_spec()) {
                if sf.lossless_into(df) {
                    CastKind::LosslessWiden
                } else {
                    CastKind::ExplicitFloatLossy
                }
            } else {
                unreachable!()
            }
        }
        (Some((sb, s_signed)), None) => {
            if let Some(df) = dst.as_float_spec() {
                // Precision of `df` is `p = frac_bits + 1`.
                // Unsigned `u<sb>`: max = 2^sb - 1 is exact iff `sb <= p` and `sb - 1 <= max_exp`.
                // Signed `i<sb>`: `-(2^(sb-1))` is a power of two (needs `sb - 1 <= max_exp`) and
                // `2^(sb-1) - 1` needs `sb - 1 <= p`.
                let sig_bits = df.frac_bits + 1;
                let needed_sig = if s_signed { sb - 1 } else { sb };
                let needed_exp = Cast::<u8, i32>::widen(sb - 1);
                if needed_sig <= sig_bits && needed_exp <= df.max_exp {
                    CastKind::LosslessWiden
                } else {
                    CastKind::ExplicitIntToFloat
                }
            } else {
                unreachable!()
            }
        }
        (None, Some(_)) => CastKind::ExplicitFloatToInt,
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_sim::{Config, check};

    use super::{CastKind, NumericTy, SmallFloat, SubByteInt, classify_cast};
    use crate::ids::{FloatTy, IntTy, UintTy};
    use crate::print::{DefaultNames, Out, print};
    use crate::tys::{TyKind, Tys};

    struct StrOut(blaze_own::FixedString<16>);
    impl Out for StrOut {
        fn str(&mut self, s: &str) {
            assert!(self.0.try_push_str(s).is_ok(), "printed type exceeds buffer");
        }
    }

    #[test]
    fn full_width_unsigned_max_and_niches() {
        let Some(u127) = SubByteInt::unsigned(127) else { panic!("valid u127 rejected") };
        assert_eq!(u127.max_value(), i128::MAX);
        assert_eq!(u127.niche_count(), 1u128 << 127);
        assert_eq!(SubByteInt::signed(127).map(SubByteInt::max_value), Some(i128::MAX >> 1));
    }

    #[test]
    fn pointer_casts_follow_target_range() {
        let word = NumericTy::Uint(UintTy::Usize);
        let fixed = NumericTy::Uint(UintTy::U32);
        assert_eq!(classify_cast(word, fixed, 32), CastKind::LosslessWiden);
        assert_eq!(classify_cast(fixed, word, 32), CastKind::LosslessWiden);
        assert_eq!(classify_cast(word, fixed, 64), CastKind::ExplicitNarrow);
        assert_eq!(classify_cast(word, NumericTy::Int(IntTy::I32), 32), CastKind::ExplicitSignChange);
        assert!(classify_cast(NumericTy::Int(IntTy::I64), NumericTy::Int(IntTy::Isize), 64).is_lossless());
    }

    #[test]
    #[should_panic(expected = "invalid pointer width")]
    fn zero_width_pointer_cannot_widen_to_float() {
        classify_cast(NumericTy::Uint(UintTy::Usize), NumericTy::Float(FloatTy::F32), 0);
    }

    #[test]
    #[should_panic(expected = "invalid arbitrary integer width")]
    fn invalid_integer_cannot_get_identity_proof() {
        let invalid = SubByteInt { bits: 0, signed: true };
        assert!(!invalid.is_sub_byte());
        let bad = NumericTy::SubByteInt(invalid);
        classify_cast(bad, bad, 64);
    }

    #[test]
    fn sub_byte_int_layout_ranges_niches_and_names() {
        let cases = [
            ("u1", 1, false, 1, 1, 0i128, 1i128, 254u128),
            ("u2", 2, false, 1, 1, 0, 3, 252),
            ("u4", 4, false, 1, 1, 0, 15, 240),
            ("i4", 4, true, 1, 1, -8, 7, 240),
            ("u7", 7, false, 1, 1, 0, 127, 128),
            ("i7", 7, true, 1, 1, -64, 63, 128),
            ("u12", 12, false, 2, 2, 0, 4095, 65536 - 4096),
            ("i12", 12, true, 2, 2, -2048, 2047, 65536 - 4096),
            ("u24", 24, false, 4, 4, 0, (1 << 24) - 1, (1u128 << 32) - (1u128 << 24)),
            ("i24", 24, true, 4, 4, -(1 << 23), (1 << 23) - 1, (1u128 << 32) - (1u128 << 24)),
        ];
        for (name, bits, signed, size, align, min_v, max_v, niche) in cases {
            let sb = SubByteInt::from_name(name).unwrap_or_else(|| panic!("parse {name}"));
            assert_eq!(sb.bit_width(), bits, "{name}");
            assert_eq!(sb.is_signed(), signed, "{name}");
            assert_eq!(sb.storage_bytes(), size, "{name}");
            assert_eq!(sb.align(), align, "{name}");
            assert_eq!(sb.min_value(), min_v, "{name}");
            assert_eq!(sb.max_value(), max_v, "{name}");
            assert_eq!(sb.niche_count(), niche, "{name}");
            assert_eq!(SubByteInt::of_code(sb.code()), Some(sb), "{name}");
            assert_eq!(std::format!("{sb}"), name);
        }

        // Standard widths and malformed spellings must be rejected by SubByteInt::from_name.
        for bad in ["u0", "i0", "u8", "i8", "u16", "i32", "u64", "i128", "u128", "u04", "u256", "f16"] {
            assert_eq!(SubByteInt::from_name(bad), None, "{bad} must not parse as SubByteInt");
        }
    }

    #[test]
    fn small_float_layout_formats_and_names() {
        assert_eq!(SmallFloat::from_name("f16"), Some(SmallFloat::F16));
        assert_eq!(SmallFloat::from_name("bf16"), Some(SmallFloat::Bf16));
        assert_eq!(SmallFloat::from_name("f8e4m3"), Some(SmallFloat::F8E4M3));
        assert_eq!(SmallFloat::from_name("f8e5m2"), Some(SmallFloat::F8E5M2));
        assert_eq!(SmallFloat::from_name("f32"), None);

        assert_eq!((SmallFloat::F16.bit_width(), SmallFloat::F16.storage_bytes(), SmallFloat::F16.align()), (16, 2, 2));
        assert_eq!((SmallFloat::Bf16.bit_width(), SmallFloat::Bf16.storage_bytes(), SmallFloat::Bf16.align()), (16, 2, 2));
        assert_eq!((SmallFloat::F8E4M3.bit_width(), SmallFloat::F8E4M3.storage_bytes(), SmallFloat::F8E4M3.align()), (8, 1, 1));
        assert_eq!((SmallFloat::F8E5M2.bit_width(), SmallFloat::F8E5M2.storage_bytes(), SmallFloat::F8E5M2.align()), (8, 1, 1));
        assert!(!SmallFloat::F8E4M3.has_inf());
        assert!(SmallFloat::F8E5M2.has_inf());
        assert_eq!(SmallFloat::F8E4M3.max_finite_f32(), 448.0);
        assert_eq!(SmallFloat::F8E5M2.max_finite_f32(), 57344.0);
        assert_eq!(SmallFloat::F16.max_finite_f32(), 65504.0);
    }

    #[test]
    fn lossless_widening_and_explicit_narrowing_cast_rules() {
        let u4 = NumericTy::SubByteInt(SubByteInt::U4);
        let i4 = NumericTy::SubByteInt(SubByteInt::I4);
        let u8_ = NumericTy::Uint(UintTy::U8);
        let i8_ = NumericTy::Int(IntTy::I8);
        let f8e4m3 = NumericTy::SmallFloat(SmallFloat::F8E4M3);
        let f8e5m2 = NumericTy::SmallFloat(SmallFloat::F8E5M2);
        let bf16 = NumericTy::SmallFloat(SmallFloat::Bf16);
        let f16 = NumericTy::SmallFloat(SmallFloat::F16);
        let f32_ = NumericTy::Float(FloatTy::F32);

        // Lossless integer widenings
        assert_eq!(classify_cast(u4, u8_, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(u4, i8_, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(i4, i8_, 64), CastKind::LosslessWiden);
        // Explicit narrowing / sign changes
        assert_eq!(classify_cast(u8_, u4, 64), CastKind::ExplicitNarrow);
        assert_eq!(classify_cast(i4, u4, 64), CastKind::ExplicitSignChange);
        assert_eq!(classify_cast(u4, i4, 64), CastKind::ExplicitSignChange);
        // Lossless float widenings
        assert_eq!(classify_cast(f8e4m3, f16, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f8e4m3, bf16, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f8e4m3, f32_, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f8e5m2, f16, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f8e5m2, bf16, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f8e5m2, f32_, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(f16, f32_, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(bf16, f32_, 64), CastKind::LosslessWiden);
        // Lossy float conversions
        assert_eq!(classify_cast(f16, bf16, 64), CastKind::ExplicitFloatLossy);
        assert_eq!(classify_cast(bf16, f16, 64), CastKind::ExplicitFloatLossy);
        assert_eq!(classify_cast(f32_, f8e4m3, 64), CastKind::ExplicitFloatLossy);
        assert_eq!(classify_cast(f8e5m2, f8e4m3, 64), CastKind::ExplicitFloatLossy);
        // Int -> Float lossless for small quantized ints
        assert_eq!(classify_cast(u4, f8e4m3, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(i4, f8e4m3, 64), CastKind::LosslessWiden);
        assert_eq!(classify_cast(u8_, f8e4m3, 64), CastKind::ExplicitIntToFloat);
    }

    #[test]
    fn arena_interning_printing_and_inference_unification() {
        let h = heap();
        let mut tys = Tys::new_in(h.alloc());

        let t_u1 = tys.sub_byte_int(SubByteInt::U1);
        let t_i4 = tys.sub_byte_int(SubByteInt::I4);
        let t_u24 = tys.sub_byte_int(SubByteInt::U24);
        let t_bf16 = tys.small_float(SmallFloat::Bf16);
        let t_e4m3 = tys.small_float(SmallFloat::F8E4M3);
        let t_e5m2 = tys.small_float(SmallFloat::F8E5M2);
        let t_f16 = tys.small_float(SmallFloat::F16);

        // `f16` stays canonically identical to `Ty::float(FloatTy::F16)`!
        assert_eq!(t_f16, crate::ids::Ty::float(FloatTy::F16));
        assert_eq!(tys.ty_kind(t_u1), TyKind::SubByteInt(SubByteInt::U1));
        assert_eq!(tys.ty_kind(t_i4), TyKind::SubByteInt(SubByteInt::I4));
        assert_eq!(tys.ty_kind(t_u24), TyKind::SubByteInt(SubByteInt::U24));
        assert_eq!(tys.ty_kind(t_bf16), TyKind::SmallFloat(SmallFloat::Bf16));
        assert_eq!(tys.ty_kind(t_e4m3), TyKind::SmallFloat(SmallFloat::F8E4M3));
        assert_eq!(tys.ty_kind(t_e5m2), TyKind::SmallFloat(SmallFloat::F8E5M2));

        // Hash-consing deduplicates identical quantized primitives.
        assert_eq!(tys.sub_byte_int(SubByteInt::I4), t_i4);
        assert_eq!(tys.small_float(SmallFloat::Bf16), t_bf16);

        for (ty, expected) in [
            (t_u1, "u1"),
            (t_i4, "i4"),
            (t_u24, "u24"),
            (t_bf16, "bf16"),
            (t_e4m3, "f8e4m3"),
            (t_e5m2, "f8e5m2"),
            (t_f16, "f16"),
        ] {
            let mut out = StrOut(blaze_own::FixedString::new());
            print(&tys, ty.node(), &mut DefaultNames, &mut out);
            assert_eq!(out.0.as_str(), expected);
        }
    }

    #[test]
    fn sim_sub_byte_int_properties() {
        use blaze_sim::Broke;
        check(Config::cases(256), |t| -> Result<(), Broke> {
            let width = t.range(1..128, "bits");
            let bits = u8::try_from(width)
                .map_err(|cause| Broke::Oracle(std::format!("out-of-range width {width}: {cause}")))?;
            let signed = t.coin("signed");
            if matches!(bits, 8 | 16 | 32 | 64) {
                if SubByteInt::new(bits, signed).is_some() {
                    return Err(Broke::Oracle(std::format!("standard width {bits} must be rejected")));
                }
                return Ok(());
            }
            let Some(sb) = SubByteInt::new(bits, signed) else {
                return Err(Broke::Oracle(std::format!("valid arbitrary width {bits} rejected")));
            };
            if SubByteInt::of_code(sb.code()) != Some(sb) {
                return Err(Broke::Oracle(std::format!("code round-trip mismatch for {sb}")));
            }
            if sb.min_value() > sb.max_value() {
                return Err(Broke::Oracle(std::format!("min > max for {sb}")));
            }
            let span = sb.max_value().abs_diff(sb.min_value()) + 1;
            if span != (1u128 << bits) {
                return Err(Broke::Oracle(std::format!("value domain count mismatch for {sb}")));
            }
            if sb.storage_bytes() != sb.align() || !sb.align().is_power_of_two() {
                return Err(Broke::Oracle(std::format!("storage_bytes/align invariant broken for {sb}")));
            }
            Ok(())
        });
    }
}
