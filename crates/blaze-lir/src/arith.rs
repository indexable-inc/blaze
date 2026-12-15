//! LIR's integer arithmetic: what every integer operation without flags gives, by the crate's
//! "Semantics" (a shift masks its amount, division by zero and `sdiv` of `MIN` by -1 trap, a
//! conversion truncates or extends). The one home of it: the reference evaluator
//! ([`crate::eval`], in tests) runs these, and the simplify stage's folding
//! ([`crate::simplify`], in a build) calls the same functions, so a folded constant is by
//! construction what the evaluator gives for every operation and width.
//!
//! Moved out of `eval.rs` unchanged (rule 30: one concept, one home): the evaluator is built
//! only in tests and under its feature, and folding runs in every build.
//!
//! Values are `u128`s holding a `width`-bit integer, the bits above the width zero.

use blaze_own::Int;

use crate::{FloatCond, IntCond, Op, Scalar, Ty};

/// Why a run stopped by a trap.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Trap {
    /// `trap` with its code.
    Code(u32),
    /// A division or remainder by zero.
    DivByZero,
    /// `sdiv` of the type's minimum by -1.
    DivOverflow,
}

pub(crate) const fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        width => (1u128 << width) - 1,
    }
}

pub(crate) const fn sext(value: u128, width: u32) -> i128 {
    let shift = 128 - width;
    ((value << shift) as i128) >> shift
}

const fn smin(width: u32) -> i128 {
    match width {
        128.. => i128::MIN,
        width => -(1i128 << (width - 1)),
    }
}

const fn smax(width: u32) -> i128 {
    match width {
        128.. => i128::MAX,
        width => (1i128 << (width - 1)) - 1,
    }
}

/// The 256-bit product of `a` and `b`: its high and low halves.
const fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    let (a1, a0) = (a >> 64, a & (u64::MAX as u128));
    let (b1, b0) = (b >> 64, b & (u64::MAX as u128));
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let mid = (p00 >> 64) + (p01 & (u64::MAX as u128)) + (p10 & (u64::MAX as u128));
    let low = (p00 & (u64::MAX as u128)) | (mid << 64);
    let high = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (high, low)
}

/// The high half of the `2 * width`-bit product.
fn mulhi(a: u128, b: u128, width: u32, signed: bool) -> u128 {
    if width < 128 {
        let product = match signed {
            true => (sext(a, width) * sext(b, width) >> width) as u128,
            false => (a * b) >> width,
        };
        return product & mask(width);
    }
    let (high, _) = wide_mul(a, b);
    match signed {
        // The signed high half from the unsigned: less `b` where `a` is negative, and `a`
        // where `b` is.
        true => {
            let high = if (a as i128) < 0 { high.wrapping_sub(b) } else { high };
            if (b as i128) < 0 { high.wrapping_sub(a) } else { high }
        }
        false => high,
    }
}

/// A two-operand integer operation of `width` bits; `Err` for a trap.
pub(crate) fn binary(op: Op, a: u128, b: u128, width: u32) -> Result<u128, Trap> {
    let m = mask(width);
    let (sa, sb) = (sext(a, width), sext(b, width));
    let clamp = |value: i128| value.clamp(smin(width), smax(width)) as u128 & m;
    let amount = (b % u128::from(width)) as u32;
    Ok(match op {
        Op::Add => a.wrapping_add(b) & m,
        Op::Sub => a.wrapping_sub(b) & m,
        Op::Mul => a.wrapping_mul(b) & m,
        Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem if b == 0 => return Err(Trap::DivByZero),
        Op::Udiv => a / b,
        Op::Urem => a % b,
        Op::Sdiv if sa == smin(width) && sb == -1 => return Err(Trap::DivOverflow),
        Op::Sdiv => sa.wrapping_div(sb) as u128 & m,
        // `MIN % -1` is 0, as Cranelift's `srem` gives.
        Op::Srem => sa.wrapping_rem(sb) as u128 & m,
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Shl => (a << amount) & m,
        Op::Lshr => a >> amount,
        Op::Ashr => (sa >> amount) as u128 & m,
        Op::Rotl | Op::Rotr if amount == 0 => a,
        Op::Rotl => ((a << amount) | (a >> (width - amount))) & m,
        Op::Rotr => ((a >> amount) | (a << (width - amount))) & m,
        Op::Umulhi => mulhi(a, b, width, false),
        Op::Smulhi => mulhi(a, b, width, true),
        Op::Umin => a.min(b),
        Op::Umax => a.max(b),
        Op::Smin => sa.min(sb) as u128 & m,
        Op::Smax => sa.max(sb) as u128 & m,
        Op::UaddSat => match a.checked_add(b) {
            Some(sum) if sum <= m => sum,
            _ => m,
        },
        Op::UsubSat => a.saturating_sub(b),
        Op::SaddSat if width == 128 => sa.saturating_add(sb) as u128,
        Op::SsubSat if width == 128 => sa.saturating_sub(sb) as u128,
        Op::SaddSat => clamp(sa + sb),
        Op::SsubSat => clamp(sa - sb),
        _ => unreachable!("`binary` is called for the operations above"),
    })
}

/// An overflow operation's value and whether it overflowed.
pub(crate) fn overflow(op: Op, a: u128, b: u128, width: u32) -> (u128, bool) {
    let m = mask(width);
    let (sa, sb) = (sext(a, width), sext(b, width));
    let signed = |exact: Option<i128>| match exact {
        Some(it) => it < smin(width) || it > smax(width),
        None => true,
    };
    match op {
        Op::UaddOverflow => {
            let (sum, carry) = a.overflowing_add(b);
            (sum & m, carry || sum > m)
        }
        Op::UsubOverflow => (a.wrapping_sub(b) & m, a < b),
        Op::UmulOverflow => match a.checked_mul(b) {
            Some(product) => (product & m, product > m),
            None => (a.wrapping_mul(b) & m, true),
        },
        Op::SaddOverflow => (a.wrapping_add(b) & m, signed(sa.checked_add(sb))),
        Op::SsubOverflow => (a.wrapping_sub(b) & m, signed(sa.checked_sub(sb))),
        Op::SmulOverflow => (a.wrapping_mul(b) & m, signed(sa.checked_mul(sb))),
        _ => unreachable!("`overflow` is called for the overflow operations"),
    }
}

pub(crate) fn unary(op: Op, a: u128, width: u32) -> u128 {
    let m = mask(width);
    let spare = 128 - width;
    match op {
        Op::Neg => a.wrapping_neg() & m,
        Op::Not => !a & m,
        Op::Clz => u128::from(a.leading_zeros() - spare),
        Op::Ctz if a == 0 => u128::from(width),
        Op::Ctz => u128::from(a.trailing_zeros()),
        Op::Popcnt => u128::from(a.count_ones()),
        Op::Bswap if width < 16 => a,
        Op::Bswap => a.swap_bytes() >> spare,
        Op::Bitrev => a.reverse_bits() >> spare,
        _ => unreachable!("`unary` is called for the operations above"),
    }
}

pub(crate) fn compare(cond: IntCond, a: u128, b: u128, width: u32) -> bool {
    let (sa, sb) = (sext(a, width), sext(b, width));
    match cond {
        IntCond::Eq => a == b,
        IntCond::Ne => a != b,
        IntCond::Ult => a < b,
        IntCond::Ule => a <= b,
        IntCond::Ugt => a > b,
        IntCond::Uge => a >= b,
        IntCond::Slt => sa < sb,
        IntCond::Sle => sa <= sb,
        IntCond::Sgt => sa > sb,
        IntCond::Sge => sa >= sb,
    }
}

/// `zext`, `sext` or `trunc` of `a`, `from` bits wide, to `to` bits.
pub(crate) fn convert(op: Op, a: u128, from: u32, to: u32) -> u128 {
    match op {
        Op::Sext => sext(a, from) as u128 & mask(to),
        Op::Zext | Op::Trunc => a & mask(to),
        _ => unreachable!("`convert` is called for `zext`, `sext` and `trunc`"),
    }
}

/// The value of `iconst` with the word `word`, of a `width`-bit type: of at most 32 bits, its
/// bits; wider, the word sign-extended (`Op::Iconst`'s rule).
pub(crate) fn iconst_value(word: u32, width: u32) -> u128 {
    let value = match width {
        ..=32 => u128::from(word),
        _ => (word as i32 as i128) as u128,
    };
    value & mask(width)
}

/// The value of `iconst_wide` with the little-endian words `words`, of a `width`-bit type.
pub(crate) fn wide_value(words: &[u32], width: u32) -> u128 {
    let mut value = 0u128;
    for &word in words.iter().rev() {
        value = (value << 32) | u128::from(word);
    }
    value & mask(width)
}

#[inline]
pub(crate) fn low_u32(v: u128) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
fn low_u64(v: u128) -> u64 {
    let b = v.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

/// Saturating `f64 -> u128` matching Rust's `as u128` (`NaN` / negative -> `0`, `>= 2^128` -> `u128::MAX`).
pub(crate) fn f64_to_u128_sat(f: f64) -> u128 {
    let bits = f.to_bits();
    let sign = bits >> 63;
    let exp_bits = (bits >> 52) & 0x7ff;
    let frac = bits & ((1u64 << 52) - 1);
    if (exp_bits == 0x7ff && frac != 0) || sign != 0 {
        return 0;
    }
    if exp_bits >= 1023 + 128 {
        return u128::MAX;
    }
    if exp_bits < 1023 {
        return 0;
    }
    let exp = (exp_bits - 1023).saturate::<u32>();
    let sig = u128::from(frac | (1u64 << 52));
    if exp >= 52 {
        sig << (exp - 52)
    } else {
        sig >> (52 - exp)
    }
}

/// Saturating `f64 -> i128` matching Rust's `as i128` (`NaN` -> `0`, `>= 2^127` -> `i128::MAX`, `<= -2^127` -> `i128::MIN`).
pub(crate) fn f64_to_i128_sat(f: f64) -> i128 {
    let bits = f.to_bits();
    let sign = bits >> 63;
    let exp_bits = (bits >> 52) & 0x7ff;
    let frac = bits & ((1u64 << 52) - 1);
    if (exp_bits == 0x7ff && frac != 0) || exp_bits < 1023 {
        return 0;
    }
    if exp_bits >= 1023 + 127 {
        return if sign != 0 { i128::MIN } else { i128::MAX };
    }
    let exp = (exp_bits - 1023).saturate::<u32>();
    let sig = u128::from(frac | (1u64 << 52));
    let mag = if exp >= 52 {
        sig << (exp - 52)
    } else {
        sig >> (52 - exp)
    };
    let pos = mag.cast_signed();
    if sign != 0 { -pos } else { pos }
}

/// Bit-exact IEEE-754 round-to-nearest-even `u128 -> f64` without 128-bit hardware `UitoFp`.
pub(crate) fn u128_to_f64(v: u128) -> f64 {
    if v <= u128::from(u64::MAX) {
        return low_u64(v) as f64;
    }
    let bits = 128 - v.leading_zeros();
    let shift = bits - 53;
    let sig = low_u64(v >> shift);
    let rem = v & ((1u128 << shift) - 1);
    let half = 1u128 << (shift - 1);
    let round_up = rem > half || (rem == half && (sig & 1) != 0);
    let mut sig_r = sig + u64::from(round_up);
    let mut exp = u64::from(bits - 1) + 1023;
    if sig_r == (1u64 << 53) {
        sig_r >>= 1;
        exp += 1;
    }
    f64::from_bits((exp << 52) | (sig_r & ((1u64 << 52) - 1)))
}

/// Bit-exact IEEE-754 round-to-nearest-even `i128 -> f64`.
#[inline]
pub(crate) fn i128_to_f64(v: i128) -> f64 {
    let mag = u128_to_f64(v.unsigned_abs());
    if v < 0 { -mag } else { mag }
}

/// Bit-exact IEEE-754 round-to-nearest-even `u128 -> f32` without 128-bit hardware `UitoFp`.
pub(crate) fn u128_to_f32(v: u128) -> f32 {
    if v <= u128::from(u64::MAX) {
        return low_u64(v) as f32;
    }
    let bits = 128 - v.leading_zeros();
    let shift = bits - 24;
    let sig = low_u32(v >> shift);
    let rem = v & ((1u128 << shift) - 1);
    let half = 1u128 << (shift - 1);
    let round_up = rem > half || (rem == half && (sig & 1) != 0);
    let mut sig_r = sig + u32::from(round_up);
    let mut exp = (bits - 1) + 127;
    if sig_r == (1u32 << 24) {
        sig_r >>= 1;
        exp += 1;
    }
    f32::from_bits((exp << 23) | (sig_r & ((1u32 << 23) - 1)))
}

/// Bit-exact IEEE-754 round-to-nearest-even `i128 -> f32`.
#[inline]
pub(crate) fn i128_to_f32(v: i128) -> f32 {
    let mag = u128_to_f32(v.unsigned_abs());
    if v < 0 { -mag } else { mag }
}

/// Bit-exact IEEE-754 unary float constant folding (`Fneg`, `Fabs`) for `f32` and `f64`.
#[inline]
pub(crate) fn fold_float_unary(op: Op, ty: Ty, bits: u128) -> Option<u128> {
    if !ty.is_scalar() {
        return None;
    }
    match (ty.elem(), op) {
        (Scalar::F32, Op::Fneg) => Some(u128::from(low_u32(bits) ^ (1u32 << 31))),
        (Scalar::F32, Op::Fabs) => Some(u128::from(low_u32(bits) & !(1u32 << 31))),
        (Scalar::F64, Op::Fneg) => Some(u128::from(low_u64(bits) ^ (1u64 << 63))),
        (Scalar::F64, Op::Fabs) => Some(u128::from(low_u64(bits) & !(1u64 << 63))),
        _ => None,
    }
}

/// Deterministic IEEE-754 binary float constant folding for `f32` and `f64`.
/// Skips NaN-producing ops so NaN payload conventions remain 100% target- and eval-identical.
#[inline]
pub(crate) fn fold_float_binary(op: Op, ty: Ty, a_bits: u128, b_bits: u128) -> Option<u128> {
    if !ty.is_scalar() {
        return None;
    }
    match ty.elem() {
        Scalar::F32 => {
            let (au, bu) = (low_u32(a_bits), low_u32(b_bits));
            if op == Op::Fcopysign {
                let sign = 1u32 << 31;
                return Some(u128::from((au & !sign) | (bu & sign)));
            }
            let (fa, fb) = (f32::from_bits(au), f32::from_bits(bu));
            if fa.is_nan() || fb.is_nan() {
                return None;
            }
            let r = match op {
                Op::Fadd => fa + fb,
                Op::Fsub => fa - fb,
                Op::Fmul => fa * fb,
                Op::Fdiv => fa / fb,
                Op::FminNum | Op::Fminimum if fa != 0.0 || fb != 0.0 => fa.min(fb),
                Op::FmaxNum | Op::Fmaximum if fa != 0.0 || fb != 0.0 => fa.max(fb),
                _ => return None,
            };
            (!r.is_nan()).then(|| u128::from(r.to_bits()))
        }
        Scalar::F64 => {
            let (au, bu) = (low_u64(a_bits), low_u64(b_bits));
            if op == Op::Fcopysign {
                let sign = 1u64 << 63;
                return Some(u128::from((au & !sign) | (bu & sign)));
            }
            let (fa, fb) = (f64::from_bits(au), f64::from_bits(bu));
            if fa.is_nan() || fb.is_nan() {
                return None;
            }
            let r = match op {
                Op::Fadd => fa + fb,
                Op::Fsub => fa - fb,
                Op::Fmul => fa * fb,
                Op::Fdiv => fa / fb,
                Op::FminNum | Op::Fminimum if fa != 0.0 || fb != 0.0 => fa.min(fb),
                Op::FmaxNum | Op::Fmaximum if fa != 0.0 || fb != 0.0 => fa.max(fb),
                _ => return None,
            };
            (!r.is_nan()).then(|| u128::from(r.to_bits()))
        }
        _ => None,
    }
}

/// Bit-exact IEEE-754 float comparison constant folding across all 16 [`FloatCond`] predicates
/// (including `NaN`, `-0.0`, `+0.0`, and `±Inf`).
#[inline]
pub(crate) fn fold_float_cmp(cond: FloatCond, ty: Ty, a_bits: u128, b_bits: u128) -> Option<bool> {
    if !ty.is_scalar() {
        return None;
    }
    let (unordered, ord_eq, ord_lt, ord_gt) = match ty.elem() {
        Scalar::F32 => {
            let (fa, fb) = (f32::from_bits(low_u32(a_bits)), f32::from_bits(low_u32(b_bits)));
            (fa.is_nan() || fb.is_nan(), fa == fb, fa < fb, fa > fb)
        }
        Scalar::F64 => {
            let (fa, fb) = (f64::from_bits(low_u64(a_bits)), f64::from_bits(low_u64(b_bits)));
            (fa.is_nan() || fb.is_nan(), fa == fb, fa < fb, fa > fb)
        }
        _ => return None,
    };
    Some(match cond {
        FloatCond::False => false,
        FloatCond::True => true,
        FloatCond::Ord => !unordered,
        FloatCond::Uno => unordered,
        FloatCond::Oeq => !unordered && ord_eq,
        FloatCond::Ogt => !unordered && ord_gt,
        FloatCond::Oge => !unordered && (ord_gt || ord_eq),
        FloatCond::Olt => !unordered && ord_lt,
        FloatCond::Ole => !unordered && (ord_lt || ord_eq),
        FloatCond::One => !unordered && !ord_eq,
        FloatCond::Ueq => unordered || ord_eq,
        FloatCond::Ugt => unordered || ord_gt,
        FloatCond::Uge => unordered || ord_gt || ord_eq,
        FloatCond::Ult => unordered || ord_lt,
        FloatCond::Ule => unordered || ord_lt || ord_eq,
        FloatCond::Une => unordered || !ord_eq,
    })
}

/// Bit-exact IEEE-754 constant folding for `UitoFp`, `SitoFp`, `Fpext`, `Fptrunc`, `FptoUi`,
/// `FptoSi`, and scalar `Bitcast`, matching [`crate::eval`] bit-for-bit (Rule 30: one home shared
/// by `prop.rs` and `egraph.rs`).
///
/// Skips `NaN` payloads on `Fpext`/`Fptrunc` so target quietening conventions remain identical.
#[inline]
pub(crate) fn fold_float_convert(
    op: Op,
    from_ty: Ty,
    to_ty: Ty,
    ptr_bits: u32,
    a_bits: u128,
) -> Option<u128> {
    if !from_ty.is_scalar() || !to_ty.is_scalar() {
        return None;
    }
    match op {
        Op::UitoFp => {
            if !from_ty.is_int() || !to_ty.is_float() {
                return None;
            }
            let v = a_bits & mask(from_ty.bits(ptr_bits));
            match to_ty.elem() {
                Scalar::F32 => Some(u128::from(u128_to_f32(v).to_bits())),
                Scalar::F64 => Some(u128::from(u128_to_f64(v).to_bits())),
                _ => None,
            }
        }
        Op::SitoFp => {
            if !from_ty.is_int() || !to_ty.is_float() {
                return None;
            }
            let from_w = from_ty.bits(ptr_bits);
            let sv = sext(a_bits & mask(from_w), from_w);
            match to_ty.elem() {
                Scalar::F32 => Some(u128::from(i128_to_f32(sv).to_bits())),
                Scalar::F64 => Some(u128::from(i128_to_f64(sv).to_bits())),
                _ => None,
            }
        }
        Op::Fpext => match (from_ty.elem(), to_ty.elem()) {
            (Scalar::F32, Scalar::F64) => {
                let f = f32::from_bits(low_u32(a_bits));
                (!f.is_nan()).then(|| u128::from((f as f64).to_bits()))
            }
            _ => None,
        },
        Op::Fptrunc => match (from_ty.elem(), to_ty.elem()) {
            (Scalar::F64, Scalar::F32) => {
                let f = f64::from_bits(low_u64(a_bits));
                (!f.is_nan()).then(|| u128::from((f as f32).to_bits()))
            }
            _ => None,
        },
        Op::FptoUi => {
            if !from_ty.is_float() || !to_ty.is_int() {
                return None;
            }
            let to_w = to_ty.bits(ptr_bits);
            let f = match from_ty.elem() {
                Scalar::F32 => f32::from_bits(low_u32(a_bits)) as f64,
                Scalar::F64 => f64::from_bits(low_u64(a_bits)),
                _ => return None,
            };
            Some(f64_to_u128_sat(f).min(mask(to_w)))
        }
        Op::FptoSi => {
            if !from_ty.is_float() || !to_ty.is_int() {
                return None;
            }
            let to_w = to_ty.bits(ptr_bits);
            let m = mask(to_w);
            let smax = (m >> 1).cast_signed();
            let smin = -smax - 1;
            let f = match from_ty.elem() {
                Scalar::F32 => f32::from_bits(low_u32(a_bits)) as f64,
                Scalar::F64 => f64::from_bits(low_u64(a_bits)),
                _ => return None,
            };
            Some(f64_to_i128_sat(f).clamp(smin, smax).cast_unsigned() & m)
        }
        Op::Bitcast => {
            if from_ty.is_ptr() || to_ty.is_ptr() {
                return None;
            }
            let from_ok = from_ty.is_int() || matches!(from_ty.elem(), Scalar::F32 | Scalar::F64);
            let to_ok = to_ty.is_int() || matches!(to_ty.elem(), Scalar::F32 | Scalar::F64);
            let bits = to_ty.bits(ptr_bits);
            if !from_ok || !to_ok || from_ty.bits(ptr_bits) != bits {
                return None;
            }
            Some(a_bits & mask(bits))
        }
        _ => None,
    }
}
