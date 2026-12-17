//! Soft IEEE 754 arithmetic shared by folding and both LIR execution engines.
//! All four binary formats use integer significands and one rounding step.
//!
//! Rounding is IEEE 754's roundTiesToEven, as the pinned library states for Rust's floats
//! (core/src/primitive_docs.rs, `f32`): "When a primitive operation (addition, subtraction,
//! multiplication, or division) is performed on this type, the result is rounded according to
//! the roundTiesToEven direction defined in IEEE 754-2008. ... If the result of a sum exactly
//! equals zero, the outcome is +0.0 unless both arguments were negative, then it is -0.0.
//! Subtraction `a - b` is regarded as a sum `a + (-b)`."
//!
//! An arithmetic NaN result is the "Preferred NaN" of the same file ("The quiet bit is set and the payload
//! is all-zero"), with the sign clear: Rust and LLVM leave which NaN an operation gives open,
//! so a harness compares NaNs by class (`eval::agree`), never by bits.
//!
//! Every value is unpacked to `m * 2^e` (`m` an integer with the implicit bit, `e` the
//! exponent of its lowest bit), computed exactly or with a sticky bit, and packed by one
//! rounding ([`round_pack`]). No loop runs more than the format's exponent range of steps
//! (`frem` of `f128`: at most 32,766); nothing recurses.

use super::{FloatBinary, FloatOp, FloatUnary, float_op, mask as low, sext, wide_mul};
use crate::{FloatCond, Op, Ty};

/// An IEEE 754 binary interchange format: its exponent and fraction field widths.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Format {
    exp: u32,
    frac: u32,
}

// Field widths, significand lengths and shift counts here are at most 256,
// and biased exponents have at most 15 bits. All fit signed exponent math.
const fn exponent_term(bits: u32) -> i32 {
    i32::from_ne_bytes(bits.to_ne_bytes())
}

impl Format {
    /// The format of a scalar float type, or `None` for any other type.
    pub(crate) const fn of(ty: Ty) -> Option<Format> {
        if !ty.is_scalar() {
            return None;
        }
        match ty.elem().float_format() {
            Some(format) => Some(Format { exp: format.exp_bits, frac: format.frac_bits }),
            None => None,
        }
    }

    const fn width(self) -> u32 {
        1 + self.exp + self.frac
    }

    const fn bias(self) -> i32 {
        (1 << (self.exp - 1)) - 1
    }

    const fn sign(self) -> u128 {
        1 << (self.width() - 1)
    }

    const fn signed(self, negative: bool) -> u128 {
        match negative {
            true => self.sign(),
            false => 0,
        }
    }

    const fn inf(self, negative: bool) -> u128 {
        self.signed(negative) | (low(self.exp) << self.frac)
    }

    /// The preferred NaN: quiet bit set, payload zero, sign clear.
    pub(crate) const fn nan(self) -> u128 {
        (low(self.exp) << self.frac) | (1 << (self.frac - 1))
    }

    /// The exponent of a subnormal's lowest bit, which is also the smallest normal's.
    const fn tiny(self) -> i32 {
        1 - self.bias() - exponent_term(self.frac)
    }

    pub(crate) fn is_nan(self, bits: u128) -> bool {
        matches!(self.unpack(bits).1, Class::Nan)
    }

    fn unpack(self, bits: u128) -> (bool, Class) {
        let bits = bits & low(self.width());
        let negative = bits & self.sign() != 0;
        let biased = (bits >> self.frac) & low(self.exp);
        let fraction = bits & low(self.frac);
        let class = match (biased, fraction) {
            (b, 0) if b == low(self.exp) => Class::Inf,
            (b, _) if b == low(self.exp) => Class::Nan,
            (0, 0) => Class::Zero,
            (0, f) => Class::Finite { m: f, e: self.tiny() },
            (b, f) => Class::Finite {
                m: f | (1 << self.frac),
                e: exponent_term(crate::arith::low_u32(b)) - self.bias() - exponent_term(self.frac),
            },
        };
        (negative, class)
    }

    /// `bits` with its sign cleared, as a key that orders magnitudes.
    const fn magnitude(self, bits: u128) -> u128 {
        bits & low(self.width() - 1)
    }

    /// A key ordering every non-NaN value of the format, -0 and +0 equal.
    const fn key(self, bits: u128) -> i128 {
        let magnitude = i128::from_ne_bytes(self.magnitude(bits).to_ne_bytes());
        match bits & self.sign() != 0 {
            true => -magnitude,
            false => magnitude,
        }
    }
}

/// What a float's bits hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    Nan,
    Inf,
    Zero,
    /// `m * 2^e`, `m` nonzero.
    Finite { m: u128, e: i32 },
}

/// `m >> s`, with the last bit shifted out (the round bit) and whether any below it, or
/// `sticky`, was set.
const fn shr_round(m: u128, s: u32, sticky: bool) -> (u128, bool, bool) {
    match s {
        0 => (m, false, sticky),
        1..=127 => (m >> s, (m >> (s - 1)) & 1 == 1, sticky || m & low(s - 1) != 0),
        128 => (0, m >> 127 == 1, sticky || m & low(127) != 0),
        129.. => (0, false, sticky || m != 0),
    }
}

/// `m >> s` with every bit shifted out jammed into the lowest bit.
const fn shr_jam(m: u128, s: u32) -> u128 {
    match s {
        0 => m,
        1..=127 => (m >> s) | if m & low(s) != 0 { 1 } else { 0 },
        128.. => if m != 0 { 1 } else { 0 },
    }
}

/// The bit length of `m`.
const fn bit_len(m: u128) -> u32 {
    128 - m.leading_zeros()
}

/// `(-1)^negative * (m + t) * 2^e` rounded to nearest, ties to even, in `format`, where
/// `0 <= t < 1` and `t > 0` exactly when `sticky`. A caller passes `sticky` only with `m` of
/// more than the format's precision plus one bits, so the rounding shifts right by at least
/// two and `t` lies below the round bit.
fn round_pack(format: Format, negative: bool, m: u128, e: i32, sticky: bool) -> u128 {
    let sign = format.signed(negative);
    let n = bit_len(m);
    if n == 0 {
        // `0 < t < 1` times `2^e`: no caller makes it (`m` is nonzero whenever `sticky` is).
        return sign;
    }
    let lead = e + exponent_term(n) - 1;
    let emin = 1 - format.bias();
    // The exponent of the result's lowest bit: the precision below the leading bit, or the
    // subnormals' fixed quantum.
    let mut q = lead.max(emin) - exponent_term(format.frac);
    let (mut m, round, sticky) = match q > e {
        true => shr_round(m, q.abs_diff(e), sticky),
        false => {
            // At most `frac + 1` bits after the shift: `q >= lead - frac`.
            (m << e.abs_diff(q), false, sticky)
        }
    };
    if round && (sticky || m & 1 == 1) {
        m += 1;
    }
    if m >> (format.frac + 1) != 0 {
        // Rounded up to `2^(frac+1)`: exact after one shift.
        m >>= 1;
        q += 1;
    }
    if m >> format.frac == 0 {
        // A subnormal, or zero: the exponent field is 0 (a subnormal rounded up to the
        // smallest normal has bit `frac` set and is packed below).
        return sign | m;
    }
    let biased = q + exponent_term(format.frac) + format.bias();
    if biased >= (1i32 << format.exp) - 1 {
        // "If the true value's magnitude is >= MAX + 2^(MAX_EXP - MANTISSA_DIGITS - 1), the
        // result is inf or -inf (preserving the true value's sign)."
        return format.inf(negative);
    }
    sign | (u128::from(biased.unsigned_abs()) << format.frac) | (m & low(format.frac))
}

/// `a + b` (`b`'s sign already flipped for a subtraction).
fn add(format: Format, a: u128, b: u128) -> u128 {
    let ((sa, ca), (sb, cb)) = (format.unpack(a), format.unpack(b));
    match (ca, cb) {
        (Class::Nan, _) | (_, Class::Nan) => format.nan(),
        // "inf - inf" is invalid: NaN.
        (Class::Inf, Class::Inf) if sa != sb => format.nan(),
        (Class::Inf, _) => format.inf(sa),
        (_, Class::Inf) => format.inf(sb),
        (Class::Zero, Class::Zero) => format.signed(sa && sb),
        (Class::Zero, _) => b & low(format.width()),
        (_, Class::Zero) => a & low(format.width()),
        (Class::Finite { m: ma, e: ea }, Class::Finite { m: mb, e: eb }) => {
            // The larger magnitude first: a larger exponent is a larger value (a value with an
            // exponent above the subnormals' is normal, so above every value of a smaller one).
            let ((sx, mx, ex), (sy, my, ey)) = match (ea, ma) >= (eb, mb) {
                true => ((sa, ma, ea), (sb, mb, eb)),
                false => ((sb, mb, eb), (sa, ma, ea)),
            };
            // Three guard bits, the smaller aligned with what falls off jammed in. With an
            // alignment of two or more the result keeps at least `frac + 3` bits, so the jam
            // lies below the round bit; with less nothing is jammed and the sum is exact.
            let (mx, my) = (mx << 3, shr_jam(my << 3, ex.abs_diff(ey)));
            let m = match sx == sy {
                true => mx + my,
                false => mx - my,
            };
            match m {
                // An exact zero of a sum of opposite signs is +0.
                0 => 0,
                m => round_pack(format, sx, m, ex - 3, false),
            }
        }
    }
}

/// Retain the leading 128 bits of the product or fused sum, plus a sticky bit.
fn round_wide(format: Format, negative: bool, hi: u128, lo: u128, e: i32) -> u128 {
    match bit_len(hi) {
        0 => round_pack(format, negative, lo, e, false),
        128 => round_pack(format, negative, hi, e + 128, lo != 0),
        k => {
            let m = (lo >> k) | (hi << (128 - k));
            round_pack(format, negative, m, e + exponent_term(k), lo & low(k) != 0)
        }
    }
}

fn mul(format: Format, a: u128, b: u128) -> u128 {
    let ((sa, ca), (sb, cb)) = (format.unpack(a), format.unpack(b));
    let negative = sa != sb;
    match (ca, cb) {
        (Class::Nan, _) | (_, Class::Nan) => format.nan(),
        (Class::Inf, Class::Zero) | (Class::Zero, Class::Inf) => format.nan(),
        (Class::Inf, _) | (_, Class::Inf) => format.inf(negative),
        (Class::Zero, _) | (_, Class::Zero) => format.signed(negative),
        (Class::Finite { m: ma, e: ea }, Class::Finite { m: mb, e: eb }) => {
            let (hi, lo) = wide_mul(ma, mb);
            round_wide(format, negative, hi, lo, ea + eb)
        }
    }
}

fn div(format: Format, a: u128, b: u128) -> u128 {
    let ((sa, ca), (sb, cb)) = (format.unpack(a), format.unpack(b));
    let negative = sa != sb;
    match (ca, cb) {
        (Class::Nan, _) | (_, Class::Nan) => format.nan(),
        (Class::Inf, Class::Inf) | (Class::Zero, Class::Zero) => format.nan(),
        (Class::Inf, _) | (_, Class::Zero) => format.inf(negative),
        (_, Class::Inf) | (Class::Zero, _) => format.signed(negative),
        (Class::Finite { m: ma, e: ea }, Class::Finite { m: mb, e: eb }) => {
            // Both significands with their leading bit at bit 116, so `a / b` is in (1/2, 2)
            // and the remainder, below `2 b`, shifted once stays below 2^118.
            const LEAD: u32 = 116;
            let (sha, shb) = (LEAD + 1 - bit_len(ma), LEAD + 1 - bit_len(mb));
            let (a, b) = (ma << sha, mb << shb);
            // `frac + 4` quotient bits: `frac + 3` or `frac + 4` significant, two or more below
            // the precision, then the remainder as the sticky bit.
            let steps = format.frac + 4;
            let (mut q, mut r) = (0u128, a);
            for _ in 0..steps {
                q <<= 1;
                if r >= b {
                    r -= b;
                    q |= 1;
                }
                r <<= 1;
            }
            let e = ea - exponent_term(sha) - (eb - exponent_term(shb)) - (exponent_term(steps) - 1);
            round_pack(format, negative, q, e, r != 0)
        }
    }
}

/// `a % b`, C's `fmod` (Rust's `%` on floats; LLVM's `frem`): `a - n b` for `n` the quotient
/// rounded toward zero, which is exact, with `a`'s sign.
fn rem(format: Format, a: u128, b: u128) -> u128 {
    let ((sa, ca), (_, cb)) = (format.unpack(a), format.unpack(b));
    match (ca, cb) {
        (Class::Nan, _) | (_, Class::Nan) | (Class::Inf, _) | (_, Class::Zero) => format.nan(),
        (Class::Zero, _) | (_, Class::Inf) => a & low(format.width()),
        (Class::Finite { m: ma, e: ea }, Class::Finite { m: mb, e: eb }) => {
            if (ea, ma) < (eb, mb) {
                // `|a| < |b|`: `n` is 0.
                return a & low(format.width());
            }
            // `ea >= eb` here (a larger exponent is a larger magnitude). `(ma * 2^(ea-eb)) mod
            // mb`, one doubling at a time; `r < mb < 2^113`, so `r << 1` never overflows.
            let mut r = ma % mb;
            for _ in 0..ea.abs_diff(eb) {
                r = (r << 1) % mb;
            }
            match r {
                0 => format.signed(sa),
                r => round_pack(format, sa, r, eb, false),
            }
        }
    }
}

/// Two-operand float operation `op` on values of scalar float type `ty`, given and returned as
/// their bits (the type's width, higher bits ignored on the way in and zero on the way out):
/// `fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fmin_num`, `fmax_num`, `fminimum`, `fmaximum`
/// and `fcopysign`, by IEEE 754 with roundTiesToEven. When LIR permits either
/// zero, both execution engines choose -0 for minNum and +0 for maxNum.
pub(crate) fn float_bin(op: Op, ty: Ty, a: u128, b: u128) -> Result<u128, &'static str> {
    let Some(format) = Format::of(ty) else {
        return Err("a two-operand float operation on a type that is not a scalar float");
    };
    let sign = format.sign();
    let (a, b) = (a & low(format.width()), b & low(format.width()));
    let nan = |x: u128| format.is_nan(x);
    let Some(FloatOp::Binary(binary)) = float_op(op) else {
        return Err("this operation as a two-operand float operation");
    };
    Ok(match binary {
        FloatBinary::Fadd => add(format, a, b),
        FloatBinary::Fsub => add(format, a, b ^ sign),
        FloatBinary::Fmul => mul(format, a, b),
        FloatBinary::Fdiv => div(format, a, b),
        FloatBinary::Frem => rem(format, a, b),
        FloatBinary::FminNum | FloatBinary::FmaxNum | FloatBinary::Fminimum | FloatBinary::Fmaximum => {
            let number = matches!(binary, FloatBinary::FminNum | FloatBinary::FmaxNum);
            let (na, nb) = (nan(a), nan(b));
            if number && na != nb {
                return Ok(if na { b } else { a });
            }
            if na || nb {
                return Ok(format.nan());
            }
            let min = matches!(binary, FloatBinary::FminNum | FloatBinary::Fminimum);
            let (ka, kb) = (format.key(a), format.key(b));
            if ka == kb {
                let negative = a & sign != 0;
                return Ok(if negative == min { a } else { b });
            }
            if (ka < kb) == min { a } else { b }
        }
        // "Non-arithmetic": the magnitude of `a`, the sign of `b`, a NaN's payload kept.
        FloatBinary::Fcopysign => (a & !sign) | (b & sign),
    })
}

/// `fcmp cond` of `a` and `b`, of scalar float type `ty`: an ordered condition is false and an
/// unordered one true when either is NaN; -0 equals +0.
pub(crate) fn float_cmp(cond: FloatCond, ty: Ty, a: u128, b: u128) -> Result<bool, &'static str> {
    let Some(format) = Format::of(ty) else {
        return Err("an `fcmp` of a type that is not a scalar float");
    };
    let nan = |x: u128| format.is_nan(x);
    let uno = nan(a) || nan(b);
    let (ka, kb) = (format.key(a & low(format.width())), format.key(b & low(format.width())));
    Ok(match cond {
        FloatCond::False => false,
        FloatCond::Oeq => !uno && ka == kb,
        FloatCond::Ogt => !uno && ka > kb,
        FloatCond::Oge => !uno && ka >= kb,
        FloatCond::Olt => !uno && ka < kb,
        FloatCond::Ole => !uno && ka <= kb,
        FloatCond::One => !uno && ka != kb,
        FloatCond::Ord => !uno,
        FloatCond::Uno => uno,
        FloatCond::Ueq => uno || ka == kb,
        FloatCond::Ugt => uno || ka > kb,
        FloatCond::Uge => uno || ka >= kb,
        FloatCond::Ult => uno || ka < kb,
        FloatCond::Ule => uno || ka <= kb,
        FloatCond::Une => uno || ka != kb,
        FloatCond::True => true,
    })
}

/// `fpext` or `fptrunc` of `a` from scalar float type `from` to
/// `to`: exact when widening, rounded to nearest, ties to even when narrowing (Rust's `as`
/// between floats); an infinity stays one, a NaN becomes the preferred NaN.
pub(crate) fn float_convert(op: Op, from: Ty, to: Ty, a: u128) -> Result<u128, &'static str> {
    if !matches!(op, Op::Fpext | Op::Fptrunc) {
        return Err("expected a float extension or truncation");
    }
    let (Some(source), Some(target)) = (Format::of(from), Format::of(to)) else {
        return Err("a float conversion from or to a type that is not a scalar float");
    };
    if (op == Op::Fpext && source.width() >= target.width())
        || (op == Op::Fptrunc && source.width() <= target.width())
    {
        return Err("a float conversion whose width change disagrees with its operation");
    }
    let (negative, class) = source.unpack(a);
    Ok(match class {
        Class::Nan => target.nan(),
        Class::Inf => target.inf(negative),
        Class::Zero => target.signed(negative),
        Class::Finite { m, e } => round_pack(target, negative, m, e, false),
    })
}

/// Align a nonzero significand to the common FMA exponent. Its leading bit lands at
/// or below bit 254, leaving room for the addition carry. Jam discarded bits into bit 0.
fn align_fma(hi: u128, lo: u128, shift: i32) -> (u128, u128) {
    match shift {
        128.. => (lo << (shift - 128), 0),
        1..=127 => ((hi << shift) | (lo >> (128 - shift)), lo << shift),
        0 => (hi, lo),
        -127..=-1 => (hi >> -shift, (hi << (128 + shift)) | shr_jam(lo, shift.unsigned_abs())),
        ..=-128 => (0, shr_jam(hi, shift.unsigned_abs() - 128) | u128::from(lo != 0)),
    }
}

/// One rounding of the exact product plus the addend, including when the product
/// alone would overflow, underflow, or lose all significant bits of the final value.
fn fused(format: Format, a: u128, b: u128, c: u128) -> u128 {
    let ((sa, ca), (sb, cb), (sc, cc)) = (format.unpack(a), format.unpack(b), format.unpack(c));
    let (Class::Finite { m: ma, e: ea }, Class::Finite { m: mb, e: eb }) = (ca, cb) else {
        // Zero, infinity and NaN products have no rounding error.
        return add(format, mul(format, a, b), c);
    };
    let (mc, ec) = match cc {
        Class::Nan => return format.nan(),
        Class::Inf => return format.inf(sc),
        Class::Zero => return mul(format, a, b),
        Class::Finite { m, e } => (m, e),
    };
    let (hi, lo) = wide_mul(ma, mb);
    let n = if hi == 0 { bit_len(lo) } else { 128 + bit_len(hi) };
    let ep = ea + eb;
    let e = (ep + exponent_term(n)).max(ec + exponent_term(bit_len(mc))) - 255;
    // At most 226 product bits and 113 addend bits. For leading exponents within
    // one bit, both fit exactly even through total cancellation. Otherwise at most
    // one leading bit cancels and a jammed bit stays strictly below the round bit.
    let product = align_fma(hi, lo, ep - e);
    let addend = align_fma(0, mc, ec - e);
    let sp = sa != sb;
    let (negative, hi, lo) = if sp == sc {
        let (lo, carry) = product.1.overflowing_add(addend.1);
        (sp, product.0 + addend.0 + u128::from(carry), lo)
    } else {
        if product == addend {
            return 0;
        }
        let (sign, x, y) = if product > addend { (sp, product, addend) } else { (sc, addend, product) };
        let (lo, borrow) = x.1.overflowing_sub(y.1);
        (sign, x.0 - y.0 - u128::from(borrow), lo)
    };
    round_wide(format, negative, hi, lo, e)
}

/// FMA requires fusion. For Fmuladd the reference answer is unique only if both
/// permitted evaluations agree. Both paths already canonicalize arithmetic NaNs.
pub(crate) fn float_ternary(op: Op, ty: Ty, a: u128, b: u128, c: u128) -> Result<u128, &'static str> {
    if !matches!(op, Op::Fma | Op::Fmuladd) {
        return Err("expected a fused or optionally fused multiply-add");
    }
    let format = Format::of(ty).ok_or("a multiply-add on a type that is not a scalar float")?;
    let result = fused(format, a, b, c);
    if op == Op::Fmuladd && result != add(format, mul(format, a, b), c) {
        return Err("an `fmuladd` whose fused and unfused results differ: LIR leaves which open");
    }
    Ok(result)
}

/// Saturated result and whether the truncated integer met the `in_range` promise.
/// Compare integer magnitudes without rounding an endpoint into the source format.
pub(crate) fn float_to_int(op: Op, from: Ty, bits: u128, width: u32) -> Result<(u128, bool), &'static str> {
    if !matches!(op, Op::FptoUi | Op::FptoSi) || !(1..=128).contains(&width) {
        return Err("invalid float-to-integer conversion");
    }
    let (negative, class) = Format::of(from).ok_or("expected scalar float")?.unpack(bits);
    let mask = low(width);
    let limit = match (op == Op::FptoSi, negative) {
        (true, true) => 1u128 << (width - 1),
        (true, false) => mask >> 1,
        (false, true) => 0,
        (false, false) => mask,
    };
    let magnitude = match class {
        Class::Nan => return Ok((0, false)),
        Class::Zero => return Ok((0, true)),
        Class::Inf => None,
        Class::Finite { m, e } if e < 0 => Some(shr_round(m, e.unsigned_abs(), false).0),
        Class::Finite { m, e } if bit_len(m) + e.unsigned_abs() <= 128 => Some(m << e),
        Class::Finite { .. } => None,
    };
    let valid = magnitude.is_some_and(|m| m <= limit);
    let m = magnitude.unwrap_or(limit).min(limit);
    Ok((if negative { m.wrapping_neg() & mask } else { m }, valid))
}

/// Round the original integer directly, avoiding double rounding through f32/f64.
pub(crate) fn int_to_float(op: Op, bits: u128, width: u32, to: Ty) -> Result<u128, &'static str> {
    if !matches!(op, Op::UitoFp | Op::SitoFp) || !(1..=128).contains(&width) {
        return Err("invalid integer-to-float conversion");
    }
    let format = Format::of(to).ok_or("expected scalar float")?;
    let (negative, magnitude) = if op == Op::SitoFp {
        let value = sext(bits, width);
        (value < 0, value.unsigned_abs())
    } else {
        (false, bits & low(width))
    };
    Ok(round_pack(format, negative, magnitude, 0, false))
}

/// Digit-by-digit square root. Each input bit pair contributes one root bit.
/// After making the exponent even, append zero pairs for two guard bits beyond
/// the target precision. The remainder stays below twice the root plus one.
fn sqrt(format: Format, mut m: u128, e: i32) -> u128 {
    m <<= e & 1;
    let pairs = crate::arith::ceil_div_u32(bit_len(m), 2);
    let digits = format.frac + 3;
    let mut root = 0u128;
    let mut rem = 0u128;
    for i in 0..digits {
        rem <<= 2;
        if i < pairs {
            rem |= (m >> (2 * (pairs - 1 - i))) & 3;
        }
        let trial = (root << 2) | 1;
        root <<= 1;
        if rem >= trial {
            rem -= trial;
            root |= 1;
        }
    }
    round_pack(format, false, root, (e >> 1) - exponent_term(digits - pairs), rem != 0)
}

pub(crate) fn float_unary(op: Op, ty: Ty, a: u128) -> Result<u128, &'static str> {
    let format = Format::of(ty).ok_or("expected scalar float")?;
    let Some(FloatOp::Unary(kind)) = float_op(op) else {
        return Err("expected a unary float operation");
    };
    let a = a & low(format.width());
    let (negative, class) = format.unpack(a);
    enum Round { Down, Up, NearestEven, NearestAway, TowardZero }
    let round = match kind {
        // Sign operations preserve NaN payloads and the signaling bit.
        FloatUnary::Fneg => return Ok(a ^ format.sign()),
        FloatUnary::Fabs => return Ok(format.magnitude(a)),
        FloatUnary::Sqrt => return Ok(match class {
            Class::Zero => a,
            Class::Nan => format.nan(),
            Class::Inf | Class::Finite { .. } if negative => format.nan(),
            Class::Inf => a,
            Class::Finite { m, e } => sqrt(format, m, e),
        }),
        FloatUnary::Floor => Round::Down,
        FloatUnary::Ceil => Round::Up,
        FloatUnary::Nearest => Round::NearestEven,
        FloatUnary::Fround => Round::NearestAway,
        FloatUnary::Ftrunc => Round::TowardZero,
    };
    let (m, e) = match class {
        Class::Nan => return Ok(format.nan()),
        Class::Zero | Class::Inf => return Ok(a),
        Class::Finite { e, .. } if e >= 0 => return Ok(a),
        Class::Finite { m, e } => (m, e),
    };
    let (whole, half, sticky) = shr_round(m, e.unsigned_abs(), false);
    let increment = match round {
        Round::Down => negative && (half || sticky),
        Round::Up => !negative && (half || sticky),
        Round::NearestEven => half && (sticky || whole & 1 != 0),
        Round::NearestAway => half,
        Round::TowardZero => false,
    };
    Ok(round_pack(format, negative, whole + u128::from(increment), 0, false))
}

#[test]
fn conversion_requires_a_strict_width_change_in_the_requested_direction() {
    assert!(float_convert(Op::Fpext, Ty::F64, Ty::F32, 0).is_err());
    assert!(float_convert(Op::Fptrunc, Ty::F16, Ty::F128, 0).is_err());
    for op in [Op::Fpext, Op::Fptrunc] {
        assert!(float_convert(op, Ty::F32, Ty::F32, 0).is_err());
    }
}

#[test]
fn fused_rounds_once_in_every_format() {
    for ty in [Ty::F16, Ty::F32, Ty::F64, Ty::F128] {
        let f = crate::tests::must_some_msg(Format::of(ty), "float");
        let one = u128::from(f.bias().unsigned_abs()) << f.frac;
        let half = one - (1 << f.frac);
        let two = one + (1 << f.frac);
        let sign = f.sign();
        let max = f.inf(false) - 1;
        let fma = |a, b, c| float_ternary(Op::Fma, ty, a, b, c);
        // (1 + epsilon)(1 - epsilon) - 1 = -epsilon^2. For binary16 the
        // residual is subnormal: 2^-20 is 16 units of 2^-24.
        let residual = if ty == Ty::F16 { 16 } else { one - (u128::from(2 * f.frac) << f.frac) };
        assert_eq!(fma(one + 1, one - 2, sign | one), Ok(sign | residual));
        assert!(float_ternary(Op::Fmuladd, ty, one + 1, one - 2, sign | one).is_err());
        assert_eq!(float_ternary(Op::Fmuladd, ty, one, one, one), Ok(two));
        assert_eq!(fma(max, two, sign | max), Ok(max));
        assert_eq!(fma(max, two, f.inf(true)), Ok(f.inf(true)));
        assert_eq!(fma(1, half, 1), Ok(2));
        assert_eq!(fma(1, half - 1, 1), Ok(1));
        // Even the smallest subnormal tips an exact midpoint. In binary64 and
        // binary128 this addend is entirely below the 256-bit accumulator.
        let three_halves = one + (1 << (f.frac - 1));
        assert_eq!(fma(three_halves, one + 1, sign | 1), Ok(three_halves + 1));
        assert_eq!(fma(three_halves, one + 3, 1), Ok(three_halves + 5));
        assert_eq!(fma(1, 1, sign | one), Ok(sign | one));
        assert_eq!(fma(one, one, sign | one), Ok(0));
        assert_eq!(fma(sign, one, sign), Ok(sign));
        assert_eq!(fma(f.inf(false), 0, one), Ok(f.nan()));
        assert_eq!(fma(one, one, f.inf(false) | 1), Ok(f.nan()));
    }
}
