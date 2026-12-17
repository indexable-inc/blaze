//! The evaluator's soft IEEE floats ([`crate::arith::float`]) against what Rust's floats are.
//!
//! The rule (the pinned library, core/src/primitive_docs.rs, `f32`): "When a primitive
//! operation (addition, subtraction, multiplication, or division) is performed on this type,
//! the result is rounded according to the roundTiesToEven direction defined in IEEE 754-2008.
//! That means: The result is the representable value closest to the true value, if there is a
//! unique closest representable value. If the true value is exactly half-way between two
//! representable values, the result is the one with an even least-significant binary digit.
//! ... If the result of a sum exactly equals zero, the outcome is +0.0 unless both arguments
//! were negative, then it is -0.0." `%` is C's `fmod`, exact. Of a NaN result the same file
//! says "The result has a non-deterministic sign" and its quiet bit and payload are chosen
//! among several options: so a NaN is compared by class, every other result by its bits.
//!
//! The host's `f32` and `f64` operations are that rule (Rust defines them so on every host),
//! which makes them the reference for binary32 and binary64. For binary16 the reference is
//! the binary32 result rounded once to binary16: exact for `+ - * /`, because binary32 carries
//! 24 >= 2 * 11 + 2 significand bits (Figueroa, "When is double rounding innocuous?", 1995:
//! with p' >= 2p + 2 the doubly rounded result equals the singly rounded one), so the test
//! needs no other implementation of binary16 arithmetic. Its two conversions are written here
//! independently of the code under test.

use crate::tests::must_ok_msg;
use crate::arith::float::{float_bin, float_convert, float_to_int, float_unary, int_to_float};
use crate::{Op, Ty};

/// A seeded splitmix64: the same pairs on every run and machine.
struct Seq(u64);

impl Seq {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

const OPS: [Op; 5] = [Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv, Op::Frem];

/// Values random bits rarely reach: zeros, ones, the extremes, infinities, NaNs.
const F32_EDGES: [u32; 12] = [
    0x0000_0000, 0x8000_0000, 0x3F80_0000, 0xBF80_0000, 0x0000_0001, 0x8000_0001, 0x007F_FFFF,
    0x0080_0000, 0x7F7F_FFFF, 0x7F80_0000, 0xFF80_0000, 0x7FC0_0000,
];
const F64_EDGES: [u64; 12] = [
    0, 1 << 63, 0x3FF0_0000_0000_0000, 0xBFF0_0000_0000_0000, 1, (1 << 63) | 1, 0x000F_FFFF_FFFF_FFFF,
    0x0010_0000_0000_0000, 0x7FEF_FFFF_FFFF_FFFF, 0x7FF0_0000_0000_0000, 0xFFF0_0000_0000_0000,
    0x7FF8_0000_0000_0000,
];

fn host<T>(op: Op, a: T, b: T) -> T
where
    T: core::ops::Add<Output = T> + core::ops::Sub<Output = T> + core::ops::Mul<Output = T>
        + core::ops::Div<Output = T> + core::ops::Rem<Output = T>,
{
    if op == Op::Fadd {
        a + b
    } else if op == Op::Fsub {
        a - b
    } else if op == Op::Fmul {
        a * b
    } else if op == Op::Fdiv {
        a / b
    } else {
        assert_eq!(op, Op::Frem);
        a % b
    }
}

/// One in eight draws is an edge value; the rest are random bits, with half of those given a
/// nearby exponent to the other operand's so sums cancel and quotients round.
fn f32_pair(seq: &mut Seq) -> (u32, u32) {
    let pick = |seq: &mut Seq| {
        let r = seq.next();
        match r % 8 {
            0 => F32_EDGES[must_ok_msg(usize::try_from((r >> 8) % crate::size64(F32_EDGES.len())), "edge index")],
            _ => must_ok_msg(u32::try_from(r >> 32), "upper word"),
        }
    };
    let a = pick(seq);
    let b = match seq.next() % 2 {
        0 => pick(seq),
        _ => (a & 0xFF80_0000) ^ must_ok_msg(u32::try_from(seq.next() & 0x00FF_FFFF), "low 24 bits"),
    };
    (a, b)
}

fn f64_pair(seq: &mut Seq) -> (u64, u64) {
    let pick = |seq: &mut Seq| {
        let r = seq.next();
        match r % 8 {
            0 => F64_EDGES[must_ok_msg(usize::try_from((r >> 8) % crate::size64(F64_EDGES.len())), "edge index")],
            _ => seq.next(),
        }
    };
    let a = pick(seq);
    let b = match seq.next() % 2 {
        0 => pick(seq),
        _ => (a & 0xFFF0_0000_0000_0000) ^ (seq.next() & 0x001F_FFFF_FFFF_FFFF),
    };
    (a, b)
}

/// 10,000 seeded pairs of `f32` and of `f64`, each through `fadd`, `fsub`, `fmul`, `fdiv` and
/// `frem`: the soft result is the host's, bit for bit, or both are NaN. A rounding off by one
/// ulp, a wrong sign of zero, an infinity for a finite result or a lost subnormal fails it.
///
/// Expected line: `test eval::float_tests::f32_matches_host ... ok`.
#[test]
fn f32_matches_host() {
    let mut seq = Seq(0x5EED_F32F_64AB_C001);
    for _ in 0..10_000 {
        let (a, b) = f32_pair(&mut seq);
        for op in OPS {
            let host = host(op, f32::from_bits(a), f32::from_bits(b));
            let soft = must_ok_msg(float_bin(op, Ty::F32, u128::from(a), u128::from(b)), "a modeled f32 operation");
            let soft = f32::from_bits(must_ok_msg(u32::try_from(soft), "binary32 result"));
            assert!(
                (host.is_nan() && soft.is_nan()) || host.to_bits() == soft.to_bits(),
                "f32 {}: {a:#010x}, {b:#010x}: host {:#010x}, soft {:#010x}",
                op.name(),
                host.to_bits(),
                soft.to_bits(),
            );
        }
        let (a, b) = f64_pair(&mut seq);
        for op in OPS {
            let host = host(op, f64::from_bits(a), f64::from_bits(b));
            let soft = must_ok_msg(float_bin(op, Ty::F64, u128::from(a), u128::from(b)), "a modeled f64 operation");
            let soft = f64::from_bits(must_ok_msg(u64::try_from(soft), "binary64 result"));
            assert!(
                (host.is_nan() && soft.is_nan()) || host.to_bits() == soft.to_bits(),
                "f64 {}: {a:#018x}, {b:#018x}: host {:#018x}, soft {:#018x}",
                op.name(),
                host.to_bits(),
                soft.to_bits(),
            );
        }
    }
}

/// binary16 to binary32, exact: every binary16 value is a binary32 value.
fn widen(h: u16) -> f32 {
    let sign = u32::from(h >> 15) << 31;
    let (e, f) = (u32::from((h >> 10) & 0x1F), u32::from(h & 0x3FF));
    match (e, f) {
        (0x1F, 0) => f32::from_bits(sign | 0x7F80_0000),
        (0x1F, _) => f32::NAN,
        // A subnormal: `f * 2^-24`, both factors exact in binary32 (0x3380_0000 is 2^-24).
        (0, _) => f32::from_bits(sign | (f32::from_bits(0x3380_0000) * f32::from(h & 0x3FF)).to_bits()),
        _ => f32::from_bits(sign | ((e + 127 - 15) << 23) | (f << 13)),
    }
}

/// binary32 to binary16, rounded to nearest, ties to even.
fn narrow(x: f32) -> u16 {
    let sign = u16::from(x.is_sign_negative()) << 15;
    if x.is_nan() {
        return 0x7E00;
    }
    let a = x.abs();
    // binary16's largest finite is 65504; "If the true value's magnitude is >= MAX +
    // 2^(MAX_EXP - MANTISSA_DIGITS - 1)" (65504 + 2^4) "the result is inf".
    if a >= 65520.0 {
        return sign | 0x7C00;
    }
    if a < f32::from_bits(0x3880_0000) {
        // Below 2^-14, binary16's subnormals: count units of 2^-24, scaled exactly.
        // Adding 2^23 rounds to units with ties to even. The fraction holds the count.
        let units = a * f32::from_bits(0x4B80_0000) + f32::from_bits(0x4B00_0000);
        return sign | must_ok_msg(u16::try_from(units.to_bits() - 0x4B00_0000), "at most 1024 units");
    }
    let bits = a.to_bits();
    let e = (bits >> 23) - (127 - 15);
    let m = bits & 0x7F_FFFF;
    let (mut r, rest) = (m >> 13, m & 0x1FFF);
    if rest > 0x1000 || (rest == 0x1000 && r & 1 == 1) {
        r += 1;
    }
    // A carry out of the fraction moves into the exponent field, as the encoding allows.
    sign | must_ok_msg(u16::try_from((e << 10) + r), "binary16 magnitude")
}

/// Every binary16 `a` (all 2^16) with 64 seeded `b`, through `fadd`, `fsub`, `fmul` and
/// `fdiv`: the soft binary16 result is the binary32 result of the widened operands rounded
/// once to binary16, bit for bit, or both are NaN.
///
/// Expected line: `test eval::float_tests::f16_via_f32_exact ... ok`.
#[test]
fn f16_via_f32_exact() {
    let mut seq = Seq(0x00F1_6F16_0000_0016);
    let bs: [u16; 64] = core::array::from_fn(|_| must_ok_msg(u16::try_from(seq.next() & 0xffff), "low 16 bits"));
    for a in 0..=u16::MAX {
        for &b in &bs {
            for op in [Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv] {
                let want = narrow(host(op, widen(a), widen(b)));
                let bits = must_ok_msg(float_bin(op, Ty::F16, u128::from(a), u128::from(b)), "a modeled f16 operation");
                let got = must_ok_msg(u16::try_from(bits), "binary16 result");
                let nan = |h: u16| h & 0x7C00 == 0x7C00 && h & 0x3FF != 0;
                assert!(
                    (nan(want) && nan(got)) || want == got,
                    "f16 {}: {a:#06x}, {b:#06x}: want {want:#06x}, got {got:#06x}",
                    op.name(),
                );
            }
        }
    }
}

#[test]
fn extrema_and_signaling_nans() {
    for (ty, exp, frac) in [(Ty::F16, 5, 10), (Ty::F32, 8, 23), (Ty::F64, 11, 52), (Ty::F128, 15, 112)] {
        let sign = 1u128 << (exp + frac);
        let inf = sign - (1 << frac);
        let snan = inf | 1;
        let quiet = inf | (1 << (frac - 1));
        for (a, b) in [(0, sign), (sign, 0)] {
            for op in [Op::FminNum, Op::Fminimum] {
                assert_eq!(float_bin(op, ty, a, b), Ok(sign));
            }
            for op in [Op::FmaxNum, Op::Fmaximum] {
                assert_eq!(float_bin(op, ty, a, b), Ok(0));
            }
        }
        for op in [Op::FminNum, Op::FmaxNum] {
            assert_eq!(float_bin(op, ty, snan, 1), Ok(1));
            assert_eq!(float_bin(op, ty, quiet, snan), Ok(quiet));
        }
        for op in [Op::Fminimum, Op::Fmaximum] {
            assert_eq!(float_bin(op, ty, 1, snan), Ok(quiet));
        }
        assert_eq!(float_bin(Op::Fcopysign, ty, snan, sign), Ok(sign | snan));
        assert_eq!(float_unary(Op::Fneg, ty, snan), Ok(sign | snan));
        assert_eq!(float_unary(Op::Fabs, ty, sign | snan), Ok(snan));
        assert_eq!(float_unary(Op::Sqrt, ty, snan), Ok(quiet));
        assert_eq!(float_unary(Op::Sqrt, ty, sign), Ok(sign));
    }
    assert_eq!(float_convert(Op::Fpext, Ty::F16, Ty::F32, 0x7c01), Ok(0x7fc0_0000));
    assert_eq!(float_convert(Op::Fptrunc, Ty::F64, Ty::F16, 0x7ff0_0000_0000_0001), Ok(0x7e00));
}

#[test]
fn integer_endpoints_after_truncation() {
    for width in 1u32..=128 {
        let min = 1u128 << (width - 1);
        let mask = min | (min - 1);
        let upper = u128::from(16383 + width - 1) << 112;
        let negative = 1u128 << 127;
        assert_eq!(float_to_int(Op::FptoSi, Ty::F128, upper, width), Ok((min - 1, false)));
        assert_eq!(float_to_int(Op::FptoSi, Ty::F128, upper | negative, width), Ok((min, true)));
        assert_eq!(float_to_int(Op::FptoUi, Ty::F128, upper + (1 << 112), width), Ok((mask, false)));
        assert_eq!(int_to_float(Op::SitoFp, min, width, Ty::F128), Ok(upper | negative));
        assert_eq!(int_to_float(Op::UitoFp, min, width, Ty::F128), Ok(upper));
    }
    assert_eq!(int_to_float(Op::UitoFp, 65519, 16, Ty::F16), Ok(0x7bff));
    assert_eq!(int_to_float(Op::UitoFp, 65520, 16, Ty::F16), Ok(0x7c00));
    assert_eq!(float_to_int(Op::FptoUi, Ty::F16, 0xbbff, 1), Ok((0, true)));
    assert_eq!(float_to_int(Op::FptoSi, Ty::F16, 0xfc00, 1), Ok((1, false)));
    assert_eq!(float_to_int(Op::FptoSi, Ty::F64, 0x43e0_0000_0000_0000, 64), Ok((u128::from(i64::MAX.unsigned_abs()), false)));
}

#[test]
fn square_root_and_integral_rounding() {
    // The least subnormal is 2^-16494 in binary128 and 2^-24 in binary16.
    assert_eq!(float_unary(Op::Sqrt, Ty::F128, 1), Ok((16383u128 - 8247) << 112));
    assert_eq!(float_unary(Op::Sqrt, Ty::F16, 1), Ok(3 << 10));
    assert_eq!(float_unary(Op::Sqrt, Ty::F128, 0x4000 << 112), Ok(0x3fff_6a09_e667_f3bc_c908_b2fb_1366_ea95));
    assert_eq!(float_unary(Op::Nearest, Ty::F16, 0xb800), Ok(0x8000));
    assert_eq!(float_unary(Op::Fround, Ty::F16, 0xb800), Ok(0xbc00));
    let mut seq = Seq(0x3578_38b4_2a31_e352);
    for _ in 0..2048 {
        let bits = seq.next();
        let x = f64::from_bits(bits);
        if !x.is_nan() {
            for (op, expected) in [
                (Op::Floor, x.floor()), (Op::Ceil, x.ceil()), (Op::Ftrunc, x.trunc()),
                (Op::Nearest, x.round_ties_even()), (Op::Fround, x.round()),
            ] {
                assert_eq!(float_unary(op, Ty::F64, u128::from(bits)), Ok(u128::from(expected.to_bits())));
            }
            let y = x.abs();
            assert_eq!(float_unary(Op::Sqrt, Ty::F64, u128::from(y.to_bits())), Ok(u128::from(y.sqrt().to_bits())));
        }
    }
}
