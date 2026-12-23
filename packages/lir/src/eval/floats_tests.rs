//! The evaluator's floats ([`super::floats`]): IEEE 754 arithmetic, comparisons with NaN,
//! saturating conversions, signed zero ties, and the NaN-blind comparison a
//! harness uses. Each expectation is from LIR's own semantics (docs/plan/design/lir.md and
//! the operation's doc in op.rs), quoted at the test, and IEEE 754 binary64.

use blaze_own::testing::TestHeap;

use super::{Outcome, Val, agree, run_in};
use crate::tests::{must_ok_msg, must_some_msg};
use crate::{
    builder::{Builder, Full, Param, Variadic},
    flags::{FloatCond, Flags},
    func::{BlockKind, Conv, Func},
    op::Op,
    ty::Ty,
};

const FUEL: u64 = 100_000;
const NAN: u128 = 0x7FF8_0000_0000_0000;
const ONE: u128 = 0x3FF0_0000_0000_0000;

/// A builder of a function taking nothing and returning `rets`, its entry block begun.
fn start(rets: &[Ty]) -> Builder<TestHeap, Full> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let rets: Vec<Param> = rets.iter().map(|&it| Param::of(it)).collect();
    let sig = b.sig(Conv::C, Variadic::No, &[], &rets);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b
}

fn ran(f: &Func<TestHeap>) -> Outcome<TestHeap> {
    must_ok_msg(run_in(f.view(), &[], FUEL, TestHeap), "the evaluator runs it")
}

/// `0.1 + 0.2` in binary64 is the double just above 0.3, bits 0x3FD3333333333334, rounded to
/// nearest as IEEE 754 asks (lir.md: "`f16`, `f32`, `f64`, `f128`, with their arithmetic as
/// ops").
/// Expected: `test eval::floats_tests::f64_addition_rounds_as_ieee_754 ... ok`.
#[test]
fn f64_addition_rounds_as_ieee_754() {
    let mut b = start(&[Ty::F64]);
    let a = b.fconst(Ty::F64, 0x3FB9_9999_9999_999A);
    let c = b.fconst(Ty::F64, 0x3FC9_9999_9999_999A);
    let sum = b.binary(Op::Fadd, Flags::NONE, a, c);
    b.ret(&[sum]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    assert_eq!(ran(&f), Outcome::<TestHeap>::Returned([Val::Int(0x3FD3_3333_3333_3334)].to_vec_in(TestHeap)));
}

/// `fcmp` with a NaN: an unordered condition holds (`uno NaN, 1.0` is 1, `une NaN, NaN` is 1)
/// and an ordered one does not (`oeq NaN, NaN` is 0).
/// Expected: `test eval::floats_tests::comparisons_with_nan_are_unordered ... ok`.
#[test]
fn comparisons_with_nan_are_unordered() {
    let mut b = start(&[Ty::I1, Ty::I1, Ty::I1]);
    let (nan, one) = (b.fconst(Ty::F64, NAN), b.fconst(Ty::F64, ONE));
    let uno = b.fcmp(FloatCond::Uno, nan, one);
    let oeq = b.fcmp(FloatCond::Oeq, nan, nan);
    let une = b.fcmp(FloatCond::Une, nan, nan);
    b.ret(&[uno, oeq, une]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    assert_eq!(ran(&f), Outcome::<TestHeap>::Returned([Val::Int(1), Val::Int(0), Val::Int(1)].to_vec_in(TestHeap)));
}

/// `fptosi`/`fptoui`: "Saturates (Rust's `as`), unless `in_range` (`to_int_unchecked`). NaN is
/// 0." So 1e10 to `i32` is 2147483647, NaN to `i32` is 0, -1.5 to `u8` is 0 and 300.0 to `u8`
/// is 255.
/// Expected: `test eval::floats_tests::float_to_integer_saturates_and_nan_is_zero ... ok`.
#[test]
fn float_to_integer_saturates_and_nan_is_zero() {
    let mut b = start(&[Ty::I32, Ty::I32, Ty::I8, Ty::I8]);
    let big = b.fconst(Ty::F64, 0x4202_A05F_2000_0000);
    let nan = b.fconst(Ty::F64, NAN);
    let negative = b.fconst(Ty::F64, 0xBFF8_0000_0000_0000);
    let wide = b.fconst(Ty::F64, 0x4072_C000_0000_0000);
    let a = b.convert(Op::FptoSi, Flags::NONE, Ty::I32, big);
    let c = b.convert(Op::FptoSi, Flags::NONE, Ty::I32, nan);
    let d = b.convert(Op::FptoUi, Flags::NONE, Ty::I8, negative);
    let e = b.convert(Op::FptoUi, Flags::NONE, Ty::I8, wide);
    b.ret(&[a, c, d, e]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let want = [Val::Int(0x7FFF_FFFF), Val::Int(0), Val::Int(0), Val::Int(255)].to_vec_in(TestHeap);
    assert_eq!(ran(&f), Outcome::<TestHeap>::Returned(want));
}

#[test]
fn fmin_num_takes_the_number_and_orders_signed_zeros() {
    let mut b = start(&[Ty::F64, Ty::F64, Ty::F64]);
    let (nan, one) = (b.fconst(Ty::F64, NAN), b.fconst(Ty::F64, ONE));
    let (pos, neg) = (b.fconst(Ty::F64, 0), b.fconst(Ty::F64, 1 << 63));
    let number = b.binary(Op::FminNum, Flags::NONE, nan, one);
    let min = b.binary(Op::FminNum, Flags::NONE, pos, neg);
    let max = b.binary(Op::FmaxNum, Flags::NONE, neg, pos);
    b.ret(&[number, min, max]);
    let f = must_ok_msg(b.finish_checked(), "f builds");
    let want = [Val::Int(ONE), Val::Int(1 << 63), Val::Int(0)].to_vec_in(TestHeap);
    assert_eq!(ran(&f), Outcome::<TestHeap>::Returned(want));
}

#[test]
fn in_range_checks_the_truncated_integer() {
    for (op, input, expected) in [
        (Op::FptoUi, -0.75f64, Some(0)),
        (Op::FptoSi, -128.75, Some(128)),
        (Op::FptoSi, -129.0, None),
        (Op::FptoSi, 128.0, None),
        (Op::FptoUi, f64::NAN, None),
        (Op::FptoUi, f64::INFINITY, None),
    ] {
        let mut b = start(&[Ty::I8]);
        let value = b.fconst(Ty::F64, u128::from(input.to_bits()));
        let cast = b.convert(op, Flags::IN_RANGE, Ty::I8, value);
        b.ret(&[cast]);
        let f = must_ok_msg(b.finish_checked(), "f builds");
        let want = match expected {
            Some(bits) => Outcome::Returned([Val::Int(bits)].to_vec_in(TestHeap)),
            None => Outcome::Undefined { inst: cast.index(), why: super::promises::FLOAT_RANGE },
        };
        assert_eq!(ran(&f), want);
    }
}

/// The harness's comparison: two NaNs of `f64` agree whatever their payloads and signs (IEEE
/// 754 leaves a result NaN's payload open), 1.0 and 2.0 do not, and an `i64` compares by bits.
/// Expected: `test eval::floats_tests::nans_agree_whatever_their_payloads ... ok`.
#[test]
fn nans_agree_whatever_their_payloads() {
    let other_nan = 0xFFF0_0000_0000_0001;
    assert!(agree(Ty::F64, 64, Val::Int(NAN), Val::Int(other_nan)));
    assert!(!agree(Ty::F64, 64, Val::Int(ONE), Val::Int(0x4000_0000_0000_0000)));
    assert!(!agree(Ty::I64, 64, Val::Int(NAN), Val::Int(other_nan)));
    assert!(agree(Ty::I64, 64, Val::Uninit, Val::Int(3)));
}

#[test]
fn nan_agreement_is_lane_local() {
    let ty = must_some_msg(Ty::vector(crate::Scalar::F32, 2), "two floats");
    let a = Val::Int(0x7fc0_0000_8000_0000);
    assert!(agree(ty, 64, a, Val::Int(0xff80_0001_8000_0000)));
    assert!(!agree(ty, 64, a, Val::Int(0xff80_0001_0000_0000)));
    assert!(!agree(ty, 64, a, Val::Int(0xff80_0000_8000_0000)));
}
