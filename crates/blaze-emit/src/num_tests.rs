//! Floats (pass/float.rs) and `i128` (pass/wide.rs) run natively, each result compared with
//! the same operation in Rust or explicit rounding and saturation cases from the Reference,
//! the arguments and returns crossing in the registers AAPCS64 names: a float in `v0..v7`, an
//! `i128` in an even pair of `x` registers. The test binary's `extern "C"` call is the witness.

#![cfg(target_arch = "aarch64")]

use crate::test_support::must_ok_msg;
use blaze_lir::{FloatCond, Flags, IntCond, Op, Ty};

use crate::tests::{emitted, one, run};

fn place(func: &blaze_lir::Func<std::alloc::Global>) -> blaze_launch_rt::exec::Executable {
    let code = emitted(func.view(), &[]).unwrap_or_else(|why| panic!("{why}\n{}", blaze_lir::print(func.view())));
    run::place(&code, |_| unreachable!("no literal words"))
}

const SAMPLES: [f64; 12] = [0.0, -0.0, 1.5, -2.75, 1e300, -1e300, 3.0e9, -3.0e9, 255.9, -128.5, f64::INFINITY, f64::NAN];
// The same inputs rounded to binary32. Both finite 1e300 magnitudes overflow.
const SAMPLES32: [f32; SAMPLES.len()] = [
    0.0, -0.0, 1.5, -2.75, f32::INFINITY, f32::NEG_INFINITY, 3.0e9, -3.0e9, 255.9, -128.5, f32::INFINITY, f32::NAN,
];

/// `fadd`, `fsub`, `fmul`, `fdiv` and `fneg` of `f64` and `f32` parameters, returned in `v0`.
#[test]
fn float_arithmetic_crosses_in_vector_registers() {
    let ops: [(Op, fn(f64, f64) -> f64, fn(f32, f32) -> f32); 4] = [
        (Op::Fadd, |a, b| a + b, |a, b| a + b),
        (Op::Fsub, |a, b| a - b, |a, b| a - b),
        (Op::Fmul, |a, b| a * b, |a, b| a * b),
        (Op::Fdiv, |a, b| a / b, |a, b| a / b),
    ];
    for (op, rust, rust32) in ops {
        let d = place(&one(&[Ty::F64, Ty::F64], Ty::F64, |b, v| b.binary(op, Flags::NONE, v[0], v[1])));
        let s = place(&one(&[Ty::F32, Ty::F32], Ty::F32, |b, v| b.binary(op, Flags::NONE, v[0], v[1])));
        // SAFETY: emitted C functions of these signatures, mapped while `d` and `s` live.
        let (fd, fs) = unsafe {
            (
                d.as_fn::<extern "C" fn(f64, f64) -> f64>(),
                s.as_fn::<extern "C" fn(f32, f32) -> f32>(),
            )
        };
        for (a, x) in SAMPLES.into_iter().zip(SAMPLES32) {
            for (b, y) in SAMPLES.into_iter().zip(SAMPLES32) {
                assert_eq!(fd(a, b).to_bits(), rust(a, b).to_bits(), "{op:?} {a} {b}");
                assert_eq!(fs(x, y).to_bits(), rust32(x, y).to_bits(), "{op:?} f32 {x} {y}");
            }
        }
    }
    let neg = place(&one(&[Ty::F64], Ty::F64, |b, v| b.unary(Op::Fneg, Flags::NONE, v[0])));
    // SAFETY: as above.
    let neg = unsafe { neg.as_fn::<extern "C" fn(f64) -> f64>() };
    assert_eq!(neg(1.5), -1.5);
}

/// The Reference, "Comparison operators" on floats: `==`, `<`, `<=`, `>`, `>=` are false and
/// `!=` true when either side is `NaN` (LLVM's `oeq`, `olt`, `ole`, `ogt`, `oge`, `une`).
#[test]
fn float_comparisons_follow_nan() {
    let conds: [(FloatCond, fn(f64, f64) -> bool); 6] = [
        (FloatCond::Oeq, |a, b| a == b),
        (FloatCond::Une, |a, b| a != b),
        (FloatCond::Olt, |a, b| a < b),
        (FloatCond::Ole, |a, b| a <= b),
        (FloatCond::Ogt, |a, b| a > b),
        (FloatCond::Oge, |a, b| a >= b),
    ];
    for (cond, rust) in conds {
        let f = place(&one(&[Ty::F64, Ty::F64], Ty::I8, |b, v| {
            let bit = b.fcmp(cond, v[0], v[1]);
            b.convert(Op::Zext, Flags::NONE, Ty::I8, bit)
        }));
        // SAFETY: an emitted C function of this signature, mapped while `f` lives.
        let f = unsafe { f.as_fn::<extern "C" fn(f64, f64) -> u8>() };
        for a in SAMPLES {
            for b in SAMPLES {
                assert_eq!(f(a, b) != 0, rust(a, b), "{cond:?} {a} {b}");
            }
        }
    }
}

/// The Reference, "Type cast expressions": float to integer rounds toward zero, `NaN` is 0,
/// out of range saturates; integer to float is the closest float; `f64` to `f32` the closest.
#[test]
fn float_casts_saturate_and_round() {
    use blaze_lir::func::Ext;

    // T must have the C return convention selected by ty and ext.
    unsafe fn to_int<T: Eq + core::fmt::Debug>(ty: Ty, op: Op, ext: Ext, expected: [T; SAMPLES.len()]) {
        let ret = blaze_lir::builder::Param { ext, ..blaze_lir::builder::Param::of(ty) };
        let f = place(&one(&[Ty::F64], ret, |b, v| b.convert(op, Flags::NONE, ty, v[0])));
        // SAFETY: the caller supplies the return type and f lives through every call.
        let g = unsafe { f.as_fn::<extern "C" fn(f64) -> T>() };
        for (a, want) in SAMPLES.into_iter().zip(expected) {
            assert_eq!(g(a), want, "{a} as {}", core::any::type_name::<T>());
        }
    }
    // SAFETY: each row has the result width and signedness of its LIR conversion.
    // In SAMPLES order, truncate toward zero and clamp each overflow independently.
    unsafe {
        to_int::<i8>(Ty::I8, Op::FptoSi, Ext::Sext, [0, 0, 1, -2, 127, -128, 127, -128, 127, -128, 127, 0]);
        to_int::<u8>(Ty::I8, Op::FptoUi, Ext::Zext, [0, 0, 1, 0, 255, 0, 255, 0, 255, 0, 255, 0]);
        to_int::<i16>(Ty::I16, Op::FptoSi, Ext::Sext, [
            0, 0, 1, -2, i16::MAX, i16::MIN, i16::MAX, i16::MIN, 255, -128, i16::MAX, 0,
        ]);
        to_int::<u16>(Ty::I16, Op::FptoUi, Ext::Zext, [0, 0, 1, 0, u16::MAX, 0, u16::MAX, 0, 255, 0, u16::MAX, 0]);
        to_int::<i32>(Ty::I32, Op::FptoSi, Ext::None, [
            0, 0, 1, -2, i32::MAX, i32::MIN, i32::MAX, i32::MIN, 255, -128, i32::MAX, 0,
        ]);
        to_int::<u32>(Ty::I32, Op::FptoUi, Ext::None, [
            0, 0, 1, 0, u32::MAX, 0, 3_000_000_000, 0, 255, 0, u32::MAX, 0,
        ]);
        to_int::<i64>(Ty::I64, Op::FptoSi, Ext::None, [
            0, 0, 1, -2, i64::MAX, i64::MIN, 3_000_000_000, -3_000_000_000, 255, -128, i64::MAX, 0,
        ]);
        to_int::<u64>(Ty::I64, Op::FptoUi, Ext::None, [
            0, 0, 1, 0, u64::MAX, 0, 3_000_000_000, 0, 255, 0, u64::MAX, 0,
        ]);
    }
    let from = place(&one(&[Ty::I64], Ty::F64, |b, v| b.convert(Op::SitoFp, Flags::NONE, Ty::F64, v[0])));
    let ufrom = place(&one(&[Ty::I32], Ty::F32, |b, v| b.convert(Op::UitoFp, Flags::NONE, Ty::F32, v[0])));
    let narrow = place(&one(&[Ty::F64], Ty::F32, |b, v| b.convert(Op::Fptrunc, Flags::NONE, Ty::F32, v[0])));
    // SAFETY: emitted C functions of these signatures, mapped while they live.
    let (from, ufrom, narrow) = unsafe {
        (
            from.as_fn::<extern "C" fn(i64) -> f64>(),
            ufrom.as_fn::<extern "C" fn(u32) -> f32>(),
            narrow.as_fn::<extern "C" fn(f64) -> f32>(),
        )
    };
    for (x, want) in [
        (0i64, 0.0f64), (-1, -1.0), (i64::MAX, 9_223_372_036_854_775_808.0), (i64::MIN, -9_223_372_036_854_775_808.0),
        ((1 << 53) + 1, 9_007_199_254_740_992.0), (-(1 << 60) - 3, -1_152_921_504_606_846_976.0),
    ] {
        assert_eq!(from(x).to_bits(), want.to_bits(), "{x} as f64");
    }
    for (x, want) in [
        (0u32, 0.0f32), (u32::MAX, 4_294_967_296.0), (16_777_217, 16_777_216.0), (3_000_000_001, 3_000_000_000.0),
    ] {
        assert_eq!(ufrom(x).to_bits(), want.to_bits(), "{x} as f32");
    }
    for (a, want) in SAMPLES.into_iter().zip(SAMPLES32) {
        assert_eq!(narrow(a).to_bits(), want.to_bits(), "{a} as f32");
    }
}

const WIDE: [u128; 8] = [
    0,
    1,
    (1 << 64) - 1,
    1 << 64,
    u128::MAX,
    1 << 127,
    0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
    0xffff_0000_ffff_0000_0000_ffff_0000_ffff,
];

/// `i128` add, sub, mul, the bitwise forms and the shifts, crossing as register pairs: the
/// middle `u64` parameter puts the second `i128` in `x4:x5` on Linux (AAPCS64 C.8 rounds to
/// even) and in `x3:x4` on macOS (Apple's variant: this test failed "Add 0x0 0x0 left:
/// 590295810358705651712" while the emitter rounded to even there).
#[test]
fn i128_arithmetic_crosses_in_even_register_pairs() {
    let ops: [(Op, fn(u128, u128) -> u128); 9] = [
        (Op::Add, u128::wrapping_add),
        (Op::Sub, u128::wrapping_sub),
        (Op::Mul, u128::wrapping_mul),
        (Op::And, |a, b| a & b),
        (Op::Or, |a, b| a | b),
        (Op::Xor, |a, b| a ^ b),
        (Op::Shl, |a, b| a << (b & 127)),
        (Op::Lshr, |a, b| a >> (b & 127)),
        (Op::Ashr, |a, b| (a.cast_signed() >> (b & 127)).cast_unsigned()),
    ];
    for (op, rust) in ops {
        let f = place(&one(&[Ty::I128, Ty::I64, Ty::I128], Ty::I128, |b, v| b.binary(op, Flags::NONE, v[0], v[2])));
        // SAFETY: an emitted C function of this signature, mapped while `f` lives.
        let f = unsafe { f.as_fn::<extern "C" fn(u128, u64, u128) -> u128>() };
        for a in WIDE {
            for b in WIDE.iter().copied().chain([3, 63, 64, 65, 127]) {
                assert_eq!(f(a, 7, b), rust(a, b), "{op:?} {a:#x} {b:#x}");
            }
        }
    }
}

/// `i128` comparisons and the casts to and from 64 bits.
#[test]
fn i128_compares_and_casts() {
    let conds: [(IntCond, fn(u128, u128) -> bool); 6] = [
        (IntCond::Eq, |a, b| a == b),
        (IntCond::Ult, |a, b| a < b),
        (IntCond::Ugt, |a, b| a > b),
        (IntCond::Sle, |a, b| a.cast_signed() <= b.cast_signed()),
        (IntCond::Sge, |a, b| a.cast_signed() >= b.cast_signed()),
        (IntCond::Slt, |a, b| a.cast_signed() < b.cast_signed()),
    ];
    for (cond, rust) in conds {
        let f = place(&one(&[Ty::I128, Ty::I128], Ty::I8, |b, v| {
            let bit = b.icmp(cond, v[0], v[1]);
            b.convert(Op::Zext, Flags::NONE, Ty::I8, bit)
        }));
        // SAFETY: an emitted C function of this signature, mapped while `f` lives.
        let f = unsafe { f.as_fn::<extern "C" fn(u128, u128) -> u8>() };
        for a in WIDE {
            for b in WIDE {
                assert_eq!(f(a, b) != 0, rust(a, b), "{cond:?} {a:#x} {b:#x}");
            }
        }
    }
    let sext = place(&one(&[Ty::I32], Ty::I128, |b, v| b.convert(Op::Sext, Flags::NONE, Ty::I128, v[0])));
    let trunc = place(&one(&[Ty::I128], Ty::I64, |b, v| b.convert(Op::Trunc, Flags::NONE, Ty::I64, v[0])));
    let big = place(&one(&[], Ty::I128, |b, _| b.iconst(Ty::I128, 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210)));
    // SAFETY: emitted C functions of these signatures, mapped while they live.
    let (sext, trunc, big) = unsafe {
        (
            sext.as_fn::<extern "C" fn(i32) -> i128>(),
            trunc.as_fn::<extern "C" fn(u128) -> u64>(),
            big.as_fn::<extern "C" fn() -> u128>(),
        )
    };
    assert_eq!(sext(-5), -5i128);
    assert_eq!(trunc(WIDE[6]), 0xfedc_ba98_7654_3210);
    assert_eq!(big(), WIDE[6]);
}

/// The values the 128-bit overflow operations are tried on: `WIDE` and the signed edges
/// (`i128::MAX`, `MIN + 1`, a product of exactly 2¹²⁷, halves that carry into the middle sum).
const WIDE_OVERFLOW: [u128; 14] = [
    0,
    1,
    3,
    (1 << 64) - 1,
    1 << 63,
    1 << 64,
    (1 << 64) + 1,
    u128::MAX,
    u128::MAX - 1,
    1 << 127,
    (1 << 127) + 1,
    u128::MAX >> 1,
    0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
    0xffff_0000_ffff_0000_0000_ffff_0000_ffff,
];

/// Rust's `overflowing_*` at 128 bits, the witness for the overflow operations.
const WIDE_OVERFLOW_OPS: [(Op, fn(u128, u128) -> (u128, bool)); 6] = [
    (Op::UaddOverflow, u128::overflowing_add),
    (Op::UsubOverflow, u128::overflowing_sub),
    (Op::UmulOverflow, u128::overflowing_mul),
    (Op::SaddOverflow, |a, b| {
        let (value, overflow) = a.cast_signed().overflowing_add(b.cast_signed());
        (value.cast_unsigned(), overflow)
    }),
    (Op::SsubOverflow, |a, b| {
        let (value, overflow) = a.cast_signed().overflowing_sub(b.cast_signed());
        (value.cast_unsigned(), overflow)
    }),
    (Op::SmulOverflow, |a, b| {
        let (value, overflow) = a.cast_signed().overflowing_mul(b.cast_signed());
        (value.cast_unsigned(), overflow)
    }),
];

/// Both members of every 128-bit overflow operation's `{i128, i1}` against Rust's
/// `overflowing_*` (`<impl Duration>::as_nanos` multiplies `u128`s this way). A tier without
/// the wide pair refuses it ("instruction 2 (`umul_overflow`): the baseline tier does not emit
/// it: a value that is not an integer or pointer of at most 64 bits ..."); a multiply flag from
/// the low words alone fails it at `(1 << 64) * (1 << 64)`. Passing prints nothing.
#[test]
fn i128_overflow_operations_match_rusts_overflowing_ops() {
    for (op, overflowing) in WIDE_OVERFLOW_OPS {
        let value = place(&one(&[Ty::I128, Ty::I128], Ty::I128, |b, v| {
            let pair = b.overflow(op, v[0], v[1]);
            b.project(pair, 0)
        }));
        let flag = place(&one(&[Ty::I128, Ty::I128], Ty::I8, |b, v| {
            let pair = b.overflow(op, v[0], v[1]);
            let bit = b.project(pair, 1);
            b.convert(Op::Zext, Flags::NONE, Ty::I8, bit)
        }));
        // SAFETY: emitted C functions of these signatures, mapped while `value` and `flag` live.
        let (value_fn, flag_fn) = unsafe {
            (
                value.as_fn::<extern "C" fn(u128, u128) -> u128>(),
                flag.as_fn::<extern "C" fn(u128, u128) -> u8>(),
            )
        };
        for a in WIDE_OVERFLOW {
            for b in WIDE_OVERFLOW {
                let (want, overflowed) = overflowing(a, b);
                assert_eq!(value_fn(a, b), want, "{op:?} {a:#x} {b:#x}: the wrapped result");
                assert_eq!(flag_fn(a, b) != 0, overflowed, "{op:?} {a:#x} {b:#x}: the flag");
            }
        }
    }
}

/// A wide pair crosses block edges with all three words: into a loop's head, and on a back
/// edge that swaps two pairs (an edge through the staging words, each stretch three words).
/// `f(a, b, n)` is member `k` of `uadd_overflow(a, b)` after an even number of swaps, of
/// `umul_overflow(a, b)` after an odd one. A pair that moved only its cell's two words would
/// read the parameter's third word as the frame left it, not `u128::MAX + 1`'s carry.
/// Passing prints nothing.
#[test]
fn i128_overflow_pairs_cross_block_edges() {
    use blaze_lir::{
        Builder, Full,
        builder::{Param, Variadic},
        func::{BlockKind, Conv},
    };
    use std::alloc::Global;

    for k in [0u32, 1] {
        let ret = if k == 0 { Ty::I128 } else { Ty::I8 };
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let params = [Param::of(Ty::I128), Param::of(Ty::I128), Param::of(Ty::I8)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(ret)]);
        b.set_signature(sig);
        let (entry, head, exit) =
            (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (x, y, n) = (b.param(Ty::I128), b.param(Ty::I128), b.param(Ty::I8));
        let sum = b.overflow(Op::UaddOverflow, x, y);
        let product = b.overflow(Op::UmulOverflow, x, y);
        let pair = b.ty(sum);
        b.jump((head, &[sum, product, n]));
        b.begin(head);
        let (p, q, left) = (b.param(pair), b.param(pair), b.param(Ty::I8));
        let zero = b.iconst(Ty::I8, 0);
        let more = b.icmp(IntCond::Ne, left, zero);
        let one_ = b.iconst(Ty::I8, 1);
        let fewer = b.binary(Op::Sub, Flags::NONE, left, one_);
        b.br(Flags::NONE, more, (head, &[q, p, fewer]), (exit, &[p]));
        b.begin(exit);
        let out = b.param(pair);
        let member = b.project(out, k);
        let member = match k {
            0 => member,
            _ => b.convert(Op::Zext, Flags::NONE, Ty::I8, member),
        };
        b.ret(&[member]);
        let func = must_ok_msg(b.finish_checked(), "a hand-built function builds");
        let exec = place(&func);
        let call = |a: u128, c: u128, n: u8| -> u128 {
            // SAFETY: the live C fixture has the three parameters above. Select
            // exactly the return type used to build its signature for this k.
            unsafe {
                if k == 0 {
                    exec.as_fn::<extern "C" fn(u128, u128, u8) -> u128>()(a, c, n)
                } else {
                    u128::from(exec.as_fn::<extern "C" fn(u128, u128, u8) -> u8>()(a, c, n))
                }
            }
        };
        for (a, c) in [(u128::MAX, 1u128), (1 << 64, 1 << 64), (3, 5), (1 << 127, 2)] {
            for swaps in [0u8, 1, 2, 3] {
                let (want, overflowed) = if swaps % 2 == 0 { a.overflowing_add(c) } else { a.overflowing_mul(c) };
                let want = if k == 0 { want } else { u128::from(overflowed) };
                let got = call(a, c, swaps);
                assert_eq!(got, want, "member {k} after {swaps} swaps of ({a:#x}, {c:#x})");
            }
        }
    }
}

/// The `i128` saturating adds and subtracts, bit counts and reversals (pass/wide.rs), against
/// Rust's own `u128`/`i128` methods on each edge pair; a count's result is the operand's type.
///
/// Expected: `test num_tests::i128_saturating_and_bit_operations_match_rust ... ok`.
#[test]
fn i128_saturating_and_bit_operations_match_rust() {
    const EDGES: [u128; 10] = [
        0,
        1,
        u128::MAX,
        u128::MAX - 1,
        1 << 127,
        (1 << 127) - 1,
        1 << 64,
        (1 << 64) - 1,
        0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
        0x8000_0000_0000_0001_0000_0000_0000_0000,
    ];
    let sat: [(Op, fn(u128, u128) -> u128); 4] = [
        (Op::UaddSat, |a, b| a.saturating_add(b)),
        (Op::UsubSat, |a, b| a.saturating_sub(b)),
        (Op::SaddSat, |a, b| a.cast_signed().saturating_add(b.cast_signed()).cast_unsigned()),
        (Op::SsubSat, |a, b| a.cast_signed().saturating_sub(b.cast_signed()).cast_unsigned()),
    ];
    for (op, rust) in sat {
        let exec = place(&one(&[Ty::I128, Ty::I128], Ty::I128, |b, v| b.binary(op, Flags::NONE, v[0], v[1])));
        // SAFETY: an emitted C function of two `i128`s returning one, mapped while `exec` lives.
        let f = unsafe { exec.as_fn::<extern "C" fn(u128, u128) -> u128>() };
        for a in EDGES {
            for b in EDGES {
                assert_eq!(f(a, b), rust(a, b), "{op:?} {a:#x} {b:#x}");
            }
        }
    }
    let bits: [(Op, fn(u128) -> u128); 5] = [
        (Op::Clz, |a| u128::from(a.leading_zeros())),
        (Op::Ctz, |a| u128::from(a.trailing_zeros())),
        (Op::Popcnt, |a| u128::from(a.count_ones())),
        (Op::Bswap, u128::swap_bytes),
        (Op::Bitrev, u128::reverse_bits),
    ];
    for (op, rust) in bits {
        let exec = place(&one(&[Ty::I128], Ty::I128, |b, v| b.unary(op, Flags::NONE, v[0])));
        // SAFETY: an emitted C function of one `i128` returning one, mapped while `exec` lives.
        let f = unsafe { exec.as_fn::<extern "C" fn(u128) -> u128>() };
        for a in EDGES {
            assert_eq!(f(a), rust(a), "{op:?} {a:#x}");
        }
    }
}

/// `switch` on `i128` (including `0`, low-only, high-only, full 128-bit cases, and block arguments)
/// compares both 64-bit halves natively in the baseline tier (`core::num::<impl u128>::is_multiple_of`).
#[test]
fn i128_switch_compares_both_words() {
    use blaze_lir::{BlockKind, Builder, Full, builder::{Param, Variadic}, func::Conv};

    let alloc = blaze_own::testing::heap().alloc();
    let high_case: u128 = 0x1234_5678_9abc_def0_0000_0000_0000_0000;
    let full_case: u128 = 0xfedc_ba98_7654_3210_0123_4567_89ab_cdef;
    let lo_only: u128 = 0x0000_0000_0000_0000_0000_0000_0000_002a;

    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, b_zero, b_lo, b_hi, b_full, b_join, b_def] = [(); 7].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let x = b.param(Ty::I128);
    let arg_full = b.iconst(Ty::I64, 44);
    b.switch(
        x,
        (b_def, &[]),
        &[
            (0, (b_zero, &[])),
            (lo_only, (b_lo, &[])),
            (high_case, (b_hi, &[])),
            (full_case, (b_join, &[arg_full])),
            (u128::MAX, (b_full, &[])),
        ],
    );

    b.begin(b_zero);
    let r0 = b.iconst(Ty::I64, 10);
    b.ret(&[r0]);

    b.begin(b_lo);
    let r1 = b.iconst(Ty::I64, 20);
    b.ret(&[r1]);

    b.begin(b_hi);
    let r2 = b.iconst(Ty::I64, 30);
    b.ret(&[r2]);

    b.begin(b_full);
    let r5 = b.iconst(Ty::I64, 50);
    b.ret(&[r5]);

    b.begin(b_join);
    let p = b.param(Ty::I64);
    b.ret(&[p]);

    b.begin(b_def);
    let rd = b.iconst(Ty::I64, 99);
    b.ret(&[rd]);

    let func = must_ok_msg(b.finish_checked(), "valid i128 switch LIR");
    let code = emitted(func.view(), &[]).unwrap_or_else(|why| panic!("{why}\n{}", blaze_lir::print(func.view())));
    let exec = run::place(&code, |_| unreachable!("no literal words"));
    // SAFETY: an emitted C function `fn(u128) -> u64`, mapped while `exec` lives.
    let f = unsafe { exec.as_fn::<extern "C" fn(u128) -> u64>() };

    assert_eq!(f(0), 10);
    assert_eq!(f(lo_only), 20);
    assert_eq!(f(high_case), 30);
    assert_eq!(f(full_case), 44);
    assert_eq!(f(u128::MAX), 50);
    // Same low 64 bits as a case, different high 64 bits -> must fall through to default!
    assert_eq!(f(1u128 << 64), 99);
    assert_eq!(f((1u128 << 64) | lo_only), 99);
    assert_eq!(f(full_case ^ (1u128 << 127)), 99);
    assert_eq!(f(full_case ^ 1), 99);
    assert_eq!(f(high_case | 1), 99);
    assert_eq!(f(u128::MAX - 1), 99);
}
