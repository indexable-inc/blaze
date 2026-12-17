//! Copy and constant propagation and dead code removal, case by case: the folds LIR's rules
//! fix (lib.rs, "Semantics", and `Op`'s docs: "Every operation without flags is defined, as
//! Cranelift's are: a shift masks its amount, division by zero traps"), each on a hand-built
//! function. Both passes and the whole stage on generated functions, with the planted wrong
//! fold (`Plant::FoldSubAsAdd`) as the control, are the soundness harness's
//! (src/simplify/sound_tests.rs, over `crate::random::pass_input`).

use blaze_own::testing::TestHeap;

use super::{dead, propagate};
use crate::{
    View,
    builder::{Builder, Full, Param, Variadic},
    eval::{Outcome, Trap, Val, run_in},
    flags::{Flags, IntCond},
    func::{BlockKind, Conv, Func, Value},
    op::Op,
    print,
    ty::Ty,
    verify,
};

/// Far past what a hand-built run takes.
const FUEL: u64 = 100_000;

/// A one-block function of `ty` with no parameters returning what `body` makes.
fn one_block(ty: Ty, body: impl FnOnce(&mut Builder<TestHeap, Full>) -> Value) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(ty)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let value = body(&mut b);
    b.ret(&[value]);
    b.finish_checked().expect("the function builds")
}

fn ops(view: View<'_>) -> Vec<Op> {
    (0..view.len()).map(|i| view.op(i)).collect()
}

fn returned_int(out: &Outcome<TestHeap>) -> u128 {
    match out {
        Outcome::Returned(vals) => match vals.as_slice() {
            [Val::Int(v)] => *v,
            other => panic!("expected single int return, got {other:?}"),
        },
        other => panic!("expected Returned, got {other:?}"),
    }
}

/// `5 - 7` of `i8` is `254` by the evaluator's wrapping `sub` (2^8 - 2): the stage's last two
/// passes leave one `iconst` and the `return`.
/// Expected: `test simplify::prop_tests::a_sub_of_constants_folds_to_the_evaluators_value ... ok`.
#[test]
fn a_sub_of_constants_folds_to_the_evaluators_value() {
    let func = one_block(Ty::I8, |b| {
        let (five, seven) = (b.iconst(Ty::I8, 5), b.iconst(Ty::I8, 7));
        b.binary(Op::Sub, Flags::NONE, five, seven)
    });
    let out = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    assert_eq!(ops(out.view()), [Op::Iconst, Op::Return], "{}", print(out.view()));
    let ran = run_in(out.view(), &[], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran), 254);
}

#[test]
fn propagation_rejects_missing_arguments_even_on_an_untaken_edge() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let on = b.iconst(Ty::I1, 1);
    let value = b.iconst(Ty::I32, 42);
    b.br(Flags::NONE, on, (merge, &[value]), (merge, &[]));
    b.begin(merge);
    let param = b.param(Ty::I32);
    b.ret(&[param]);
    let invalid = b.finish_unverified().unwrap();
    assert!(matches!(propagate(invalid.view(), TestHeap), Err(super::SimplifyError::Verify(_))));
}

#[test]
fn propagation_preserves_i64_traps_and_masked_shifts() {
    let min = 1u128 << 63;
    let minus_one = u128::from(u64::MAX);
    for (op, rhs, expected) in [
        (Op::Sdiv, minus_one, None),
        (Op::Srem, minus_one, Some(0)),
        (Op::Shl, 64, Some(min)),
        (Op::Lshr, minus_one, Some(1)),
        (Op::Ashr, minus_one, Some(minus_one)),
        (Op::Neg, 0, Some(min)),
    ] {
        let func = one_block(Ty::I64, |b| {
            let x = b.iconst(Ty::I64, min);
            if op == Op::Neg {
                return b.unary(op, Flags::NONE, x);
            }
            let y = b.iconst(Ty::I64, rhs);
            b.binary(op, Flags::NONE, x, y)
        });
        let out = propagate(func.view(), TestHeap).unwrap();
        let ran = run_in(out.view(), &[], FUEL, TestHeap).unwrap();
        match expected {
            Some(value) => assert_eq!(returned_int(&ran), value),
            None => assert_eq!(ran, Outcome::<TestHeap>::Trapped(Trap::DivOverflow)),
        }
    }
}

/// "Division by zero traps" (lib.rs, Semantics): `7 / 0` is not folded, and still traps.
/// Expected: `test simplify::prop_tests::a_division_by_zero_stays_and_traps ... ok`.
#[test]
fn a_division_by_zero_stays_and_traps() {
    let func = one_block(Ty::I32, |b| {
        let (seven, zero) = (b.iconst(Ty::I32, 7), b.iconst(Ty::I32, 0));
        b.binary(Op::Udiv, Flags::NONE, seven, zero)
    });
    let out = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    assert!(ops(out.view()).contains(&Op::Udiv), "{}", print(out.view()));
    let ran = run_in(out.view(), &[], FUEL, TestHeap).expect("runs");
    assert_eq!(ran, Outcome::<TestHeap>::Trapped(Trap::DivByZero));
}

/// `add nsw` of `100 + 100` in `i8` overflows: a promise broken, undefined; the flag keeps the
/// instruction, so nothing is made of an undefined value.
/// Expected: `test simplify::prop_tests::a_flagged_add_is_not_folded ... ok`.
#[test]
fn a_flagged_add_is_not_folded() {
    let func = one_block(Ty::I8, |b| {
        let hundred = b.iconst(Ty::I8, 100);
        b.binary(Op::Add, Flags::NSW, hundred, hundred)
    });
    let out = propagate(func.view(), TestHeap).expect("propagates");
    assert!(ops(out.view()).contains(&Op::Add), "{}", print(out.view()));
}

/// `br` on `true` becomes `jump`, and the arm it never takes goes.
/// Expected: `test simplify::prop_tests::a_br_on_a_constant_becomes_a_jump ... ok`.
#[test]
fn a_br_on_a_constant_becomes_a_jump() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let [entry, yes, no] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let on = b.iconst(Ty::I1, 1);
    b.br(Flags::NONE, on, (yes, &[]), (no, &[]));
    b.begin(yes);
    let one = b.iconst(Ty::I32, 1);
    b.ret(&[one]);
    b.begin(no);
    let two = b.iconst(Ty::I32, 2);
    b.ret(&[two]);
    let func = b.finish_checked().expect("builds");
    let out = dead(func.view(), TestHeap).expect("cleans");
    assert_eq!(out.view().blocks(), 2, "{}", print(out.view()));
    assert!(!ops(out.view()).contains(&Op::Br), "{}", print(out.view()));
    let ran = run_in(out.view(), &[], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran), 1);
}

/// A loop header's parameter given `x` on entry and itself on the back edge is `x`: after the
/// two passes the header keeps only its counter (two parameters in all, `x` and `i`).
/// Expected: `test simplify::prop_tests::an_invariant_loop_parameter_is_a_copy ... ok`.
#[test]
fn an_invariant_loop_parameter_is_a_copy() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I32);
    let zero = b.iconst(Ty::I32, 0);
    b.jump((header, &[zero, x]));
    b.begin(header);
    let (i, inv) = (b.param(Ty::I32), b.param(Ty::I32));
    let three = b.iconst(Ty::I32, 3);
    let more = b.icmp(IntCond::Ult, i, three);
    b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
    b.begin(body);
    let one = b.iconst(Ty::I32, 1);
    let next = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[next, inv]));
    b.begin(exit);
    let sum = b.binary(Op::Add, Flags::NONE, i, inv);
    b.ret(&[sum]);
    let func = b.finish_checked().expect("builds");
    let out = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    let params = ops(out.view()).iter().filter(|&&op| op == Op::Param).count();
    assert_eq!(params, 2, "{}", print(out.view()));
    let args = [Val::Int(40)];
    let before = run_in(func.view(), &args, FUEL, TestHeap).expect("runs");
    let after = run_in(out.view(), &args, FUEL, TestHeap).expect("runs");
    assert_eq!(before, after);
    assert_eq!(returned_int(&after), 43);
}

/// A value that stands for a block parameter whose arguments fold to a constant propagates that
/// constant to its own users (tests the CSR worklist's `stands` relay).
#[test]
fn a_stands_relay_chain_folds_dependent_instructions() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let [entry, then, other, join] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let cond = b.param(Ty::I1);
    b.br(Flags::NONE, cond, (then, &[]), (other, &[]));
    b.begin(then);
    let two = b.iconst(Ty::I32, 2);
    let five_a = b.binary(Op::Add, Flags::NONE, two, two);
    b.jump((join, &[five_a]));
    b.begin(other);
    let one = b.iconst(Ty::I32, 1);
    let three = b.iconst(Ty::I32, 3);
    let five_b = b.binary(Op::Add, Flags::NONE, one, three);
    b.jump((join, &[five_b]));
    b.begin(join);
    // `joined` folds to `Known::Int(4)` only after both arms' `add`s fold; `sel` immediately
    // stands for `joined` (`a == b`), so `plus_one` must be woken through `sel` once `joined`
    // becomes known.
    let joined = b.param(Ty::I32);
    let sel = b.select(Flags::NONE, cond, joined, joined);
    let k = b.iconst(Ty::I32, 1);
    let plus_one = b.binary(Op::Add, Flags::NONE, sel, k);
    b.ret(&[plus_one]);
    let func = b.finish_checked().expect("builds");
    let out = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    assert_eq!(
        ops(out.view()),
        [Op::Param, Op::Br, Op::Jump, Op::Jump, Op::Iconst, Op::Return],
        "{}",
        print(out.view())
    );
    for c in [0u128, 1] {
        let ran = run_in(out.view(), &[Val::Int(c)], FUEL, TestHeap).expect("runs");
        assert_eq!(returned_int(&ran), 5);
    }
}

/// No-op fast paths for `propagate` and `dead` on a function with nothing to fold or remove.
#[test]
fn noop_function_preserves_ir_and_semantics() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::I32), b.param(Ty::I32));
    let sum = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[sum]);
    let func = b.finish_checked().expect("builds");
    let prop = propagate(func.view(), TestHeap).expect("propagates");
    let cleaned = dead(prop.view(), TestHeap).expect("cleans");
    assert_eq!(ops(cleaned.view()), ops(func.view()));
    let args = [Val::Int(17), Val::Int(25)];
    let ran = run_in(cleaned.view(), &args, FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran), 42);
}

/// A long chain of constant additions folds completely in linear time.
#[test]
fn a_long_constant_chain_folds_completely() {
    let func = one_block(Ty::I32, |b| {
        let one = b.iconst(Ty::I32, 1);
        let mut acc = b.iconst(Ty::I32, 0);
        for _ in 0..512 {
            acc = b.binary(Op::Add, Flags::NONE, acc, one);
        }
        acc
    });
    let out = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    assert_eq!(ops(out.view()), [Op::Iconst, Op::Return], "{}", print(out.view()));
    let ran = run_in(out.view(), &[], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran), 512);
}

/// XOR-range proof: `(a ^ ((pos & 0x3fffff) | 0x400000 | (tag << 23))) <u 0x400000` guarantees
/// bit 22 of `a` is `1`, so `a == 0` folds to `false` (and `a != 0` to `true`) on the true edge.
#[test]
fn xor_range_folds_eq_zero_and_ne_zero_on_true_branch() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, hit, zero_blk, ok_blk, miss] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (a, pos, tag) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32));
    let low_mask = b.iconst(Ty::I32, 0x3f_ffff);
    let bit22 = b.iconst(Ty::I32, 0x40_0000);
    let sh23 = b.iconst(Ty::I32, 23);
    let pos_lo = b.binary(Op::And, Flags::NONE, pos, low_mask);
    let with_bit = b.binary(Op::Or, Flags::NONE, pos_lo, bit22);
    let tag_hi = b.binary(Op::Shl, Flags::NONE, tag, sh23);
    let entry_val = b.binary(Op::Or, Flags::NONE, with_bit, tag_hi);
    let diff = b.binary(Op::Xor, Flags::NONE, a, entry_val);
    let cond = b.icmp(IntCond::Ult, diff, bit22);
    b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));

    b.begin(hit);
    let zero = b.iconst(Ty::I32, 0);
    let is_zero = b.icmp(IntCond::Eq, a, zero);
    b.br(Flags::NONE, is_zero, (zero_blk, &[]), (ok_blk, &[]));

    b.begin(zero_blk);
    let bad = b.iconst(Ty::I32, 999);
    b.ret(&[bad]);

    b.begin(ok_blk);
    let is_nz = b.icmp(IntCond::Ne, a, zero);
    let one_v = b.iconst(Ty::I32, 11);
    let zero_v = b.iconst(Ty::I32, 22);
    let res = b.select(Flags::NONE, is_nz, one_v, zero_v);
    b.ret(&[res]);

    b.begin(miss);
    let miss_v = b.iconst(Ty::I32, 7);
    b.ret(&[miss_v]);

    let func = b.finish_checked().expect("builds");
    let prop = propagate(func.view(), TestHeap).expect("propagates");
    verify(prop.view()).expect("verified after propagate");
    let cleaned = dead(prop.view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified after dead");

    // Only the initial XOR-range `icmp` and `br` remain: both `a == 0` and `a != 0` folded.
    let icmps = ops(cleaned.view()).iter().filter(|&&op| op == Op::Icmp).count();
    let brs = ops(cleaned.view()).iter().filter(|&&op| op == Op::Br).count();
    assert_eq!(icmps, 1, "expected dead `a == 0` and `a != 0` to fold:\n{}", print(cleaned.view()));
    assert_eq!(brs, 1, "expected dead `cbz` branch to vanish:\n{}", print(cleaned.view()));

    let cases: &[[u128; 3]] = &[
        [0, 12, 3],
        [0x40_0005 | (3 << 23), 12, 3],
        [0x40_0005 | (4 << 23), 12, 3],
        [0x3f_ffff, 0, 0],
        [0x40_0000, 0, 0],
    ];
    for &[av, pv, tv] in cases {
        let args = [Val::Int(av), Val::Int(pv), Val::Int(tv)];
        let before = run_in(func.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "mismatch on args ({av:#x}, {pv:#x}, {tv:#x})");
    }
}

/// Inverted `Uge` on the false edge (`!((a ^ b) >=u 0x400000)`) and `Ule` (`<=u 0x3fffff`),
/// plus `Zext` widening of `a` before comparing against `0`, all fold `== 0` to `false`.
#[test]
fn xor_range_ule_and_inverted_uge_false_branch_with_zext_fold_eq_zero() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (a, y) = (b.param(Ty::I32), b.param(Ty::I32));
    let a64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, a);
    let bit22 = b.iconst(Ty::I32, 0x40_0000);
    let tagged = b.binary(Op::Or, Flags::NONE, y, bit22);
    let diff = b.binary(Op::Xor, Flags::NONE, tagged, a);
    // Inverted condition: `miss` when `>= 0x400000`, `hit` on the false edge (`< 0x400000`).
    let ge = b.icmp(IntCond::Uge, diff, bit22);
    b.br(Flags::NONE, ge, (miss, &[]), (hit, &[]));

    b.begin(hit);
    let zero64 = b.iconst(Ty::I64, 0);
    let is_zero64 = b.icmp(IntCond::Eq, a64, zero64);
    let bad = b.iconst(Ty::I32, 100);
    let ok = b.iconst(Ty::I32, 42);
    let res = b.select(Flags::NONE, is_zero64, bad, ok);
    b.ret(&[res]);

    b.begin(miss);
    let miss_v = b.iconst(Ty::I32, 5);
    b.ret(&[miss_v]);

    let func = b.finish_checked().expect("builds");
    let cleaned = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified");
    assert!(!ops(cleaned.view()).contains(&Op::Select), "{}", print(cleaned.view()));
    assert_eq!(
        ops(cleaned.view()).iter().filter(|&&op| op == Op::Icmp).count(),
        1,
        "{}",
        print(cleaned.view())
    );

    for (av, yv) in [(0u128, 0u128), (0x40_0001, 0), (0x40_0001, 0x80_0000), (0xc0_0007, 0x80_0000)] {
        let args = [Val::Int(av), Val::Int(yv)];
        let before = run_in(func.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "mismatch on ({av:#x}, {yv:#x})");
    }
}

/// 2-predecessor merge where BOTH incoming edges satisfy the XOR-range condition (matching
/// `lz77_scan_fast_leaf`'s pos0/pos1 hit merge): the merged block parameter `prev_entry` is
/// proven nonzero, folding `prev_entry == 0` -> `false`.
#[test]
fn xor_range_two_pred_merge_both_proven_nonzero_folds_param_eq_zero() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, check1, hit, zero_blk, ok_blk, miss] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (pl0, y0, pl1, y1) = (b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32));
    let bit22 = b.iconst(Ty::I32, 0x40_0000);
    let max_lo = b.iconst(Ty::I32, 0x3f_ffff);
    let el0 = b.binary(Op::Or, Flags::NONE, y0, bit22);
    let d0 = b.binary(Op::Xor, Flags::NONE, pl0, el0);
    let hit0 = b.icmp(IntCond::Ult, d0, bit22);
    b.br(Flags::NONE, hit0, (hit, &[pl0]), (check1, &[]));

    b.begin(check1);
    let el1 = b.binary(Op::Or, Flags::NONE, y1, bit22);
    let d1 = b.binary(Op::Xor, Flags::NONE, pl1, el1);
    let hit1 = b.icmp(IntCond::Ule, d1, max_lo);
    b.br(Flags::NONE, hit1, (hit, &[pl1]), (miss, &[]));

    b.begin(hit);
    let prev_entry = b.param(Ty::I32);
    let zero = b.iconst(Ty::I32, 0);
    let is_zero = b.icmp(IntCond::Eq, prev_entry, zero);
    b.br(Flags::NONE, is_zero, (zero_blk, &[]), (ok_blk, &[]));

    b.begin(zero_blk);
    let zret = b.iconst(Ty::I32, 999);
    b.ret(&[zret]);

    b.begin(ok_blk);
    b.ret(&[prev_entry]);

    b.begin(miss);
    let mret = b.iconst(Ty::I32, 0);
    b.ret(&[mret]);

    let func = b.finish_checked().expect("builds");
    let prop = propagate(func.view(), TestHeap).expect("propagates");
    verify(prop.view()).expect("verified after propagate");
    let cleaned = dead(prop.view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified after dead");

    // Only the 2 tag-match `icmp`/`br`s remain; `prev_entry == 0` folded and `zero_blk` vanished.
    let icmps = ops(cleaned.view()).iter().filter(|&&op| op == Op::Icmp).count();
    let brs = ops(cleaned.view()).iter().filter(|&&op| op == Op::Br).count();
    assert_eq!(icmps, 2, "expected merged `prev_entry == 0` to fold:\n{}", print(cleaned.view()));
    assert_eq!(brs, 2, "expected dead `cbz` in merge block to vanish:\n{}", print(cleaned.view()));

    let cases: &[[u128; 4]] = &[
        [0x40_0010, 0, 0, 0],
        [0, 0, 0x40_0020, 0],
        [0, 0, 0, 0],
        [0x80_0000, 0, 0xc0_0077, 0x80_0000],
    ];
    for &[a0, b0, a1, b1] in cases {
        let args = [Val::Int(a0), Val::Int(b0), Val::Int(a1), Val::Int(b1)];
        let before = run_in(func.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "mismatch on {args:?}");
    }
}

/// Negative control: bit 21 (`0x200000`) is strictly below `0x400000`, so `(a ^ (y | 0x200000))
/// <u 0x400000` can hold when `a == 0` (`y = 0`); `a == 0` MUST NOT fold.
#[test]
fn xor_range_bit_below_bound_does_not_fold_eq_zero() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (a, y) = (b.param(Ty::I32), b.param(Ty::I32));
    let bit21 = b.iconst(Ty::I32, 0x20_0000);
    let bound = b.iconst(Ty::I32, 0x40_0000);
    let tagged = b.binary(Op::Or, Flags::NONE, y, bit21);
    let diff = b.binary(Op::Xor, Flags::NONE, a, tagged);
    let cond = b.icmp(IntCond::Ult, diff, bound);
    b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));

    b.begin(hit);
    let zero = b.iconst(Ty::I32, 0);
    let is_zero = b.icmp(IntCond::Eq, a, zero);
    let was_zero = b.iconst(Ty::I32, 111);
    let was_nz = b.iconst(Ty::I32, 222);
    let res = b.select(Flags::NONE, is_zero, was_zero, was_nz);
    b.ret(&[res]);

    b.begin(miss);
    let mret = b.iconst(Ty::I32, 333);
    b.ret(&[mret]);

    let func = b.finish_checked().expect("builds");
    let cleaned = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified");

    // `a == 0` must NOT fold: both `icmp`s and the `select` stay intact.
    assert_eq!(
        ops(cleaned.view()).iter().filter(|&&op| op == Op::Icmp).count(),
        2,
        "bit 21 < 22 must not fold `a == 0`:\n{}",
        print(cleaned.view())
    );
    assert!(ops(cleaned.view()).contains(&Op::Select), "{}", print(cleaned.view()));

    // On `(a = 0, y = 0)`: `(0 ^ 0x200000) < 0x400000` is true AND `a == 0` is true -> returns 111.
    let ran_zero = run_in(cleaned.view(), &[Val::Int(0), Val::Int(0)], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran_zero), 111);
    let ran_nz = run_in(cleaned.view(), &[Val::Int(1), Val::Int(0)], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&ran_nz), 222);
}

/// Negative control: 2-predecessor merge where one edge satisfies XOR-range but the other passes
/// `0` into the merge parameter; `p == 0` in the merge block MUST NOT fold.
#[test]
fn xor_range_two_pred_merge_with_zero_edge_does_not_fold_param_eq_zero() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, fallback, hit, zero_blk, ok_blk] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (pl0, y0) = (b.param(Ty::I32), b.param(Ty::I32));
    let bit22 = b.iconst(Ty::I32, 0x40_0000);
    let el0 = b.binary(Op::Or, Flags::NONE, y0, bit22);
    let d0 = b.binary(Op::Xor, Flags::NONE, pl0, el0);
    let hit0 = b.icmp(IntCond::Ult, d0, bit22);
    b.br(Flags::NONE, hit0, (hit, &[pl0]), (fallback, &[]));

    b.begin(fallback);
    let zero_arg = b.iconst(Ty::I32, 0);
    b.jump((hit, &[zero_arg]));

    b.begin(hit);
    let p = b.param(Ty::I32);
    let zero = b.iconst(Ty::I32, 0);
    let is_zero = b.icmp(IntCond::Eq, p, zero);
    b.br(Flags::NONE, is_zero, (zero_blk, &[]), (ok_blk, &[]));

    b.begin(zero_blk);
    let zret = b.iconst(Ty::I32, 55);
    b.ret(&[zret]);

    b.begin(ok_blk);
    b.ret(&[p]);

    let func = b.finish_checked().expect("builds");
    let cleaned = dead(propagate(func.view(), TestHeap).expect("propagates").view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified");

    // Both `icmp`s and both `br`s must remain since `fallback` passes `0`.
    assert_eq!(
        ops(cleaned.view()).iter().filter(|&&op| op == Op::Icmp).count(),
        2,
        "merge with 0-arg edge must not fold `p == 0`:\n{}",
        print(cleaned.view())
    );
    assert_eq!(
        ops(cleaned.view()).iter().filter(|&&op| op == Op::Br).count(),
        2,
        "merge with 0-arg edge must keep `p == 0` branch:\n{}",
        print(cleaned.view())
    );

    // Fallback edge passes 0 -> returns 55; XOR-range hit passes 0x40_0010 -> returns 0x40_0010.
    let via_zero = run_in(cleaned.view(), &[Val::Int(0), Val::Int(0)], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&via_zero), 55);
    let via_hit = run_in(cleaned.view(), &[Val::Int(0x40_0010), Val::Int(0)], FUEL, TestHeap).expect("runs");
    assert_eq!(returned_int(&via_hit), 0x40_0010);
}

/// Packed `Option<u8>` / `Result<u8, ()>` discriminant extraction:
/// - `Trunc(Shl(Zext(x_i8 -> i16), 8) -> i8)` folds to `0` and collapses `Switch` to arm 0;
/// - `Trunc(Or(Shl(Zext(x_i8 -> i16), 8), 1) -> i8)` folds to `1` and collapses `Switch` to arm 1.
#[test]
fn prop_folds_packed_enum_tag_trunc_and_collapses_switch() {
    // Case 1: tag == 0 via `Shl(Zext(x_i8 -> i16), 8)` -> `Trunc(-> i8)` -> `Switch`.
    let func0 = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, arm0, arm1, default_blk] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I8);
        let x16 = b.convert(Op::Zext, Flags::NONE, Ty::I16, x);
        let c8 = b.iconst(Ty::I16, 8);
        let packed = b.binary(Op::Shl, Flags::NONE, x16, c8);
        let tag = b.convert(Op::Trunc, Flags::NONE, Ty::I8, packed);
        b.switch(tag, (default_blk, &[]), &[(0, (arm0, &[])), (1, (arm1, &[]))]);

        b.begin(arm0);
        let x32 = b.convert(Op::Zext, Flags::NONE, Ty::I32, x);
        b.ret(&[x32]);

        b.begin(arm1);
        let v1 = b.iconst(Ty::I32, 111);
        b.ret(&[v1]);

        b.begin(default_blk);
        let vd = b.iconst(Ty::I32, 222);
        b.ret(&[vd]);

        b.finish_checked().expect("builds tag-0 switch")
    };

    let prop0 = propagate(func0.view(), TestHeap).expect("propagates tag-0");
    verify(prop0.view()).expect("verified tag-0 after propagate");
    assert!(!ops(prop0.view()).contains(&Op::Trunc), "{}", print(prop0.view()));
    assert!(!ops(prop0.view()).contains(&Op::Switch), "{}", print(prop0.view()));

    let cleaned0 = dead(prop0.view(), TestHeap).expect("cleans tag-0");
    verify(cleaned0.view()).expect("verified tag-0 after dead");
    assert!(!ops(cleaned0.view()).contains(&Op::Trunc), "{}", print(cleaned0.view()));
    assert!(!ops(cleaned0.view()).contains(&Op::Switch), "{}", print(cleaned0.view()));
    assert_eq!(cleaned0.view().blocks(), 1, "{}", print(cleaned0.view()));

    for xv in [0u128, 1, 42, 255] {
        let args = [Val::Int(xv)];
        let before = run_in(func0.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned0.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "tag-0 mismatch on x={xv}");
        assert_eq!(returned_int(&after), xv);
    }

    // Case 2: tag == 1 via `Or(Shl(Zext(x_i8 -> i16), 8), 1)` -> `Trunc(-> i8)` -> `Switch`.
    let func1 = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, arm0, arm1, default_blk] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I8);
        let x16 = b.convert(Op::Zext, Flags::NONE, Ty::I16, x);
        let c8 = b.iconst(Ty::I16, 8);
        let sh = b.binary(Op::Shl, Flags::NONE, x16, c8);
        let c1 = b.iconst(Ty::I16, 1);
        let packed = b.binary(Op::Or, Flags::NONE, sh, c1);
        let tag = b.convert(Op::Trunc, Flags::NONE, Ty::I8, packed);
        b.switch(tag, (default_blk, &[]), &[(0, (arm0, &[])), (1, (arm1, &[]))]);

        b.begin(arm0);
        let v0 = b.iconst(Ty::I32, 10);
        b.ret(&[v0]);

        b.begin(arm1);
        let x32 = b.convert(Op::Zext, Flags::NONE, Ty::I32, x);
        let k = b.iconst(Ty::I32, 100);
        let sum = b.binary(Op::Add, Flags::NONE, x32, k);
        b.ret(&[sum]);

        b.begin(default_blk);
        let vd = b.iconst(Ty::I32, 222);
        b.ret(&[vd]);

        b.finish_checked().expect("builds tag-1 switch")
    };

    let prop1 = propagate(func1.view(), TestHeap).expect("propagates tag-1");
    verify(prop1.view()).expect("verified tag-1 after propagate");
    assert!(!ops(prop1.view()).contains(&Op::Trunc), "{}", print(prop1.view()));
    assert!(!ops(prop1.view()).contains(&Op::Switch), "{}", print(prop1.view()));

    let cleaned1 = dead(prop1.view(), TestHeap).expect("cleans tag-1");
    verify(cleaned1.view()).expect("verified tag-1 after dead");
    assert!(!ops(cleaned1.view()).contains(&Op::Trunc), "{}", print(cleaned1.view()));
    assert!(!ops(cleaned1.view()).contains(&Op::Switch), "{}", print(cleaned1.view()));
    assert_eq!(cleaned1.view().blocks(), 1, "{}", print(cleaned1.view()));

    for xv in [0u128, 1, 42, 255] {
        let args = [Val::Int(xv)];
        let before = run_in(func1.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned1.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "tag-1 mismatch on x={xv}");
        assert_eq!(returned_int(&after), xv + 100);
    }
}

/// Negative guard: `Or(Shl(Zext(x_i8 -> i16), 8), Zext(tag_i1 -> i16))` has an unknown bit 0,
/// so `Trunc(-> i8)` and the downstream `Switch` MUST remain live.
#[test]
fn prop_does_not_fold_unknown_packed_enum_tag() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I8), Param::of(Ty::I1)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let [entry, arm0, arm1, default_blk] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (x, tag_i1) = (b.param(Ty::I8), b.param(Ty::I1));
    let x16 = b.convert(Op::Zext, Flags::NONE, Ty::I16, x);
    let c8 = b.iconst(Ty::I16, 8);
    let sh = b.binary(Op::Shl, Flags::NONE, x16, c8);
    let tag16 = b.convert(Op::Zext, Flags::NONE, Ty::I16, tag_i1);
    let packed = b.binary(Op::Or, Flags::NONE, sh, tag16);
    let tag = b.convert(Op::Trunc, Flags::NONE, Ty::I8, packed);
    b.switch(tag, (default_blk, &[]), &[(0, (arm0, &[])), (1, (arm1, &[]))]);

    b.begin(arm0);
    let x32 = b.convert(Op::Zext, Flags::NONE, Ty::I32, x);
    b.ret(&[x32]);

    b.begin(arm1);
    let v1 = b.iconst(Ty::I32, 99);
    b.ret(&[v1]);

    b.begin(default_blk);
    let vd = b.iconst(Ty::I32, 222);
    b.ret(&[vd]);

    let func = b.finish_checked().expect("builds unknown-tag switch");
    let prop = propagate(func.view(), TestHeap).expect("propagates");
    verify(prop.view()).expect("verified after propagate");
    let cleaned = dead(prop.view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified after dead");

    assert!(ops(cleaned.view()).contains(&Op::Trunc), "unknown tag trunc must stay:\n{}", print(cleaned.view()));
    assert!(ops(cleaned.view()).contains(&Op::Switch), "unknown tag switch must stay:\n{}", print(cleaned.view()));

    for (xv, tv, want) in [(0u128, 0u128, 0u128), (42, 0, 42), (42, 1, 99), (255, 1, 99)] {
        let args = [Val::Int(xv), Val::Int(tv)];
        let before = run_in(func.view(), &args, FUEL, TestHeap).expect("before runs");
        let after = run_in(cleaned.view(), &args, FUEL, TestHeap).expect("after runs");
        assert_eq!(before, after, "mismatch on (x={xv}, tag={tv})");
        assert_eq!(returned_int(&after), want);
    }
}

#[test]
fn prop_folds_float_int_conversions_and_fdiv_bit_exact_against_eval() {
    // 1. 2⁻⁵³ folds to exact `FconstWide(0x3ca0_0000_0000_0000)`
    //    with zero `UitoFp` and zero `Fdiv`.
    let func = one_block(Ty::F64, |b| {
        let one = b.fconst(Ty::F64, u128::from(1.0f64.to_bits()));
        let denom_i = b.iconst(Ty::I64, 1u128 << 53);
        let denom_f = b.convert(Op::UitoFp, Flags::NONE, Ty::F64, denom_i);
        b.binary(Op::Fdiv, Flags::NONE, one, denom_f)
    });
    let prop = propagate(func.view(), TestHeap).expect("propagates");
    verify(prop.view()).expect("verified after propagate");
    let cleaned = dead(prop.view(), TestHeap).expect("cleans");
    verify(cleaned.view()).expect("verified after dead");

    let cleaned_ops = ops(cleaned.view());
    assert!(!cleaned_ops.contains(&Op::UitoFp), "UitoFp must fold away:\n{}", print(cleaned.view()));
    assert!(!cleaned_ops.contains(&Op::Fdiv), "Fdiv must fold away:\n{}", print(cleaned.view()));
    assert!(cleaned_ops.contains(&Op::FconstWide), "expected FconstWide:\n{}", print(cleaned.view()));

    let before = run_in(func.view(), &[], FUEL, TestHeap).expect("before runs");
    let after = run_in(cleaned.view(), &[], FUEL, TestHeap).expect("after runs");
    assert_eq!(before, after);
    assert_eq!(returned_int(&after), 0x3ca0_0000_0000_0000u128);

    // 2. Differential check across SitoFp, UitoFp, Fpext, Fptrunc, FptoUi, FptoSi, Bitcast
    //    including negative, NaN, and out-of-range saturation cases.
    let cases: &[(Op, Ty, Ty, u128)] = &[
        (Op::SitoFp, Ty::I32, Ty::F64, u128::from(u32::from_ne_bytes((-42i32).to_ne_bytes()))),
        (Op::SitoFp, Ty::I64, Ty::F32, u128::from(u64::from_ne_bytes(i64::MIN.to_ne_bytes()))),
        (Op::UitoFp, Ty::I64, Ty::F64, u128::from(u64::MAX)),
        (Op::Fpext, Ty::F32, Ty::F64, u128::from((-3.25f32).to_bits())),
        (Op::Fptrunc, Ty::F64, Ty::F32, u128::from(core::f64::consts::PI.to_bits())),
        (Op::FptoUi, Ty::F64, Ty::I32, u128::from(42.9f64.to_bits())),
        (Op::FptoUi, Ty::F64, Ty::I32, u128::from((-5.0f64).to_bits())),
        (Op::FptoUi, Ty::F64, Ty::I32, u128::from(f64::NAN.to_bits())),
        (Op::FptoUi, Ty::F64, Ty::I32, u128::from(1e30f64.to_bits())),
        (Op::FptoSi, Ty::F64, Ty::I32, u128::from((-42.9f64).to_bits())),
        (Op::FptoSi, Ty::F64, Ty::I32, u128::from(f64::NAN.to_bits())),
        (Op::FptoSi, Ty::F64, Ty::I32, u128::from(1e30f64.to_bits())),
        (Op::FptoSi, Ty::F64, Ty::I32, u128::from((-1e30f64).to_bits())),
        (Op::Bitcast, Ty::I64, Ty::F64, u128::from(0x3ff0_0000_0000_0000u64)),
        (Op::Bitcast, Ty::F32, Ty::I32, u128::from((-0.0f32).to_bits())),
    ];

    for &(op, src_ty, dst_ty, bits) in cases {
        let cfunc = one_block(dst_ty, |b| {
            let src = if src_ty.is_float() {
                b.fconst(src_ty, bits)
            } else {
                b.iconst(src_ty, bits)
            };
            b.convert(op, Flags::NONE, dst_ty, src)
        });
        let cprop = propagate(cfunc.view(), TestHeap).expect("propagates");
        let cclean = dead(cprop.view(), TestHeap).expect("cleans");
        verify(cclean.view()).expect("verified");

        assert!(
            !ops(cclean.view()).contains(&op),
            "op {op:?} ({src_ty:?} -> {dst_ty:?}, {bits:#x}) failed to fold:\n{}",
            print(cclean.view())
        );
        let expect = run_in(cfunc.view(), &[], FUEL, TestHeap).expect("before eval");
        let got = run_in(cclean.view(), &[], FUEL, TestHeap).expect("after eval");
        assert_eq!(expect, got, "bit-exact mismatch for {op:?} ({src_ty:?} -> {dst_ty:?}, {bits:#x})");
    }
}
