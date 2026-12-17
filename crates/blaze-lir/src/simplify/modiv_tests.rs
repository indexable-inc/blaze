//! Differential tests for a rolling checksum of round-robin indices.

use blaze_own::testing::TestHeap;

use super::reduce_mod_ivs;
use crate::tests::{must_ok, must_some};
use crate::{
    Block, BlockKind, Builder, Flags, Full, Func, IntCond, Op, Ty, View,
    builder::{Param, Variadic},
    eval::{Outcome, Val, run_in},
    func::Conv,
    verify_in,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Zero,
    Runtime,
    BelowLen,
    SharedStep,
    Pause,
    NoGuard,
    DoubleStep,
    SignedBound,
    VaryingLen,
}

fn round_robin(case: Case, ty: Ty) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let p = Param::of(ty);
    let sig = b.sig(Conv::C, Variadic::No, &[p; 3], &[p]);
    b.set_signature(sig);
    let [entry, header, check, body, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let [len, n, start] = [(); 3].map(|_| b.param(ty));
    let zero = b.iconst(ty, 0);
    if case == Case::BelowLen {
        let small = b.icmp(IntCond::Ult, start, len);
        b.br(Flags::NONE, small, (header, &[start, zero]), (exit, &[zero]));
    } else {
        let init = if case == Case::Zero { zero } else { start };
        b.jump((header, &[init, zero]));
    }

    b.begin(header);
    let i = b.param(ty);
    let acc = b.param(ty);
    let bound = if case == Case::SignedBound { IntCond::Slt } else { IntCond::Ult };
    let more = b.icmp(bound, i, n);
    b.br(Flags::NONE, more, (check, &[]), (exit, &[acc]));

    b.begin(check);
    let divisor = if case == Case::VaryingLen { b.binary(Op::Add, Flags::NONE, len, i) } else { len };
    let step = b.iconst(ty, if case == Case::DoubleStep { 2 } else { 1 });
    let next = b.binary(Op::Add, Flags::NONE, step, i);
    let empty = b.icmp(IntCond::Eq, divisor, zero);
    if case == Case::NoGuard {
        // The predecessor is unique, but neither outcome is known in the body.
        b.br(Flags::NONE, empty, (body, &[]), (body, &[]));
    } else {
        b.br(Flags::NONE, empty, (exit, &[acc]), (body, &[]));
    }

    b.begin(body);
    let k = b.binary(Op::Urem, Flags::NONE, i, divisor);
    let scale = b.iconst(ty, 31);
    let scaled = b.binary(Op::Mul, Flags::NONE, acc, scale);
    let sum = b.binary(Op::Add, Flags::NONE, scaled, k);
    if case == Case::SharedStep {
        let again = b.binary(Op::Urem, Flags::NONE, i, divisor);
        let both = b.binary(Op::Add, Flags::NONE, sum, again);
        let first = b.icmp(IntCond::Eq, i, start);
        b.br(Flags::NONE, first, (header, &[next, sum]), (header, &[next, both]));
    } else if case == Case::Pause {
        // Seed a zero accumulator without consuming the current index.
        let seed = b.icmp(IntCond::Eq, acc, zero);
        b.br(Flags::NONE, seed, (header, &[i, step]), (header, &[next, sum]));
    } else {
        b.jump((header, &[next, sum]));
    }

    b.begin(exit);
    let result = b.param(ty);
    b.ret(&[result]);
    must_ok(b.finish_checked())
}

fn count(v: View<'_>, op: Op) -> usize {
    (0..v.len()).filter(|&at| v.op(at) == op).count()
}

fn reduced(case: Case, ty: Ty) -> Func<TestHeap> {
    let before = round_robin(case, ty);
    let out = must_ok(reduce_mod_ivs(before.view(), TestHeap));
    let after = out.func.view();
    must_ok(verify_in(after, TestHeap));
    assert_eq!(out.stats.rem_reduced, if case == Case::SharedStep { 2 } else { 1 });
    assert_eq!(after.params(Block(1)).len(), 3);
    let max = if ty == Ty::I32 { u64::from(u32::MAX) } else { u64::MAX };
    for len in [0, 1, 2, 7, max - 1, max] {
        for (start, n) in [(0, 0), (0, 19), (3, 2), (3, 23), (17, 40), (max - 3, max)] {
            if case == Case::Zero && n == max {
                continue;
            }
            let args = [len, n, start].map(|x| Val::Int(u128::from(x)));
            let run = |v| must_ok(run_in(v, &args, 4096, TestHeap));
            let expected = run(before.view());
            assert!(matches!(expected, Outcome::Returned(_)));
            assert_eq!(run(after), expected, "{case:?} {ty:?} len={len} start={start} n={n}");
        }
    }
    out.func
}

#[test]
fn zero_start_needs_no_division() {
    for ty in [Ty::I32, Ty::I64] {
        let f = reduced(Case::Zero, ty);
        let v = f.view();
        assert_eq!(count(v, Op::Urem), 0);
        assert_eq!(count(v, Op::Select), 1);
        let mut select = v.operands(must_some((0..v.len()).find(|&j| v.op(j) == Op::Select)));
        let test = select.value().index();
        assert_eq!(v.op(test), Op::Icmp);
        assert_eq!(v.operands(test).int_cond(), IntCond::Eq);
        let reset = select.value().index();
        assert_eq!(v.op(reset), Op::Iconst);
        assert_eq!(v.operands(reset).imm(), 0);
        assert_eq!(v.op(select.value().index()), Op::Add);
    }
}

#[test]
fn runtime_seed_is_safe_even_when_len_is_zero_and_loop_is_skipped() {
    let f = reduced(Case::Runtime, Ty::I64);
    let v = f.view();
    assert_eq!(count(v, Op::Urem), 1);
    let rem = must_some(v.block(Block(0)).find(|&j| v.op(j) == Op::Urem));
    let mut args = v.operands(rem);
    let _start = args.value();
    assert_eq!(v.op(args.value().index()), Op::Select);
}

#[test]
fn entry_edge_bound_avoids_division() {
    let f = reduced(Case::BelowLen, Ty::I64);
    assert_eq!(count(f.view(), Op::Urem), 0);
}

#[test]
fn duplicate_remainders_and_back_edges_share_one_step() {
    let f = reduced(Case::SharedStep, Ty::I64);
    let v = f.view();
    assert_eq!(count(v, Op::Urem), 1);
    assert_eq!(count(v, Op::Select), 2);
    let mut branch = v.operands(v.terminator(Block(3)));
    let _cond = branch.value();
    assert_eq!(branch.target().args.get(2), branch.target().args.get(2));
}

#[test]
fn unchanged_back_edge_keeps_the_current_remainder() {
    let f = reduced(Case::Pause, Ty::I64);
    let v = f.view();
    let mut branch = v.operands(v.terminator(Block(3)));
    let _cond = branch.value();
    assert_eq!(branch.target().args.get(2).index(), v.params(Block(1)).start + 2);
}

#[test]
fn refuses_missing_nonzero_proof_nonunit_step_possible_wrap_and_variant_divisor() {
    for case in [Case::NoGuard, Case::DoubleStep, Case::SignedBound, Case::VaryingLen] {
        let before = round_robin(case, Ty::I64);
        let out = must_ok(reduce_mod_ivs(before.view(), TestHeap));
        must_ok(verify_in(out.func.view(), TestHeap));
        assert_eq!(out.stats.rem_reduced, 0, "{case:?}");
        assert_eq!(count(out.func.view(), Op::Urem), 1, "{case:?}");
    }
}
