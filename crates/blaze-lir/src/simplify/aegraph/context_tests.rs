use blaze_own::Alloc;

use super::{AegraphOpts, AegraphOutput, aegraph_optimize};
use crate::tests::{must_ok, must_ok_msg};
use crate::{
    Block, Flags, IntCond, Op, Ty, View,
    builder::{Builder, Full, MemAttrs, Param, Variadic},
    eval::{self, Outcome, Val},
    func::{BlockKind, Conv, MemAttrsRec},
    verify::verify_in,
};

fn builder<'a>(alloc: Alloc<'a>, params: &[Param]) -> Builder<Alloc<'a>, Full> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    b
}

fn optimize<'a>(view: View<'_>, alloc: Alloc<'a>) -> AegraphOutput<'a> {
    let out = must_ok_msg(aegraph_optimize(view, AegraphOpts::new(true), alloc), "aegraph optimizes");
    must_ok_msg(verify_in(out.func.view(), alloc), "optimized LIR verifies");
    out
}

fn count(view: View<'_>, op: Op) -> usize {
    (0..view.len()).filter(|&i| view.op(i) == op).count()
}

fn equivalent(before: View<'_>, after: View<'_>, args: &[Val], alloc: Alloc<'_>) {
    let a = must_ok_msg(eval::run_in(before, args, 10_000, alloc), "evaluate input");
    let b = must_ok_msg(eval::run_in(after, args, 10_000, alloc), "evaluate output");
    assert_eq!(a, b, "input {args:?}");
}

#[test]
fn frozen_read_does_not_acquire_a_conditional_initialization_requirement() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    for bits in [0, MemAttrsRec::NOUNDEF] {
        let mut b = builder(alloc, &[Param::of(Ty::PTR), Param::of(Ty::I1)]);
        let entry = b.create_block(BlockKind::Normal);
        let initialized = b.create_block(BlockKind::Normal);
        let unspecified = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let cond = b.param(Ty::I1);
        let attrs = MemAttrs { bits, ..MemAttrs::default() };
        let bytes = b.load(Ty::I64, Flags::NONE, ptr, 0, attrs);
        let frozen = b.unary(Op::Freeze, Flags::NONE, bytes);
        b.br(Flags::NONE, cond, (initialized, &[]), (unspecified, &[]));
        b.begin(initialized);
        let ordinary = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        b.ret(&[ordinary]);
        b.begin(unspecified);
        b.ret(&[frozen]);
        let func = must_ok_msg(b.finish_verified(), "conditional ordinary load");
        let out = optimize(func.view(), alloc);
        let v = out.func.view();
        assert_eq!(count(v, Op::Load), if bits == 0 { 2 } else { 1 });
        assert_eq!(count(v, Op::Freeze), 1);
    }
}

#[test]
fn constants_and_redundant_equality_stay_in_their_color() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I64)]);
    let entry = b.create_block(BlockKind::Normal);
    let equal = b.create_block(BlockKind::Normal);
    let unequal = b.create_block(BlockKind::Normal);
    let nonzero_check = b.create_block(BlockKind::Normal);
    let equal_body = b.create_block(BlockKind::Normal);
    let trap = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let two = b.iconst(Ty::I64, 2);
    let forty_two = b.iconst(Ty::I64, 42);
    let is_equal = b.icmp(IntCond::Eq, x, forty_two);
    b.br(Flags::NONE, is_equal, (equal, &[]), (unequal, &[]));

    b.begin(equal);
    let redundant = b.icmp(IntCond::Eq, forty_two, x);
    b.br(Flags::NONE, redundant, (nonzero_check, &[]), (trap, &[]));

    b.begin(nonzero_check);
    let nonzero = b.icmp(IntCond::Ne, x, zero);
    b.br(Flags::NONE, nonzero, (equal_body, &[]), (trap, &[]));

    b.begin(equal_body);
    let folded = b.binary(Op::Add, Flags::NONE, x, one);
    b.jump((merge, &[folded]));

    b.begin(unequal);
    let dynamic = b.binary(Op::Add, Flags::NONE, x, two);
    b.jump((merge, &[dynamic]));

    b.begin(trap);
    b.trap(1);

    b.begin(merge);
    let branch_result = b.param(Ty::I64);
    let dynamic = b.binary(Op::Add, Flags::NONE, x, one);
    let result = b.binary(Op::Xor, Flags::NONE, branch_result, dynamic);
    b.ret(&[result]);

    let input = must_ok_msg(b.finish_verified(), "equality diamond verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.contextual_branches_folded, 2);
    assert_eq!(out.stats.contextual_checks_eliminated, 2);
    assert!(out.stats.contextual_equalities_rewritten > 0);
    assert_eq!(count(v, Op::Add), 2, "the sibling and merge still compute with x");
    assert_eq!(count(v, Op::Trap), 0);
    assert!((0..v.len()).any(|i| v.op(i) == Op::Iconst && v.data.get(i) == Some(&43)));
    for x in [0, 41, 42, 43, u128::from(u64::MAX)] {
        equivalent(input.view(), v, &[Val::Int(x)], alloc);
    }
}

#[test]
fn contextual_congruence_reuses_a_dominating_expression() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I64), Param::of(Ty::I64)]);
    let entry = b.create_block(BlockKind::Normal);
    let equal = b.create_block(BlockKind::Normal);
    let unequal = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let one = b.iconst(Ty::I64, 1);
    let y_plus_one = b.binary(Op::Add, Flags::NONE, y, one);
    let neg_y = b.unary(Op::Neg, Flags::NONE, y);
    let different = b.icmp(IntCond::Ne, x, y);
    b.br(Flags::NONE, different, (unequal, &[]), (equal, &[]));

    for arm in [equal, unequal] {
        b.begin(arm);
        let x_plus_one = b.binary(Op::Add, Flags::NONE, x, one);
        let neg_x = b.unary(Op::Neg, Flags::NONE, x);
        b.jump((merge, &[x_plus_one, neg_x]));
    }

    b.begin(merge);
    let arm_value = b.param(Ty::I64);
    let arm_neg = b.param(Ty::I64);
    let add_delta = b.binary(Op::Xor, Flags::NONE, arm_value, y_plus_one);
    let neg_delta = b.binary(Op::Xor, Flags::NONE, arm_neg, neg_y);
    let result = b.binary(Op::Add, Flags::NONE, add_delta, neg_delta);
    b.ret(&[result]);

    let input = must_ok_msg(b.finish_verified(), "contextual congruence CFG verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert!(out.stats.contextual_equalities_rewritten > 0);
    assert_eq!(out.stats.contextual_branches_folded, 0);
    assert_eq!(count(v, Op::Add), 3, "only the equal arm can reuse y + 1");
    assert_eq!(count(v, Op::Neg), 2, "only the equal arm can reuse -y");
    for (x, y) in [(0, 0), (0, 1), (1, 0), (42, 42), (42, 53)] {
        equivalent(input.view(), v, &[Val::Int(x), Val::Int(y)], alloc);
    }
}

#[test]
fn non_null_edge_removes_only_the_guarded_pointer_check() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I1), Param::of(Ty::PTR)]);
    let entry = b.create_block(BlockKind::Normal);
    let guard = b.create_block(BlockKind::Normal);
    let guarded = b.create_block(BlockKind::Normal);
    let sibling = b.create_block(BlockKind::Normal);
    let guarded_trap = b.create_block(BlockKind::Normal);
    let sibling_trap = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);
    let merge_trap = b.create_block(BlockKind::Normal);
    let ok = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let choose = b.param(Ty::I1);
    let ptr = b.param(Ty::PTR);
    let null = b.null();
    b.br(Flags::NONE, choose, (guard, &[]), (sibling, &[]));

    b.begin(guard);
    let non_null = b.icmp(IntCond::Ne, ptr, null);
    b.br(Flags::NONE, non_null, (guarded, &[]), (merge, &[]));

    for (check, trap, safe) in [
        (guarded, guarded_trap, merge),
        (sibling, sibling_trap, merge),
        (merge, merge_trap, ok),
    ] {
        b.begin(check);
        let is_null = b.icmp(IntCond::Eq, null, ptr);
        b.br(Flags::NONE, is_null, (trap, &[]), (safe, &[]));
    }
    for (trap, code) in [(guarded_trap, 1), (sibling_trap, 2), (merge_trap, 3)] {
        b.begin(trap);
        b.trap(code);
    }

    b.begin(ok);
    let result = b.iconst(Ty::I64, 7);
    b.ret(&[result]);

    let input = must_ok_msg(b.finish_verified(), "pointer check CFG verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.contextual_branches_folded, 1);
    assert_eq!(out.stats.contextual_checks_eliminated, 1);
    assert_eq!(count(v, Op::Trap), 2, "sibling and merge traps survive");
    for choose in [0, 1] {
        for offset in [0, 31] {
            let args = [Val::Int(choose), Val::Ptr { slot: Val::NO_SLOT, offset }];
            equivalent(input.view(), v, &args, alloc);
        }
    }
}

#[test]
fn bounds_checks_respect_edge_dominance_and_same_targets() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I1)]);
    let entry = b.create_block(BlockKind::Normal);
    let guard = b.create_block(BlockKind::Normal);
    let guarded = b.create_block(BlockKind::Normal);
    let bypass = b.create_block(BlockKind::Normal);
    let same_target = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);
    let guarded_trap = b.create_block(BlockKind::Normal);
    let same_target_trap = b.create_block(BlockKind::Normal);
    let merge_trap = b.create_block(BlockKind::Normal);
    let ok = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let i = b.param(Ty::I64);
    let len = b.param(Ty::I64);
    let choose = b.param(Ty::I1);
    b.br(Flags::NONE, choose, (guard, &[]), (bypass, &[]));

    b.begin(guard);
    let in_bounds = b.icmp(IntCond::Ule, i, len);
    b.br(Flags::NONE, in_bounds, (guarded, &[]), (merge, &[]));

    b.begin(bypass);
    let in_bounds = b.icmp(IntCond::Ule, i, len);
    b.br(Flags::NONE, in_bounds, (same_target, &[]), (same_target, &[]));

    for (check, trap, safe) in [
        (guarded, guarded_trap, merge),
        (same_target, same_target_trap, merge),
        (merge, merge_trap, ok),
    ] {
        b.begin(check);
        let bad = b.icmp(IntCond::Ult, len, i);
        b.br(Flags::NONE, bad, (trap, &[]), (safe, &[]));
    }
    for (trap, code) in [(guarded_trap, 1), (same_target_trap, 2), (merge_trap, 3)] {
        b.begin(trap);
        b.trap(code);
    }

    b.begin(ok);
    b.ret(&[i]);

    let input = must_ok_msg(b.finish_verified(), "critical-edge CFG verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.contextual_branches_folded, 1);
    assert_eq!(out.stats.contextual_checks_eliminated, 1);
    assert_eq!(count(v, Op::Trap), 2, "critical edge and same-target checks survive");
    for choose in [0, 1] {
        for (i, len) in [(0, 0), (0, 1), (1, 0), (4, 4), (7, 8), (u128::from(u64::MAX), 0)] {
            equivalent(input.view(), v, &[Val::Int(i), Val::Int(len), Val::Int(choose)], alloc);
        }
    }
}

#[test]
fn loop_guard_eliminates_the_body_check() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I64), Param::of(Ty::I64)]);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let latch = b.create_block(BlockKind::Normal);
    let body_trap = b.create_block(BlockKind::Normal);
    let after_loop = b.create_block(BlockKind::Normal);
    let exit_trap = b.create_block(BlockKind::Normal);
    let ok = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let len = b.param(Ty::I64);
    let limit = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[zero]));

    b.begin(header);
    let i = b.param(Ty::I64);
    let in_bounds = b.icmp(IntCond::Ult, i, len);
    b.br(Flags::NONE, in_bounds, (body, &[]), (after_loop, &[]));

    b.begin(body);
    let bad = b.icmp(IntCond::Uge, i, len);
    b.br(Flags::NONE, bad, (body_trap, &[]), (latch, &[]));

    b.begin(latch);
    let next = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[next]));

    b.begin(after_loop);
    let bad = b.icmp(IntCond::Uge, i, limit);
    b.br(Flags::NONE, bad, (exit_trap, &[]), (ok, &[]));

    b.begin(body_trap);
    b.trap(1);
    b.begin(exit_trap);
    b.trap(2);
    b.begin(ok);
    b.ret(&[i]);

    let input = must_ok_msg(b.finish_verified(), "loop CFG verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.contextual_branches_folded, 1);
    assert_eq!(out.stats.contextual_checks_eliminated, 1);
    assert_eq!(count(v, Op::Trap), 1, "post-loop check remains");
    for (len, limit) in [(0, 0), (0, 1), (3, 0), (3, 3), (3, 4), (11, 12)] {
        equivalent(input.view(), v, &[Val::Int(len), Val::Int(limit)], alloc);
    }
}

#[test]
fn signed_guard_implies_a_weaker_constant_bound() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I64)]);
    let entry = b.create_block(BlockKind::Normal);
    let lower_bounded = b.create_block(BlockKind::Normal);
    let below_bound = b.create_block(BlockKind::Normal);
    let trap = b.create_block(BlockKind::Normal);
    let ok = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I64);
    let minus_four = b.iconst(Ty::I64, u128::from(u64::MAX - 3));
    let minus_five = b.iconst(Ty::I64, u128::from(u64::MAX - 4));
    let too_small = b.icmp(IntCond::Slt, x, minus_four);
    b.br(Flags::NONE, too_small, (below_bound, &[]), (lower_bounded, &[]));

    b.begin(lower_bounded);
    let stronger_than_check = b.icmp(IntCond::Sgt, x, minus_five);
    b.br(Flags::NONE, stronger_than_check, (ok, &[]), (trap, &[]));

    b.begin(trap);
    b.trap(1);
    b.begin(ok);
    b.ret(&[x]);
    b.begin(below_bound);
    b.ret(&[minus_four]);

    let input = must_ok_msg(b.finish_verified(), "signed bounds CFG verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.contextual_branches_folded, 1);
    assert_eq!(out.stats.contextual_checks_eliminated, 1);
    assert_eq!(count(v, Op::Trap), 0);
    for x in [i64::MIN, -6, -5, -4, -3, 0, i64::MAX] {
        equivalent(input.view(), v, &[Val::Int(u128::from(u64::from_ne_bytes(x.to_ne_bytes())))], alloc);
    }
}

#[test]
fn nested_sibling_colors_share_the_base_classes() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut b = builder(alloc, &[Param::of(Ty::I1); 3]);
    let blocks: [Block; 15] = core::array::from_fn(|_| b.create_block(BlockKind::Normal));
    b.begin(blocks[0]);
    let conds = [b.param(Ty::I1), b.param(Ty::I1), b.param(Ty::I1)];
    b.br(Flags::NONE, conds[0], (blocks[1], &[]), (blocks[2], &[]));

    for i in 1..7 {
        b.begin(blocks[i]);
        let condition = conds[if i < 3 { 1 } else { 2 }];
        b.br(Flags::NONE, condition, (blocks[2 * i + 1], &[]), (blocks[2 * i + 2], &[]));
    }
    for (i, &leaf) in (0u128..).zip(blocks[7..].iter()) {
        b.begin(leaf);
        // The last condition is 1 on every left edge and 0 on every right edge.
        let bit = b.convert(Op::Zext, Flags::NONE, Ty::I64, conds[2]);
        let tag = b.iconst(Ty::I64, i * 2);
        let result = b.binary(Op::Add, Flags::NONE, bit, tag);
        b.ret(&[result]);
    }

    let input = must_ok_msg(b.finish_verified(), "three-level branch tree verifies");
    let out = optimize(input.view(), alloc);
    let v = out.func.view();
    assert_eq!(out.stats.colors_entered, 14);
    assert_eq!(out.stats.max_color_depth, 3);
    assert!(out.stats.eclasses_created <= must_ok(u32::try_from(input.view().len())));
    assert_eq!(count(v, Op::Br), 7, "sibling colors preserve each guard");
    for i in 0..8u128 {
        let args = [Val::Int((i >> 2) & 1), Val::Int((i >> 1) & 1), Val::Int(i & 1)];
        let outcome = must_ok_msg(eval::run_in(v, &args, 10_000, alloc), "evaluate tree");
        let Outcome::Returned(values) = outcome else { panic!("expected a leaf return") };
        assert_eq!(values.as_slice(), &[Val::Int((7 - i) * 2 + (i & 1))]);
        equivalent(input.view(), v, &args, alloc);
    }
}
