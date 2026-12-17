//! Check both the dependency path and the result of the rewritten expression.

use blaze_own::testing::TestHeap;

use super::{
    reassoc::reassociate,
    sound_tests::must_ok,
    validate::{ValidationOpts, validate_equivalence},
};
use crate::{
    Block, BlockKind, Builder, Flags, Full, Func, IntCond, Op, Ty, Value, View,
    builder::{Param, Variadic},
    func::Conv,
    print, verify,
};

fn entry() -> (Builder<TestHeap, Full>, [Value; 4]) {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let i = Param::of(Ty::I64);
    let sig = b.sig(Conv::C, Variadic::No, &[i; 4], &[i]);
    b.set_signature(sig);
    let start = b.create_block(BlockKind::Normal);
    b.begin(start);
    let args = [(); 4].map(|_| b.param(Ty::I64));
    (b, args)
}

fn chain(op: Op, flags: Flags, immediate: bool) -> Func<TestHeap> {
    let (mut b, [e, a, f, w]) = entry();
    let five = b.iconst(Ty::I64, 5);
    let late = b.binary(Op::Rotl, Flags::NONE, a, five);
    let x = b.binary(op, flags, e, late);
    let y = b.binary(op, flags, x, f);
    let mut result = b.binary(op, flags, y, w);
    if immediate {
        let k = b.iconst(Ty::I64, 17);
        result = b.binary(op, flags, result, k);
    }
    b.ret(&[result]);
    must_ok(b.finish_checked())
}

fn rewrite(before: &Func<TestHeap>) -> Func<TestHeap> {
    let after = must_ok(reassociate(before.view(), TestHeap));
    must_ok(verify(after.view()));
    let report = crate::simplify::validate::test_report(validate_equivalence(
        before.view(), after.view(), ValidationOpts::default_fast(), TestHeap,
    ));
    assert!(report.is_valid(), "{:?}", &*report);
    after
}

fn returned(view: View<'_>, block: Block) -> Value {
    view.operands(view.terminator(block)).values().get(0)
}

fn pair(view: View<'_>, value: Value, op: Op) -> [Value; 2] {
    let at = value.index();
    assert_eq!(view.op(at), op, "{}", print(view));
    let mut operands = view.operands(at);
    [operands.value(), operands.value()]
}

// Entry parameters and immediates are available at depth zero.
fn depth(view: View<'_>, value: Value) -> u32 {
    let mut longest = 0;
    view.each_value(value.index(), |v| longest = longest.max(1 + depth(view, Value(v))));
    longest
}

#[test]
fn rotate_joins_after_the_three_ready_leaves() {
    for op in [Op::Add, Op::And, Op::Or, Op::Xor, Op::Smin, Op::Smax, Op::Umin, Op::Umax] {
        let before = chain(op, Flags::NONE, false);
        let after = rewrite(&before);
        let v = after.view();
        let result = returned(v, Block(0));
        assert_eq!(depth(before.view(), returned(before.view(), Block(0))), 4);
        assert_eq!(depth(v, result), 3);
        let [second, rotate] = pair(v, result, op);
        let [first, w] = pair(v, second, op);
        let [e, f] = pair(v, first, op);
        let [a, five] = pair(v, rotate, Op::Rotl);
        assert_eq!([e, a, f, w], [Value(0), Value(1), Value(2), Value(3)]);
        assert_eq!(v.operands(five.index()).imm(), 5);
    }
}

#[test]
fn immediate_stays_on_the_outer_add() {
    let after = rewrite(&chain(Op::Add, Flags::NONE, true));
    let v = after.view();
    let [inner, constant] = pair(v, returned(v, Block(0)), Op::Add);
    assert_eq!(v.op(constant.index()), Op::Iconst);
    assert_eq!(v.operands(constant.index()).imm(), 17);
    assert_eq!(depth(v, inner), 3);
}

#[test]
fn loop_accumulator_joins_last() {
    let (mut b, [init, x, y, z]) = entry();
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[init, zero]));
    b.begin(header);
    let acc = b.param(Ty::I64);
    let iteration = b.param(Ty::I64);
    let a = b.binary(Op::Add, Flags::NONE, acc, x);
    let c = b.binary(Op::Add, Flags::NONE, a, y);
    let sum = b.binary(Op::Add, Flags::NONE, c, z);
    let again = b.icmp(IntCond::Eq, iteration, zero);
    b.br(Flags::NONE, again, (header, &[sum, one]), (exit, &[]));
    b.begin(exit);
    b.ret(&[sum]);
    let after = rewrite(&must_ok(b.finish_checked()));
    let v = after.view();
    let [partial, last] = pair(v, returned(v, exit), Op::Add);
    assert_eq!(last.index(), v.params(header).start);
    let [xy, third] = pair(v, partial, Op::Add);
    assert_eq!(third, z);
    assert_eq!(pair(v, xy, Op::Add), [x, y]);
}

#[test]
fn division_and_subtraction_are_barriers() {
    for op in [Op::Sdiv, Op::Sub] {
        let before = chain(op, Flags::NONE, false);
        let after = rewrite(&before);
        assert_eq!(print(before.view()), print(after.view()));
    }
}

#[test]
fn unreachable_self_reference_is_not_a_tree() {
    let (mut b, [x, y, _, _]) = entry();
    let orphan = b.create_block(BlockKind::Normal);
    b.ret(&[x]);
    b.begin(orphan);
    let inner = b.binary(Op::Add, Flags::NONE, x, y);
    let this = Value(inner.0 + 1);
    let root = b.binary(Op::Add, Flags::NONE, inner, this);
    assert_eq!(root, this);
    b.ret(&[root]);
    let before = must_ok(b.finish_checked());
    assert!(must_ok(super::reassoc::try_reassociate(before.view(), TestHeap)).is_none());
}

#[test]
fn integer_promises_prevent_reassociation() {
    // eval::promises refuses these flags. Require the pass to decline the tree
    // entirely, including any change to which intermediate carries the promise.
    for (op, flags) in [(Op::Add, Flags::NSW), (Op::Add, Flags::NUW), (Op::Or, Flags::DISJOINT)] {
        let before = chain(op, flags, false);
        assert!(must_ok(super::reassoc::try_reassociate(before.view(), TestHeap)).is_none());
    }
}

#[test]
fn equal_depth_preserves_operand_order() {
    let (mut b, [x, y, a, shift]) = entry();
    let late = b.binary(Op::Rotl, Flags::NONE, a, shift);
    let pair = b.binary(Op::Add, Flags::NONE, x, y);
    let sum = b.binary(Op::Add, Flags::NONE, late, pair);
    b.ret(&[sum]);
    let before = must_ok(b.finish_checked());
    assert_eq!(print(before.view()), print(rewrite(&before).view()));
}

#[test]
fn first_add_can_move_past_a_later_operand_definition() {
    let (mut b, [x, y, a, shift]) = entry();
    let neg = b.unary(Op::Neg, Flags::NONE, a);
    let slow = b.binary(Op::Rotl, Flags::NONE, neg, shift);
    let first = b.binary(Op::Add, Flags::NONE, x, slow);
    let later = b.unary(Op::Neg, Flags::NONE, y);
    let sum = b.binary(Op::Add, Flags::NONE, first, later);
    b.ret(&[sum]);
    let after = rewrite(&must_ok(b.finish_checked()));
    let v = after.view();
    let [early, last] = pair(v, returned(v, Block(0)), Op::Add);
    let [left, right] = pair(v, early, Op::Add);
    assert_eq!(left, x);
    assert_eq!(v.op(right.index()), Op::Neg);
    assert_eq!(v.operands(right.index()).value(), y);
    assert_eq!(v.op(last.index()), Op::Rotl);
}

#[test]
fn carried_leaf_guard_refuses_forcing_param_after_dependent_leaf() {
    // `late = final_round(p)` transitively depends on loop-carried param `p`, so
    // `((p + k) + e) + late` must NOT force `p` last (which would regress the
    // recurrence to wait for `late` and then add `p` after it).
    let (mut b, [init, k, e, shift]) = entry();
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[init, zero]));
    b.begin(header);
    let p = b.param(Ty::I64);
    let iter = b.param(Ty::I64);
    let r1 = b.binary(Op::Rotl, Flags::NONE, p, shift);
    let late = b.binary(Op::Mul, Flags::NONE, r1, e);
    let pk = b.binary(Op::Add, Flags::NONE, p, k);
    let pke = b.binary(Op::Add, Flags::NONE, pk, e);
    let sum = b.binary(Op::Add, Flags::NONE, pke, late);
    let again = b.icmp(IntCond::Eq, iter, zero);
    b.br(Flags::NONE, again, (header, &[sum, one]), (exit, &[]));
    b.begin(exit);
    b.ret(&[sum]);
    let before = must_ok(b.finish_checked());
    assert!(
        must_ok(super::reassoc::try_reassociate(before.view(), TestHeap)).is_none(),
        "must not regress `((p + k) + e) + final_round(p)`"
    );
}

#[test]
fn carried_leaf_guard_still_moves_dependent_leaf_last() {
    // When `late = final_round(p)` starts deep inside `((late + p) + k) + e`,
    // refusing to force `p` last lets normal depth ordering place `late` last.
    let (mut b, [init, k, e, shift]) = entry();
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[init, zero]));
    b.begin(header);
    let p = b.param(Ty::I64);
    let iter = b.param(Ty::I64);
    let r1 = b.binary(Op::Rotl, Flags::NONE, p, shift);
    let late = b.binary(Op::Mul, Flags::NONE, r1, e);
    let lp = b.binary(Op::Add, Flags::NONE, late, p);
    let lpk = b.binary(Op::Add, Flags::NONE, lp, k);
    let sum = b.binary(Op::Add, Flags::NONE, lpk, e);
    let again = b.icmp(IntCond::Eq, iter, zero);
    b.br(Flags::NONE, again, (header, &[sum, one]), (exit, &[]));
    b.begin(exit);
    b.ret(&[sum]);
    let after = rewrite(&must_ok(b.finish_checked()));
    let v = after.view();
    let [_, last] = pair(v, returned(v, exit), Op::Add);
    assert_eq!(v.op(last.index()), Op::Mul, "dependent leaf must join last:\n{}", print(v));
}

#[test]
fn unique_derived_carried_leaf_joins_last() {
    // `m' = smin(smin(a, m + 1), b)` has `m` absent from the `smin` leaves and
    // `m + 1` as the unique leaf derived from `m`, so `m + 1` joins last.
    let (mut b, [init, a, c, _unused]) = entry();
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[init, zero]));
    b.begin(header);
    let m = b.param(Ty::I64);
    let iter = b.param(Ty::I64);
    let step = b.binary(Op::Add, Flags::NONE, m, one);
    let inner = b.binary(Op::Smin, Flags::NONE, a, step);
    let next = b.binary(Op::Smin, Flags::NONE, inner, c);
    let again = b.icmp(IntCond::Eq, iter, zero);
    b.br(Flags::NONE, again, (header, &[next, one]), (exit, &[]));
    b.begin(exit);
    b.ret(&[next]);
    let after = rewrite(&must_ok(b.finish_checked()));
    let v = after.view();
    let [pair_ac, last] = pair(v, returned(v, exit), Op::Smin);
    assert_eq!(v.op(last.index()), Op::Add, "derived `m + 1` must join last:\n{}", print(v));
    assert_eq!(pair(v, pair_ac, Op::Smin), [a, c]);
}

#[test]
fn duplicate_carried_param_is_not_forced_last() {
    // `((p + p) + x) + y`: `p` occurs twice, so do not force `p` last when
    // local depth does not strictly improve.
    let (mut b, [init, x, y, _unused]) = entry();
    let header = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[init, zero]));
    b.begin(header);
    let p = b.param(Ty::I64);
    let iter = b.param(Ty::I64);
    let pp = b.binary(Op::Add, Flags::NONE, p, p);
    let ppx = b.binary(Op::Add, Flags::NONE, pp, x);
    let sum = b.binary(Op::Add, Flags::NONE, ppx, y);
    let again = b.icmp(IntCond::Eq, iter, zero);
    b.br(Flags::NONE, again, (header, &[sum, one]), (exit, &[]));
    b.begin(exit);
    b.ret(&[sum]);
    let before = must_ok(b.finish_checked());
    assert!(must_ok(super::reassoc::try_reassociate(before.view(), TestHeap)).is_none());
}
