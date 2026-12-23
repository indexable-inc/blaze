//! Check both the dependency path and the result of the rewritten expression.

use blaze_ids::ContentId;
use blaze_own::testing::TestHeap;

use super::{
    AegraphOpts, AlgebraicLawTable, CallAlgebraicSpec, aegraph_optimize_with_laws,
    algebraic_law_cert_digest, defined_param, reassociate_with_laws, simplify_with_laws,
    reassoc::reassociate,
    sound_tests::must_ok,
    validate::{ValidationOpts, validate_equivalence},
};
use crate::{
    AlgebraicLaws, Block, BlockKind, Builder, Flags, Full, Func, IntCond, Op, Ty, Value, View,
    body::{Bodies, BodyId},
    builder::{Param, Variadic},
    func::{Conv, RefId, RefKind},
    inline::TRIVIAL,
    print, verify,
};

fn entry() -> (Builder<TestHeap, Full>, [Value; 4]) {
    entry_with(Param::of(Ty::I64))
}

fn entry_with(i: Param) -> (Builder<TestHeap, Full>, [Value; 4]) {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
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

const ROOT: BodyId = BodyId([1; 32]);
const SECOND_ROOT: BodyId = BodyId([4; 32]);
const CALLEE: ContentId = ContentId([2; 32]);
const OTHER: ContentId = ContentId([3; 32]);

struct External;

impl Bodies for External {
    fn callee(&self, _: BodyId, _: RefId) -> Option<(BodyId, View<'_>)> {
        None
    }

    fn callee_content(&self, from: BodyId, reference: RefId) -> Option<ContentId> {
        if (from, reference) == (ROOT, RefId(0)) {
            Some(CALLEE)
        } else if matches!((from, reference), (ROOT, RefId(1)) | (SECOND_ROOT, RefId(0))) {
            Some(OTHER)
        } else {
            None
        }
    }
}

pub(super) fn bound<'a>(view: View<'a>, rows: &'a [CallAlgebraicSpec]) -> AlgebraicLawTable<'a> {
    AlgebraicLawTable::new(rows).for_body(view, ROOT, &External)
}

fn spec_for(callee: ContentId, laws: AlgebraicLaws) -> CallAlgebraicSpec {
    let witness = [5; 32];
    let cert = algebraic_law_cert_digest(callee, laws, Some(17), witness);
    must_ok(CallAlgebraicSpec::verified(callee, laws, Some(17), witness, cert)
        .ok_or("valid proof rejected"))
}

pub(super) fn call_spec(laws: AlgebraicLaws) -> CallAlgebraicSpec {
    spec_for(CALLEE, laws)
}

#[test]
fn nonempty_call_laws_require_a_witness() {
    for laws in [AlgebraicLaws::ASSOCIATIVE, AlgebraicLaws::NONE] {
        let cert = algebraic_law_cert_digest(CALLEE, laws, None, [0; 32]);
        let spec = CallAlgebraicSpec::verified(CALLEE, laws, None, [0; 32], cert);
        assert_eq!(spec.is_some(), laws.is_empty());
    }
}

#[test]
fn law_certificate_rejects_replay_with_any_changed_input() {
    let laws = AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::LEFT_IDENTITY;
    let witness = [5; 32];
    let cert = algebraic_law_cert_digest(CALLEE, laws, Some(0), witness);
    assert!(CallAlgebraicSpec::verified(CALLEE, laws, Some(0), witness, cert).is_some());
    for (callee, claimed, identity, proof) in [
        (OTHER, laws, Some(0), witness),
        (CALLEE, laws | AlgebraicLaws::COMMUTATIVE, Some(0), witness),
        (CALLEE, laws, Some(1), witness),
        (CALLEE, laws, None, witness),
        (CALLEE, laws, Some(0), [6; 32]),
    ] {
        assert!(CallAlgebraicSpec::verified(callee, claimed, identity, proof, cert).is_none());
    }
}

#[test]
fn ambiguous_call_evidence_never_grants_a_law() {
    let first = call_spec(AlgebraicLaws::ASSOCIATIVE);
    let other = spec_for(OTHER, AlgebraicLaws::ASSOCIATIVE);
    let conflict = call_spec(AlgebraicLaws::COMMUTATIVE);
    for rows in [[first, conflict, other], [first, other, conflict]] {
        let table = AlgebraicLawTable::new(&rows);
        assert_eq!(table.lookup(CALLEE), None);
        assert_eq!(table.lookup(OTHER), Some(other));
        assert_eq!(table.lookup(ContentId([1; 32])), None);
    }
}

fn binary_call(b: &mut Builder<TestHeap, Full>, flags: Flags, args: [Value; 2]) -> Value {
    let p = defined_param(Ty::I64);
    let sig = b.sig(Conv::C, Variadic::No, &[p; 2], &[p]);
    let callee = b.reference(RefKind::Func, 0);
    assert_eq!(callee, RefId(0));
    b.call(flags, callee, sig, &args)
}

fn call_args(view: View<'_>, value: Value, flags: Flags) -> [Value; 2] {
    let i = value.index();
    assert_eq!(view.op(i), Op::Call, "{}", print(view));
    assert_eq!(view.flags(i), flags);
    let mut operands = view.operands(i);
    assert_eq!(operands.reference(), RefId(0));
    let _sig = operands.sig();
    let args = operands.values();
    assert_eq!(args.len(), 2);
    [args.get(0), args.get(1)]
}

fn call_chain(flags: Flags) -> Func<TestHeap> {
    let (mut b, [a, b_arg, c, d]) = entry_with(defined_param(Ty::I64));
    let first = binary_call(&mut b, flags, [d, b_arg]);
    let second = binary_call(&mut b, flags, [first, c]);
    let result = binary_call(&mut b, flags, [second, a]);
    b.ret(&[result]);
    must_ok(b.finish_checked())
}

fn balanced_leaves(view: View<'_>) -> [Value; 4] {
    must_ok(verify(view));
    let [left, right] = call_args(view, returned(view, Block(0)), Flags::PURE);
    let [a, b] = call_args(view, left, Flags::PURE);
    let [c, d] = call_args(view, right, Flags::PURE);
    [a, b, c, d]
}

#[test]
fn associative_calls_balance_but_only_commutative_chains_sort() {
    let before = call_chain(Flags::PURE);
    let assoc = AlgebraicLaws::ASSOCIATIVE;
    let comm = AlgebraicLaws::COMMUTATIVE;
    for (laws, order) in [(assoc, [3, 1, 2, 0]), (assoc | comm, [0, 1, 2, 3])] {
        let specs = [call_spec(laws)];
        let after = must_ok(reassociate_with_laws(before.view(), bound(before.view(), &specs), TestHeap));
        assert_eq!(balanced_leaves(after.view()), order.map(Value));
    }
    for (flags, laws) in [(Flags::PURE, AlgebraicLaws::NONE), (Flags::NONE, assoc | comm)] {
        let input = call_chain(flags);
        let specs = [call_spec(laws)];
        let after = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &specs), TestHeap));
        assert_eq!(print(input.view()), print(after.view()));
    }
}

#[test]
fn associative_tree_stops_at_an_impure_child_or_different_callee() {
    let assoc = AlgebraicLaws::ASSOCIATIVE;
    for different in [false, true] {
        let (mut b, [a, x, y, z]) = entry_with(defined_param(Ty::I64));
        let first = binary_call(&mut b, Flags::PURE, [a, x]);
        let second = if different {
            let p = defined_param(Ty::I64);
            let sig = b.sig(Conv::C, Variadic::No, &[p; 2], &[p]);
            let other = b.reference(RefKind::Func, 1);
            b.call(Flags::PURE, other, sig, &[first, y])
        } else {
            binary_call(&mut b, Flags::NONE, [first, y])
        };
        let result = binary_call(&mut b, Flags::PURE, [second, z]);
        b.ret(&[result]);
        let input = must_ok(b.finish_checked());
        let rows = [call_spec(assoc), spec_for(OTHER, assoc)];
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        assert_eq!(print(input.view()), print(out.view()));
    }
}

#[test]
fn binary_folds_require_the_verified_side_and_constant() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let left = AlgebraicLaws::LEFT_IDENTITY;
    let right = AlgebraicLaws::RIGHT_IDENTITY;
    let idem = AlgebraicLaws::IDEMPOTENT;
    let none = AlgebraicLaws::NONE;
    let (x, y, e, other) = (Value(0), Value(1), Value(4), Value(5));
    for (laws, flags, args, folds) in [
        (left, Flags::PURE, [e, x], true),
        (left, Flags::PURE, [x, e], false),
        (right, Flags::PURE, [x, e], true),
        (right, Flags::PURE, [e, x], false),
        (left | right, Flags::PURE, [other, x], false),
        (idem, Flags::PURE, [x, x], true),
        (idem | AlgebraicLaws::COMMUTATIVE, Flags::PURE, [x, x], true),
        (left | AlgebraicLaws::COMMUTATIVE, Flags::PURE, [x, e], true),
        (idem, Flags::PURE, [y, x], false),
        (none, Flags::PURE, [e, x], false),
        (none, Flags::PURE, [x, x], false),
        (left | right, Flags::NONE, [e, x], false),
        (idem, Flags::NONE, [x, x], false),
    ] {
        let (mut b, _) = entry_with(defined_param(Ty::I64));
        assert_eq!(b.iconst(Ty::I64, 17), e);
        assert_eq!(b.iconst(Ty::I64, 18), other);
        let result = binary_call(&mut b, flags, args);
        b.ret(&[result]);
        let input = must_ok(b.finish_checked());
        let specs = [call_spec(laws)];
        let direct = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &specs), TestHeap));
        let direct_view = direct.view();
        must_ok(verify(direct_view));
        if folds {
            assert_eq!(returned(direct_view, Block(0)), x);
            assert!(!direct_view.ops.contains(&Op::Call.to_byte()));
        } else {
            assert_eq!(print(direct_view), print(input.view()));
        }
        let out = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &specs), alloc,
        ));
        let view = out.func.view();
        must_ok(verify(view));
        let result = returned(view, Block(0));
        if folds {
            assert_eq!(result, x);
            assert!(!(0..view.len()).any(|i| view.op(i) == Op::Call));
        } else {
            let actual = call_args(view, result, flags);
            for (arg, expected) in actual.into_iter().zip(args) {
                if expected == x || expected == y {
                    assert_eq!(arg, expected);
                } else {
                    let bits = if expected == e { 17 } else { 18 };
                    assert_eq!(super::dce::constant_of(&view, arg.0), Some(bits));
                }
            }
        }
    }
}

#[test]
fn idempotence_follows_aliases_without_regrouping() {
    let rows = [call_spec(AlgebraicLaws::IDEMPOTENT)];
    for repeated in [true, false] {
        let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
        let last = if repeated { x } else { y };
        let inner = binary_call(&mut b, Flags::PURE, [x, last]);
        let root = binary_call(&mut b, Flags::PURE, [inner, last]);
        b.ret(&[root]);
        let input = must_ok(b.finish_checked());
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        if repeated {
            assert_eq!(returned(view, Block(0)), x);
            assert!(!view.ops.contains(&Op::Call.to_byte()));
        } else {
            assert_eq!(print(view), print(input.view()));
        }
    }
}

#[test]
fn idempotence_follows_a_predecessor_alias() {
    let rows = [call_spec(AlgebraicLaws::IDEMPOTENT)];
    for repeated in [true, false] {
        let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
        let t = binary_call(&mut b, Flags::PURE, [x, x]);
        let exit = b.create_block(BlockKind::Normal);
        b.jump((exit, &[]));
        b.begin(exit);
        let last = if repeated { x } else { y };
        let r = binary_call(&mut b, Flags::PURE, [t, last]);
        b.ret(&[r]);
        let input = must_ok(b.finish_checked());
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        let result = returned(view, exit);
        if repeated {
            assert_eq!(result, x);
            assert!(!view.ops.contains(&Op::Call.to_byte()));
        } else {
            assert_eq!(call_args(view, result, Flags::PURE), [x, y]);
            assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Call).count(), 1);
        }
    }
}

#[test]
fn reverse_layout_preserves_predecessor_aliases_and_tree_operands() {
    for law in [AlgebraicLaws::IDEMPOTENT, AlgebraicLaws::COMMUTATIVE] {
        let rows = [call_spec(law)];
        let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
        let consumer = b.create_block(BlockKind::Normal);
        let producer = b.create_block(BlockKind::Normal);
        b.jump((producer, &[]));
        b.begin(consumer);
        // The producer's first instruction follows the consumer's call and return.
        let t = Value(must_ok(u32::try_from(b.view().len() + 2)));
        let r = binary_call(&mut b, Flags::PURE, [t, x]);
        b.ret(&[r]);
        b.begin(producer);
        let first = if law == AlgebraicLaws::IDEMPOTENT { x } else { y };
        assert_eq!(binary_call(&mut b, Flags::PURE, [first, x]), t);
        b.jump((consumer, &[]));
        let input = must_ok(b.finish_checked());
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        let result = returned(view, consumer);
        if law == AlgebraicLaws::IDEMPOTENT {
            assert_eq!(result, x);
            assert!(!view.ops.contains(&Op::Call.to_byte()));
        } else {
            assert_eq!(call_args(view, result, Flags::PURE), [x, t]);
            assert_eq!(call_args(view, t, Flags::PURE), [x, y]);
        }
    }
}

#[test]
fn aegraph_orders_a_binary_call_only_with_commutativity_and_purity() {
    let heap = blaze_own::testing::heap();
    let assoc = AlgebraicLaws::ASSOCIATIVE;
    let ac = assoc | AlgebraicLaws::COMMUTATIVE;
    for (flags, laws, expected) in [
        (Flags::PURE, ac, [0, 1]),
        (Flags::PURE, assoc, [1, 0]),
        (Flags::PURE, AlgebraicLaws::NONE, [1, 0]),
        (Flags::NONE, ac, [1, 0]),
    ] {
        let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
        let result = binary_call(&mut b, flags, [y, x]);
        b.ret(&[result]);
        let input = must_ok(b.finish_checked());
        let specs = [call_spec(laws)];
        let out = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &specs), heap.alloc(),
        ));
        let view = out.func.view();
        must_ok(verify(view));
        assert_eq!(call_args(view, returned(view, Block(0)), flags), expected.map(Value));
    }
}

#[test]
fn aegraph_merges_reversed_calls_only_for_the_verified_callee() {
    let heap = blaze_own::testing::heap();
    let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
    let xy = binary_call(&mut b, Flags::PURE, [x, y]);
    let yx = binary_call(&mut b, Flags::PURE, [y, x]);
    let sum = b.binary(Op::Add, Flags::NONE, xy, yx);
    b.ret(&[sum]);
    let input = must_ok(b.finish_checked());
    let assoc = AlgebraicLaws::ASSOCIATIVE;
    let ac = assoc | AlgebraicLaws::COMMUTATIVE;
    for (callee, laws, expected) in [(CALLEE, ac, 1), (CALLEE, assoc, 2), (OTHER, ac, 2)] {
        let specs = [spec_for(callee, laws)];
        let out = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &specs), heap.alloc(),
        ));
        let view = out.func.view();
        must_ok(verify(view));
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Call).count(), expected);
    }
}

#[test]
fn simplify_uses_the_callers_laws_for_external_calls() {
    let input = call_chain(Flags::PURE);
    let specs = [call_spec(AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::COMMUTATIVE)];
    let out = must_ok(simplify_with_laws(
        input.view(), ROOT, &External, TRIVIAL, AlgebraicLawTable::new(&specs), TestHeap,
    ));
    assert_eq!(balanced_leaves(out.func().view()), [0, 1, 2, 3].map(Value));
}

#[test]
fn identical_reference_slots_in_different_bodies_do_not_share_laws() {
    let first = call_chain(Flags::PURE);
    let second = call_chain(Flags::PURE);
    let rows = [call_spec(AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::COMMUTATIVE)];
    let table = bound(first.view(), &rows);
    let optimized = must_ok(reassociate_with_laws(first.view(), table, TestHeap));
    assert_eq!(balanced_leaves(optimized.view()), [0, 1, 2, 3].map(Value));
    for view in [second.view(), View { refs: first.view().refs, ..second.view() }] {
        let unchanged = must_ok(reassociate_with_laws(view, table, TestHeap));
        assert_eq!(print(view), print(unchanged.view()));
    }
    // Even byte-identical LIR can have different targets in the two roots.
    let out = must_ok(simplify_with_laws(
        first.view(), SECOND_ROOT, &External, TRIVIAL, table, TestHeap,
    ));
    assert_eq!(print(first.view()), print(out.func().view()));
}

#[test]
fn simplify_folds_verified_call_and_preserves_unverified_duplicates() {
    let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
    let folded = binary_call(&mut b, Flags::PURE, [x, x]);
    let p = defined_param(Ty::I64);
    let sig = b.sig(Conv::C, Variadic::No, &[p; 2], &[p]);
    let other = b.reference(RefKind::Func, 1);
    let a = b.call(Flags::PURE, other, sig, &[y, y]);
    let c = b.call(Flags::PURE, other, sig, &[y, y]);
    let sum = b.binary(Op::Add, Flags::NONE, folded, a);
    let result = b.binary(Op::Sub, Flags::NONE, sum, c);
    b.ret(&[result]);
    let input = must_ok(b.finish_checked());
    let rows = [call_spec(AlgebraicLaws::IDEMPOTENT), spec_for(OTHER, AlgebraicLaws::NONE)];
    let out = must_ok(simplify_with_laws(
        input.view(), ROOT, &External, TRIVIAL, AlgebraicLawTable::new(&rows), TestHeap,
    ));
    let view = out.func().view();
    must_ok(verify(view));
    let mut calls = 0;
    for i in (0..view.len()).filter(|&i| view.op(i) == Op::Call) {
        calls += 1;
        assert_eq!(view.flags(i), Flags::PURE);
        let mut operands = view.operands(i);
        assert_eq!(operands.reference(), other);
        let _sig = operands.sig();
        let args = operands.values();
        assert_eq!(args.len(), 2);
        assert_eq!([args.get(0), args.get(1)], [y, y]);
    }
    assert_eq!(calls, 2);
    let [sum, _] = pair(view, returned(view, Block(0)), Op::Sub);
    assert!(pair(view, sum, Op::Add).contains(&x));
}

#[test]
fn commutative_calls_fold_one_sided_identities_in_one_pass() {
    let heap = blaze_own::testing::heap();
    for side in [AlgebraicLaws::RIGHT_IDENTITY, AlgebraicLaws::LEFT_IDENTITY] {
        let (mut b, [x, _, _, _]) = entry_with(defined_param(Ty::I64));
        let e = b.iconst(Ty::I64, 17);
        let args = if side == AlgebraicLaws::RIGHT_IDENTITY { [e, x] } else { [x, e] };
        let result = binary_call(&mut b, Flags::PURE, args);
        b.ret(&[result]);
        let input = must_ok(b.finish_checked());
        let rows = [call_spec(AlgebraicLaws::COMMUTATIVE | side)];
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        assert_eq!(returned(view, Block(0)), x);
        assert!(!(0..view.len()).any(|i| view.op(i) == Op::Call));

        let first = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &rows), heap.alloc(),
        ));
        assert!(first.stats.rewrites > 0);
        let view = first.func.view();
        must_ok(verify(view));
        assert_eq!(returned(view, Block(0)), x);
        assert!(!(0..view.len()).any(|i| view.op(i) == Op::Call));
        let second = must_ok(aegraph_optimize_with_laws(
            view, AegraphOpts::new(true), bound(view, &rows), heap.alloc(),
        ));
        assert_eq!(second.stats.rewrites, 0);
        assert_eq!(print(view), print(second.func.view()));
    }
}

#[test]
fn associative_idempotent_calls_reach_a_fixed_point_in_one_pass() {
    let heap = blaze_own::testing::heap();
    let assoc_idem = AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::IDEMPOTENT;
    for laws in [assoc_idem, assoc_idem | AlgebraicLaws::COMMUTATIVE] {
        let (mut b, [x, y, _, _]) = entry_with(defined_param(Ty::I64));
        let args = if laws == assoc_idem { [x, y] } else { [y, x] };
        let inner = binary_call(&mut b, Flags::PURE, args);
        let root = binary_call(&mut b, Flags::PURE, [inner, y]);
        b.ret(&[root]);
        let input = must_ok(b.finish_checked());
        let rows = [call_spec(laws)];
        let first = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &rows), heap.alloc(),
        ));
        assert!(first.stats.rewrites > 0);
        let view = first.func.view();
        must_ok(verify(view));
        assert_eq!(call_args(view, returned(view, Block(0)), Flags::PURE), [x, y]);
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Call).count(), 1);
        let second = must_ok(aegraph_optimize_with_laws(
            view, AegraphOpts::new(true), bound(view, &rows), heap.alloc(),
        ));
        assert_eq!(second.stats.rewrites, 0);
        assert_eq!(print(view), print(second.func.view()));
    }
}

#[test]
fn associative_idempotent_calls_collapse_repeated_words_in_one_pass() {
    let heap = blaze_own::testing::heap();
    let rows = [call_spec(AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::IDEMPOTENT)];
    for balanced in [true, false] {
        // Reverse SSA order to catch accidental commutation.
        let (mut b, [y, x, _, _]) = entry_with(defined_param(Ty::I64));
        let xy = binary_call(&mut b, Flags::PURE, [x, y]);
        let args = if balanced {
            [xy, binary_call(&mut b, Flags::PURE, [x, y])]
        } else {
            // No identical subtrees for GVN to merge before reassociation.
            [binary_call(&mut b, Flags::PURE, [xy, x]), y]
        };
        let root = binary_call(&mut b, Flags::PURE, args);
        b.ret(&[root]);
        let input = must_ok(b.finish_checked());
        let first = must_ok(aegraph_optimize_with_laws(
            input.view(), AegraphOpts::new(true), bound(input.view(), &rows), heap.alloc(),
        ));
        assert!(first.stats.rewrites > 0);
        assert_eq!(Ok(first.stats.insts_after), u32::try_from(first.func.ops.len()));
        let view = first.func.view();
        must_ok(verify(view));
        assert_eq!(call_args(view, returned(view, Block(0)), Flags::PURE), [x, y]);
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Call).count(), 1);
        let second = must_ok(aegraph_optimize_with_laws(
            view, AegraphOpts::new(true), bound(view, &rows), heap.alloc(),
        ));
        assert_eq!(second.stats.rewrites, 0);
        assert_eq!(print(view), print(second.func.view()));
    }
}

#[test]
fn associative_identity_removal_respects_the_unverified_end() {
    let left = AlgebraicLaws::LEFT_IDENTITY;
    let right = AlgebraicLaws::RIGHT_IDENTITY;
    for side in [left, right] {
        let (mut b, [x, _, _, _]) = entry_with(defined_param(Ty::I64));
        let e = b.iconst(Ty::I64, 17);
        // In [e, x, e] the outermost e on the unverified side must survive.
        let inner = binary_call(&mut b, Flags::PURE, [e, x]);
        let root = binary_call(&mut b, Flags::PURE, [inner, e]);
        b.ret(&[root]);
        let input = must_ok(b.finish_checked());
        let rows = [call_spec(AlgebraicLaws::ASSOCIATIVE | side)];
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        let [a, b] = call_args(view, returned(view, Block(0)), Flags::PURE);
        let (param, constant) = if side == left { (a, b) } else { (b, a) };
        assert_eq!(param, x);
        assert_eq!(super::dce::constant_of(&view, constant.0), Some(17));
    }
}

#[test]
fn internal_identity_exposes_duplicate_leaves_and_eliminates_the_root() {
    let (mut b, [x, _, _, _]) = entry_with(defined_param(Ty::I64));
    let e = b.iconst(Ty::I64, 17);
    let inner = binary_call(&mut b, Flags::PURE, [x, e]);
    let root = binary_call(&mut b, Flags::PURE, [inner, x]);
    let exit = b.create_block(BlockKind::Normal);
    b.jump((exit, &[]));
    b.begin(exit);
    b.ret(&[root]);
    let input = must_ok(b.finish_checked());
    let laws = AlgebraicLaws::ASSOCIATIVE | AlgebraicLaws::IDEMPOTENT;
    for side in [AlgebraicLaws::LEFT_IDENTITY, AlgebraicLaws::RIGHT_IDENTITY] {
        let rows = [call_spec(laws | side)];
        let out = must_ok(reassociate_with_laws(input.view(), bound(input.view(), &rows), TestHeap));
        let view = out.view();
        must_ok(verify(view));
        assert_eq!(returned(view, exit), x);
        assert!(!(0..view.len()).any(|i| view.op(i) == Op::Call));
    }
}

#[test]
fn balanced_call_trees_are_fixed_points() {
    let heap = blaze_own::testing::heap();
    let (mut b, [x, y, z, _]) = entry_with(defined_param(Ty::I64));
    let inner = binary_call(&mut b, Flags::PURE, [z, y]);
    let root = binary_call(&mut b, Flags::PURE, [inner, x]);
    b.ret(&[root]);
    let assoc = AlgebraicLaws::ASSOCIATIVE;
    for input in [must_ok(b.finish_checked()), call_chain(Flags::PURE)] {
        for laws in [assoc, assoc | AlgebraicLaws::COMMUTATIVE] {
            let rows = [call_spec(laws)];
            let view = input.view();
            let first = must_ok(reassociate_with_laws(view, bound(view, &rows), TestHeap));
            assert_ne!(print(view), print(first.view()));
            assert!(must_ok(super::reassoc::try_reassociate_with_laws(
                first.view(), bound(first.view(), &rows), TestHeap,
            )).is_none());
            let out = must_ok(aegraph_optimize_with_laws(
                view, AegraphOpts::new(true), bound(view, &rows), heap.alloc(),
            ));
            assert!(out.stats.rewrites > 0);
            let balanced = out.func.view();
            let second = must_ok(aegraph_optimize_with_laws(
                balanced, AegraphOpts::new(true), bound(balanced, &rows), heap.alloc(),
            ));
            assert_eq!(second.stats.rewrites, 0);
            assert_eq!(print(balanced), print(second.func.view()));
        }
    }
}
