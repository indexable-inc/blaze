//! Compare the same checked source with independent, initially empty ground tables.
//! Reusing an interned table could hide a change in type or reference ordering.

use super::*;
use crate::lowering_counts::{reset, snapshot};

mod data;
mod drops;

fn check_source(world: &TestWorld, view: &BodyView<'_>) -> blaze_typeck::Checked<'static> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) =
        blaze_typeck::check(view, world, &mut infer, &Needs::new_in(alloc), alloc).expect("type check")
    else {
        panic!("fixture needs additional facts");
    };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    checked
}

fn assert_direct() {
    let counts = snapshot();
    assert_eq!(counts.checked_body_lowering_visits, 1);
    assert_eq!(counts.owned_air_materializations, 0);
    assert_eq!(counts.copied_statement_rows, 0);
    assert_eq!(counts.direct_stage_b_runs, 1);
}

// Reference and vtable entries retain ground indices. Equal indices alone can
// hide different types or substitutions in the two independently built tables.
fn assert_same_ground(direct: PTys<'_>, owned: PTys<'_>) {
    assert!(direct.nodes().eq(owned.nodes()), "ground type nodes differ");
    assert!(direct.lists().eq(owned.lists()), "ground type lists differ");
    assert!(direct.record_schema_rows().eq(owned.record_schema_rows()), "record schemas differ");
    assert!(direct.record_names_iter().eq(owned.record_names_iter()), "record names differ");
    assert!(direct.record_defaults_iter().eq(owned.record_defaults_iter()), "record defaults differ");
}

fn compare(world: &TestWorld, body: &BodyBuf, root: ExprId) -> crate::AirStageB<Global> {
    compare_with_owned_copies(world, body, root).0
}

fn compare_with_owned_copies(
    world: &TestWorld,
    body: &BodyBuf,
    root: ExprId,
) -> (crate::AirStageB<Global>, usize) {
    let alloc = blaze_own::testing::heap().alloc();
    let view = body.view(MAIN, root);
    let checked = check_source(world, &view);
    let sig = world.sig(MAIN).expect("fixture signature");
    let adts = TestAdts { world, body };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    reset();
    let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global)
        .expect("owned Stage A");
    let air = guard(air, alloc);
    let reference = crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, Global)
        .expect("owned Stage B");
    let owned = snapshot();
    assert_eq!(owned.checked_body_lowering_visits, 1);
    assert_eq!(owned.owned_air_materializations, 1);
    assert_eq!(owned.direct_stage_b_runs, 0);
    assert!(blaze_lir::verify(reference.lir.view()).is_ok());

    let mut direct_ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut direct_ground, scratch: alloc };
    reset();
    let direct = crate::build_checked_stage_b(&view, &checked, &sig, &mut subst, &adts, Global)
        .expect("direct Stage B");
    assert_direct();
    assert!(blaze_lir::verify(direct.lir.view()).is_ok());
    assert_eq!(direct.lir.view(), reference.lir.view());
    assert_same_ground(direct_ground.view(), ground.view());
    assert_eq!(direct.refs.as_slice(), reference.refs.as_slice());
    assert_eq!(&*direct.statics, &*reference.statics);
    assert_eq!(direct.statics.thread_locals(), reference.statics.thread_locals());
    assert_eq!(direct.vtables.as_slice(), reference.vtables.as_slice());
    (direct, owned.copied_statement_rows)
}

#[test]
fn empty_body_and_integer_arithmetic() {
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], UNIT);
    let mut body = BodyBuf::new();
    let root = body.block(&[], None);
    let (_, copies) = compare_with_owned_copies(&world, &body, root);
    assert_eq!(copies, 0, "append-only owned statements are already canonical");

    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], I32);
    let mut body = BodyBuf::new();
    let six = body.int(6, None);
    let seven = body.int(7, None);
    let root = body.bin(BinOp::Mul, six, seven);
    let direct = compare(&world, &body, root);
    reset();
    let built = build(&world, &body, root).expect("ordinary build");
    assert_direct();
    assert_eq!(built.func.view(), direct.lir.view());
    assert_eq!(one(&built, &[]), 42);
}

#[test]
fn short_circuit_and_two_returning_arms_leave_an_unreachable_join() {
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[PNode::Bool, PNode::Bool, PNode::Bool], I32);
    let mut body = BodyBuf::new();
    let a = body.bind("a");
    let b = body.bind("b");
    let c = body.bind("c");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[a, b, c]);
    }
    let a = body.local(a);
    let b = body.local(b);
    let c = body.local(c);
    let both = body.bin(BinOp::And, a, b);
    let cond = body.bin(BinOp::Or, both, c);
    let one = body.int(1, None);
    let zero = body.int(0, None);
    let yes = body.e(Expr::Return { value: Some(one) });
    let no = body.e(Expr::Return { value: Some(zero) });
    let then = body.block(&[], Some(yes));
    let else_ = body.block(&[], Some(no));
    let root = body.e(Expr::If { cond, then, else_: Some(else_) });
    compare(&world, &body, root);
}

#[test]
fn loop_backedge_and_break_value() {
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[PNode::Bool], I32);
    let mut body = BodyBuf::new();
    let again = body.bind("again");
    with alloc = blaze_own::testing::heap().alloc() { body.params.0.push(again); }
    let target = body.e(Expr::Missing);
    let cond = body.local(again);
    let next = body.e(Expr::Continue { target });
    let then = body.block(&[], Some(next));
    let branch = body.e(Expr::If { cond, then, else_: None });
    let answer = body.int(42, None);
    let end = body.e(Expr::Break { target, value: Some(answer) });
    let block = body.block(&[Stmt::Expr { expr: branch, semi: true }], Some(end));
    body.set(target, Expr::Loop { body: block });
    compare(&world, &body, target);
}

#[test]
fn integer_match_feeds_a_join_before_arithmetic() {
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[I32], I32);
    let mut body = BodyBuf::new();
    let x = body.bind("x");
    with alloc = blaze_own::testing::heap().alloc() { body.params.0.push(x); }
    let scrutinee = body.local(x);
    let arms = [
        Arm { pat: body.pat_int(1), guard: None, body: body.int(10, None) },
        Arm { pat: body.pat_int(2), guard: None, body: body.int(20, None) },
        Arm { pat: body.pat(Pat::Wild), guard: None, body: body.int(30, None) },
    ];
    with alloc = blaze_own::testing::heap().alloc() { body.arms.0.extend_from_slice(&arms); }
    let value = body.e(Expr::Match { scrutinee, arms: List { start: 0, len: 3 } });
    let offset = body.int(12, None);
    let root = body.bin(BinOp::Add, value, offset);
    // The join is allocated before the arms and populated after them.
    let (_, copies) = compare_with_owned_copies(&world, &body, root);
    assert!(copies > 0, "exercise a non-identity statement permutation");
}

#[test]
fn cold_selection_streams_the_same_record() {
    use blaze_air::sink_bridge::DirectIselOpts;
    use blaze_emit::opt::CallMode;
    use blaze_tier::record::{encode, seal};
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

    struct PanicName;
    impl Names for PanicName {
        fn name(&self, outside: Outside) -> Option<Named<'_>> {
            matches!(outside, Outside::Func(0)).then_some(Named::C("fixture_panic"))
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[I32], I32);
    let mut body = BodyBuf::new();
    let divisor = body.bind("divisor");
    with alloc = alloc { body.params.0.push(divisor); }
    let lhs = body.int(84, None);
    let rhs = body.local(divisor);
    let root = body.bin(BinOp::Div, lhs, rhs);
    let view = body.view(MAIN, root);
    let checked = check_source(&world, &view);
    let sig = world.sig(MAIN).expect("fixture signature");
    let adts = TestAdts { world: &world, body: &body };
    let opts = DirectIselOpts::new(
        Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 },
        CallMode::GotSlot,
    );
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc)
        .expect("owned Stage A");
    let crate::ColdAirStageB::Direct(reference) =
        crate::prepare_air_stage_b_cold(air, opts, &mut subst, &adts, alloc).expect("owned cold selection")
    else {
        panic!("scalar division must stream");
    };
    let mut direct_ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut direct_ground, scratch: alloc };
    reset();
    let crate::ColdAirStageB::Direct(direct) =
        crate::prepare_checked_stage_b_cold(&view, &checked, &sig, opts, &mut subst, &adts, alloc)
            .expect("direct cold selection")
    else {
        panic!("direct scalar division must stream");
    };
    assert_direct();
    assert_same_ground(direct_ground.view(), ground.view());
    assert_eq!(direct.refs(), reference.refs());
    assert_eq!(direct.refs().len(), 1);
    assert_eq!(direct.refs()[0].item, PANIC_CONST);
    assert_eq!(direct.vtables(), reference.vtables());
    assert_eq!(direct.plan().insts(), reference.plan().insts());
    let record = |prepared: &crate::PreparedAirStageB<'_>| {
        let out = prepared.select(&PanicName, opts, alloc).expect("resolve panic");
        assert_eq!(out.stats.verified_func_materializations, 0);
        assert_eq!(out.stats.lir_op_allocs, 0);
        let mut bytes = blaze_own::Vec::new_in(alloc);
        encode(&seal(out.emitted).expect("seal record"), &mut bytes);
        bytes
    };
    assert_eq!(record(&direct).as_slice(), record(&reference).as_slice());
}
