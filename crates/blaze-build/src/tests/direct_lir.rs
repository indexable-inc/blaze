//! Compare the same checked source with independent, identically seeded ground tables.
//! Reusing an interned table could hide a change in type or reference ordering.

use blaze_emit::opt::direct_isel::DirectIselOpts;

use super::*;
use crate::lowering_counts::{reset, snapshot};

mod data;
mod drops;

pub(super) fn compare_machine<'a>(
    view: &BodyView<'_>, checked: &blaze_typeck::Checked<'_>, sig: &FnSig<'_>, adts: &dyn Adts, alloc: Alloc<'a>,
) -> (blaze_lir::Func<Alloc<'a>>, blaze_lir::coroutine_machine::MachineShape) {
    use crate::body_lower::{LowerEntry, lower_checked_direct};
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    reset();
    let (func, shape) = crate::build_do_machine_body(view, checked, sig, &mut subst, adts, 2, alloc).unwrap();
    assert_direct();
    let mut owned_ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut owned_ground, scratch: alloc };
    reset();
    let exec = crate::exec_body(view, checked, alloc).expect("runtime machine");
    let air = lower_checked_direct(&exec, sig, &mut subst, adts, alloc,
        LowerEntry::Owned { source_entry: true }).unwrap();
    let mut air = guard(air, alloc);
    let plan = with alloc = alloc { crate::machine_lower::prepare(&mut air.0, &mut subst, adts, 2, alloc).unwrap() };
    let (air, _) = blaze_own::LinearGuard::dismiss(air);
    let owned = guard(air.into_owned(alloc).unwrap(), alloc);
    let (reference, expected) = crate::body_layout::owned_pre_split(&owned.0, &mut subst, adts, plan, alloc);
    let copies = assert_owned_counts();
    assert!(copies > 0, "machine argument initializers precede the original entry");
    assert_eq!(func.view(), reference.view());
    assert_eq!(shape, expected);
    assert_eq!(ground, owned_ground);
    (func, shape)
}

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

pub(super) fn assert_direct() {
    let counts = snapshot();
    assert_eq!(counts.checked_body_lowering_visits, 1);
    assert_eq!(counts.owned_air_materializations, 0);
    assert_eq!(counts.copied_statement_rows, 0);
    assert_eq!(counts.direct_stage_b_runs, 1);
}

fn assert_owned_counts() -> usize {
    let counts = snapshot();
    assert_eq!(counts.checked_body_lowering_visits, 1);
    assert_eq!(counts.owned_air_materializations, 1);
    assert_eq!(counts.direct_stage_b_runs, 0);
    counts.copied_statement_rows
}

pub(super) fn assert_built(direct: &Built<Global>, reference: &Built<Global>) {
    assert_eq!(direct.func.view(), reference.func.view());
    assert_eq!(direct.refs.as_slice(), reference.refs.as_slice());
    assert_eq!(direct.statics.as_slice(), reference.statics.as_slice());
    assert_eq!(direct.thread_locals.as_slice(), reference.thread_locals.as_slice());
    assert_eq!(direct.vtables.as_slice(), reference.vtables.as_slice());
}

pub(super) fn assert_owned(
    direct: &Built<Global>, air: &crate::LoweredAir<Global>, subst: &mut Subst<'_, '_>, adts: &dyn Adts,
) {
    let scratch = subst.scratch;
    let stage = crate::build_air_stage_b(air, subst, adts, None, scratch, Global).expect("owned Stage B");
    assert_built(direct, &crate::finish_build(stage, Global));
}

pub(super) fn compare_outline(
    body: &BodyView<'_>, checked: &blaze_typeck::Checked<'_>, sig: &FnSig<'_>,
    instance: Instance, ground: &mut PortableTys<'_>, adts: &dyn Adts,
) -> Built<Global> {
    let target = crate::mono_outline_of(instance, ground.view()).expect("outline target");
    let erased = blaze_own::Erased::new(Global);
    let scratch = erased.handle();
    let mut owned = ground.fork_in(scratch).expect("copy outline inputs");
    let mut inputs = Subst { args: &[], ground, scratch };
    reset();
    let direct = crate::build_mono_outline(body, checked, sig, target, &mut inputs, adts, Global)
        .expect("direct outline");
    assert_direct();
    let mut subst = Subst { args: &[], ground: &mut owned, scratch };
    reset();
    let exec = crate::exec_body(body, checked, scratch).expect("runtime outline");
    let air = crate::mono_outline::lower_region(&exec, sig, target, &mut subst, adts, Global)
        .expect("outline with empty substitution");
    let air = guard(air.into_owned(scratch).expect("canonical outline"), scratch);
    assert_eq!(air.0.owner, body.owner);
    assert_eq!(air.0.entry, Some(instance));
    assert_eq!(air.0.using_caps, target.caps);
    assert_owned(&direct, &air.0, &mut subst, adts);
    assert_owned_counts();
    assert_eq!(*ground, owned);
    direct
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
    let erased = blaze_own::Erased::new(Global);
    let air = guard(air, erased.handle());
    let reference = crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, Global)
        .expect("owned Stage B");
    let copies = assert_owned_counts();
    assert!(blaze_lir::verify(reference.lir.view()).is_ok());

    let mut direct_ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut direct_ground, scratch: alloc };
    reset();
    let direct = crate::build_checked_stage_b(&view, &checked, &sig, &mut subst, &adts, Global)
        .expect("direct Stage B");
    assert_direct();
    assert!(blaze_lir::verify(direct.lir.view()).is_ok());
    assert_eq!(direct.lir.view(), reference.lir.view());
    assert_eq!(direct_ground, ground);
    assert_directories(&direct, &reference);
    (direct, copies)
}

fn assert_directories<A: core::alloc::Allocator, L>(
    direct: &crate::AirStageB<A, L>, reference: &crate::AirStageB<A, L>,
) {
    assert_eq!(direct.refs.as_slice(), reference.refs.as_slice());
    assert_eq!(&*direct.statics, &*reference.statics);
    assert_eq!(direct.statics.thread_locals(), reference.statics.thread_locals());
    assert_eq!(direct.vtables.as_slice(), reference.vtables.as_slice());
}

#[test]
fn verification_only_owners_have_no_executable_body() {
    use blaze_typeck::FnMode;
    for mode in [FnMode::Spec, FnMode::Proof] {
        let mut world = TestWorld::new();
        world.func(MAIN.0, "logical", &[], UNIT);
        world.fns.0[0].fn_mode = mode;
        let mut body = BodyBuf::new();
        let root = body.block(&[], None);
        let mut view = body.view(MAIN, root);
        view.fn_mode = mode;
        let checked = check_source(&world, &view);
        with alloc = blaze_own::testing::heap().alloc() {
            assert!(blaze_typeck::project_exec(&view, &checked).unwrap().is_none());
        }
    }
}

#[test]
fn stale_checked_calls_cannot_reach_verification_functions() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], UNIT);
    world.func(2, "callee", &[], UNIT);
    let mut body = BodyBuf::new();
    let call = body.call("callee", &[]);
    let view = body.view(MAIN, call);
    let checked = check_source(&world, &view);
    for mode in [blaze_typeck::FnMode::Spec, blaze_typeck::FnMode::Proof] {
        world.fns.0[1].fn_mode = mode;
        let adts = TestAdts { world: &world, body: &body };
        let sig = world.sig(MAIN).expect("caller signature");
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let result = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc)
            .map(|air| guard(air, alloc));
        assert!(matches!(result, Err(crate::BuildError::Malformed {
            what: "a verification signature reached code generation"
        })));
    }
}

#[test]
fn erased_tail_is_a_unit_value_with_no_operands() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], UNIT);
    for is_proof in [false, true] {
        let mut body = BodyBuf::new();
        let value = body.e(Expr::Lit(Lit::Bool(true)));
        let tail = body.block(&[], Some(value));
        let root = body.block(&[], Some(tail));
        let mut view = body.view(MAIN, root);
        let blocks = [tail];
        if is_proof {
            view.proof_blocks = &blocks;
        } else {
            view.ghost_blocks = &blocks;
        }
        let checked = check_source(&world, &view);
        let exec = with alloc = alloc {
            blaze_typeck::project_exec(&view, &checked).unwrap().expect("runtime owner")
        };
        let runtime = exec.body();
        assert_eq!(runtime.exprs.len(), 2);
        let Expr::Block { tail: Some(unit), .. } = runtime.exprs[runtime.root.ix()] else {
            panic!("the enclosing runtime block lost its tail");
        };
        assert!(matches!(runtime.exprs[unit.ix()], Expr::Tuple { elems } if elems.len == 0));
        let facts = exec.checked();
        assert_eq!(facts.types.node(facts.expr_ty[unit.ix()]).unwrap(), UNIT);
    }
}

#[test]
fn only_runtime_locals_and_calls_reach_air() {
    use blaze_typeck::{FnMode, typed_body::StmtKind};
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], I32);
    let logical_ty = PNode::Uint(UintTy::U16);
    world.func(2, "snapshot", &[], logical_ty);
    world.fns.0[1].fn_mode = FnMode::Spec;
    world.func(3, "lemma", &[], UNIT);
    world.fns.0[2].fn_mode = FnMode::Proof;

    let mut body = BodyBuf::new();
    let predicate = body.e(Expr::Lit(Lit::Bool(true)));
    let saved = body.bind("saved");
    let init = body.call("snapshot", &[]);
    let read = body.local(saved);
    let closure = body.e(Expr::Closure {
        params: List::EMPTY, param_tys: List::EMPTY, ret: None,
        body: read, is_async: false, is_move: false,
    });
    let ghost_expr = body.block(&[], Some(closure));
    let lemma = body.call("lemma", &[]);
    let proof_expr = body.block(&[], Some(lemma));
    // The runtime binding and literal move to lower IDs. Literal lookup must
    // still use the source ID in TestAdts.
    let live = body.bind("live");
    let value = body.int(42, None);
    let result = body.local(live);
    let root = body.block(&[
        Stmt::Let { pat: saved, ty: None, init: Some(init), else_: None },
        Stmt::Expr { expr: ghost_expr, semi: true },
        Stmt::Expr { expr: proof_expr, semi: true },
        Stmt::Let { pat: live, ty: None, init: Some(value), else_: None },
    ], Some(result));
    let mut view = body.view(MAIN, root);
    let predicates = [predicate];
    let ghost_blocks = [ghost_expr];
    let proof_blocks = [proof_expr];
    view.requires = &predicates;
    view.ghost_lets = &[StmtId(0)];
    view.ghost_blocks = &ghost_blocks;
    view.proof_blocks = &proof_blocks;
    let checked = check_source(&world, &view);
    assert_eq!(checked.callees.len(), 2);
    assert_eq!(checked.closures.len(), 1);
    assert_eq!(checked.captures.len(), 1);
    assert!(checked.types.view().nodes().any(|ty| *ty == logical_ty));
    let exec = with alloc = alloc {
        blaze_typeck::project_exec(&view, &checked).unwrap().expect("runtime owner")
    };
    let runtime = exec.body();
    let facts = exec.checked();
    assert!(runtime.requires.is_empty() && runtime.ghost_lets.is_empty());
    assert!(runtime.ghost_blocks.is_empty() && runtime.proof_blocks.is_empty());
    assert_eq!(runtime.pats.len(), 1);
    assert_eq!(runtime.source_pat(PatId(0)), live);
    assert_eq!(runtime.source_expr(exec.expr(value).unwrap()), value);
    assert_eq!(exec.expr(init), None);
    assert_eq!(exec.expr(lemma), None);
    assert_eq!(facts.local_ty.len(), 1);
    assert_eq!(facts.expr_ty.len(), runtime.exprs.len());
    assert!(facts.callees.is_empty() && facts.closures.is_empty());
    assert!(facts.captures.is_empty() && facts.capture_places.is_empty() && facts.capture_projs.is_empty());
    assert!(!facts.types.view().nodes().any(|ty| *ty == logical_ty));

    let sig = world.sig(MAIN).unwrap();
    let adts = TestAdts { world: &world, body: &body };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global).unwrap();
    let erased = blaze_own::Erased::new(Global);
    let air = guard(air, erased.handle());
    let columns = air.0.body.verify().unwrap().view();
    assert!(columns.callees.is_empty());
    assert!(!columns.statements.iter().any(|stmt| matches!(stmt.kind,
        StmtKind::Assume(_) | StmtKind::CallPoly { .. } | StmtKind::MakeClosure { .. })));
    let stage = crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, Global).unwrap();
    assert_eq!(one(&crate::finish_build(stage, Global), &[]), 42);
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

fn cold_pair(world: &TestWorld, body: &BodyBuf, root: ExprId) -> (
    crate::ColdAirStageB<'static>, crate::ColdAirStageB<'static>, DirectIselOpts<'static>,
) {
    use blaze_tier::{Arch, Machine, Os};
    let opts = DirectIselOpts::new(
        Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 },
        blaze_emit::opt::CallMode::GotSlot,
    );
    let alloc = blaze_own::testing::heap().alloc();
    let view = body.view(MAIN, root);
    let checked = check_source(world, &view);
    let sig = world.sig(MAIN).expect("fixture signature");
    let adts = TestAdts { world, body };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    reset();
    let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc)
        .expect("owned Stage A");
    let reference = crate::prepare_air_stage_b_cold(air, opts, &mut subst, &adts, alloc)
        .expect("owned cold selection");
    assert_owned_counts();
    let mut direct_ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut direct_ground, scratch: alloc };
    reset();
    let direct = crate::prepare_checked_stage_b_cold(&view, &checked, &sig, opts, &mut subst, &adts, alloc)
        .expect("direct cold selection");
    assert_direct();
    assert_eq!(direct_ground, ground);
    (direct, reference, opts)
}

fn assert_cold_cleanup(world: &TestWorld, body: &BodyBuf, root: ExprId, expected: blaze_lir::View<'_>) {
    use crate::ColdAirStageB::Materialized;
    let (Materialized(direct), Materialized(owned), _) = cold_pair(world, body, root) else {
        panic!("cleanup must materialize LIR");
    };
    assert_eq!(direct.lir.verified().view(), expected);
    assert_eq!(direct.lir.verified().view(), owned.lir.verified().view());
    assert_directories(&direct, &owned);
}

#[test]
fn cold_selection_streams_the_same_record() {
    use crate::ColdAirStageB::Direct;
    use blaze_tier::record::{encode, seal};
    use blaze_tier::{Named, Names, Outside, RoutinePlaces};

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
    let (Direct(direct), Direct(reference), opts) = cold_pair(&world, &body, root) else {
        panic!("scalar division must stream");
    };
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
