//! Object requirements may use the same projection at several binder depths.

use blaze_own::cap::Vec as CapVec;
use blaze_own::Vec;
use crate::guarded::guard;
use crate::assembly::{Cx, EnvId, Goal, Langs, Via};
use crate::builtin::{Callable, ClosureKind, callable, projection_index, replace_projections};
use crate::error::{Limit, SolveError, Stop};
use crate::facts::Ask;
use crate::fold::Scratch;
use crate::readlog::ReadLog;
use crate::term::{AliasKind, CONST_SLOT, Def, FnPtrHeader, List, Mutbl, Pred, Rigid, Ty, TyKind, TypingMode};
use crate::testing::{tys::TestTys, world::World};
use crate::tys::{FnBinder, Tys};

fn in_context(run: impl FnOnce(&mut Cx<'_, '_, TestTys, World>) -> Result<(), Stop>) -> Result<(), Stop> {
    let alloc = blaze_own::testing::heap().alloc();
    let world = match World::build(&[]) {
        Ok(world) => world,
        Err(e) => panic!("empty world: {e}"),
    };
    let mut added = guard(CapVec::new(), alloc);
    let mut cx = Cx {
        tys: &mut TestTys::new(), ask: Ask::new(&world), reads: &mut ReadLog::new_in(alloc),
        added: &mut added.0, deferred: &mut Vec::new_in(alloc),
        scratch: &mut Scratch::new_in(alloc), langs: &mut Langs::new(),
        universe: &mut 0, via: Via::None, env: &[], mode: TypingMode::Analysis, alloc,
        goal: Goal { env: EnvId(0), pred: Pred::DynCompatible(Def(1)), bound: 0 },
    };
    run(&mut cx)
}

// The input is local to the replacement. The output refers to all three
// sorts in the surrounding scope, one level farther out than the pointer.
fn replacement(tys: &mut TestTys, outer: u32) -> Result<Ty, SolveError> {
    let local = tys.mk(TyKind::Bound(0, 0))?;
    let region = tys.mk(TyKind::ReBound(outer, 0))?;
    let ty = tys.mk(TyKind::Bound(outer, 1))?;
    let len = tys.mk(TyKind::Bound(outer, CONST_SLOT | 2))?;
    let array = tys.mk(TyKind::Array(ty, len))?;
    let output = tys.mk(TyKind::Ref(region, array, Mutbl::Not))?;
    let io = tys.mk_list(&[local, output])?;
    tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: Some(0) })
}

fn requirement(tys: &mut TestTys, root: Ty, under_fn: Ty, under_pred: Ty) -> Result<Ty, SolveError> {
    let args = tys.mk_list(&[under_pred])?;
    let principal = tys.mk(TyKind::ExTrait(Def(3), args))?;
    let projection = tys.mk(TyKind::ExProj(Def(4), args, under_pred))?;
    let preds = tys.mk_list(&[principal, projection])?;
    let region = tys.mk(TyKind::ReBound(0, 0))?;
    let object = tys.mk(TyKind::Dynamic(preds, region))?;
    let io = tys.mk_list(&[object, under_fn])?;
    let ptr = tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: None })?;
    let fields = tys.mk_list(&[ptr, root])?;
    tys.mk(TyKind::Tuple(fields))
}

#[test]
fn projection_shifts_only_free_slots_and_restores_sibling_depth() -> Result<(), Stop> {
    in_context(|cx| {
        let value = replacement(cx.tys, 1)?;
        let once = replacement(cx.tys, 2)?;
        let twice = replacement(cx.tys, 3)?;
        let expected = requirement(cx.tys, value, once, twice)?;
        let binding = cx.mk(TyKind::ExProj(Def(2), List::EMPTY, value))?;
        let bounds = cx.mk_list(&[binding])?;
        let region = cx.mk(TyKind::ReStatic)?;
        let obj = cx.mk(TyKind::Dynamic(bounds, region))?;
        let args = cx.mk_list(&[obj])?;
        let alias = cx.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(2), args))?;
        let root = requirement(cx.tys, alias, alias, alias)?;
        let index = projection_index(cx, bounds);
        let mut found = guard(CapVec::new(), cx.alloc);
        let mut ambiguous = false;
        let result = replace_projections(cx, root, obj, &index, &mut found.0, &mut ambiguous)?;
        assert_eq!(result, expected);
        assert_eq!(found.0.len(), 5);
        assert!(!ambiguous);
        // Opening the surrounding for<region, type, const> must close the
        // entire requirement without consuming either signature's local.
        let with = cx.placeholders(3)?;
        let opened = cx.instantiate_bound(result, with)?;
        assert!(!cx.tys.flags(opened).has(crate::term::Flags::HAS_BOUND));
        Ok(())
    })
}

#[test]
fn projection_overflow_leaves_the_fold_reusable() -> Result<(), Stop> {
    in_context(|cx| {
        let obj = cx.mk(TyKind::Bool)?;
        let args = cx.mk_list(&[obj])?;
        let alias = cx.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(2), args))?;
        let io = cx.mk_list(&[alias])?;
        let ptr = cx.mk(TyKind::FnPtr(io, FnPtrHeader::RUST))?;
        let len = cx.mk(TyKind::Bound(u32::MAX, CONST_SLOT))?;
        let value = cx.mk(TyKind::Array(obj, len))?;
        let binding = cx.mk(TyKind::ExProj(Def(2), List::EMPTY, value))?;
        let bounds = cx.mk_list(&[binding])?;
        let index = projection_index(cx, bounds);
        let mut found = guard(CapVec::new(), cx.alloc);
        let mut ambiguous = false;
        assert_eq!(replace_projections(cx, ptr, obj, &index, &mut found.0, &mut ambiguous),
            Err(Stop::Error(SolveError::Limit(Limit::Walk))));
        assert!(found.0.is_empty());
        assert_eq!(replace_projections(cx, alias, obj, &index, &mut found.0, &mut ambiguous)?, value);
        let bad = cx.mk(TyKind::ExProj(Def(2), List::EMPTY, len))?;
        let bounds = cx.mk_list(&[bad])?;
        let index = projection_index(cx, bounds);
        assert!(matches!(replace_projections(cx, alias, obj, &index, &mut found.0, &mut ambiguous),
            Err(Stop::Error(SolveError::Malformed(_)))));
        Ok(())
    })
}

#[test]
fn callable_opens_one_shared_slot_for_inputs_and_output() -> Result<(), Stop> {
    in_context(|cx| {
        let slot = cx.mk(TyKind::Bound(0, 0))?;
        let io = cx.mk_list(&[slot, slot])?;
        let ptr = cx.tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: None })?;
        let Callable::Sig(inputs, output) = callable(cx, ptr, ClosureKind::FnOnce)? else { panic!("missing signature") };
        let TyKind::Tuple(args) = cx.kind(inputs) else { panic!("missing input tuple") };
        assert!(matches!(cx.kind(output), TyKind::Infer(_)));
        assert_eq!(cx.arg(args, 0), output);
        let unbound = cx.tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder::default())?;
        assert!(matches!(callable(cx, unbound, ClosureKind::FnOnce),
            Err(Stop::Error(SolveError::Malformed(_)))));
        Ok(())
    })
}

#[test]
fn callable_and_wf_require_type_operands_and_an_output() -> Result<(), Stop> {
    use crate::eval::Solver;

    in_context(|cx| {
        let world = match World::build(&[]) {
            Ok(world) => world,
            Err(e) => panic!("empty world: {e}"),
        };
        let ty = cx.mk(TyKind::Bool)?;
        let region = cx.mk(TyKind::ReStatic)?;
        let konst = cx.mk(TyKind::ConstParam(0))?;
        let pred = cx.mk(TyKind::ExAuto(Def(2)))?;
        for io in [List::EMPTY, cx.mk_list(&[region])?, cx.mk_list(&[konst, ty])?, cx.mk_list(&[ty, pred])?] {
            let ptr = cx.tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder::default())?;
            assert!(matches!(callable(cx, ptr, ClosureKind::FnOnce), Err(Stop::Error(SolveError::Malformed(_)))));
            let mut solver = Solver::new_in(cx.alloc);
            let mut reads = Vec::new_in(cx.alloc);
            let env = solver.env(cx.tys, &world, &[], &mut reads)?;
            let goal = Goal { env, pred: Pred::WellFormed(ptr), bound: 0 };
            assert!(matches!(solver.evaluate(cx.tys, &world, TypingMode::Analysis, goal, &mut reads),
                Err(Stop::Error(SolveError::Malformed(_)))));
        }
        Ok(())
    })
}

#[test]
fn projection_probe_and_replay_share_the_shifted_argument() -> Result<(), Stop> {
    in_context(|cx| {
        let obj = cx.mk(TyKind::Bool)?;
        let outer = cx.mk(TyKind::Bound(0, 0))?;
        let shifted = cx.mk(TyKind::Bound(1, 0))?;
        let slots = cx.mk_list(&[outer])?;
        let binding = cx.mk(TyKind::ExProj(Def(2), slots, outer))?;
        let bounds = cx.mk_list(&[binding])?;
        let args = cx.mk_list(&[obj, shifted])?;
        let alias = cx.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(2), args))?;
        let io = cx.mk_list(&[alias])?;
        let ptr = cx.mk(TyKind::FnPtr(io, FnPtrHeader::RUST))?;
        let expected_args = cx.mk_list(&[shifted])?;
        let expected = cx.mk(TyKind::FnPtr(expected_args, FnPtrHeader::RUST))?;
        let index = projection_index(cx, bounds);
        let mut found = guard(CapVec::new(), cx.alloc);
        let mut ambiguous = false;
        assert_eq!(replace_projections(cx, ptr, obj, &index, &mut found.0, &mut ambiguous)?, expected);
        assert_eq!(found.0.as_slice(), &[(alias, expected_args)]);
        assert!(!ambiguous);
        Ok(())
    })
}

#[test]
fn gat_arity_is_checked_even_for_a_constant_impl_value() -> Result<(), Stop> {
    use crate::eval::{Answer, Solver};
    use crate::testing::{parse::parse_file, world::def_of};

    let file = match parse_file(
        "lang(sized) trait Sized
         trait Family { type Out<T>; }
         impl Family for bool { type Out<T> = bool; }
         impl Family for char { type Out = bool; }",
    ) {
        Ok(file) => file,
        Err(e) => panic!("GAT declarations: {e}"),
    };
    let decls: alloc::vec::Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
    let world = match World::build(&decls) {
        Ok(world) => world,
        Err(e) => panic!("GAT world: {e}"),
    };
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let item = def_of("assoc", "Family::Out");
    let b = tys.mk(TyKind::Bool)?;
    let c = tys.mk(TyKind::Char)?;
    let mut evaluate = |args: &[Ty], wf: bool| -> Result<Answer, Stop> {
        let mut solver = Solver::new_in(alloc);
        let mut reads = Vec::new_in(alloc);
        let env = solver.env(&mut tys, &world, &[], &mut reads)?;
        let args = tys.mk_list(args)?;
        let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args))?;
        let pred = if wf { Pred::WellFormed(alias) } else { Pred::Projection { alias, term: b } };
        solver.evaluate(&mut tys, &world, TypingMode::Analysis, Goal { env, pred, bound: 0 }, &mut reads)
    };
    assert_eq!(evaluate(&[b, c], true)?, Answer::Yes);
    assert_eq!(evaluate(&[b, c], false)?, Answer::Yes);
    assert!(matches!(evaluate(&[b, b, c], true), Err(Stop::Error(SolveError::Malformed(_)))));
    assert!(matches!(evaluate(&[c, b], false), Err(Stop::Error(SolveError::Malformed(_)))));
    Ok(())
}
