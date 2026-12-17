//! Aliases: projection goals, normalizes-to goals, opaque types, associated consts, and the
//! item bounds of a rigid alias self type (solve.md, "Candidates and merging", helper 2).
//!
//! Ported from the pinned reference, `vendor/rustc_next_trait_solver/src/solve`:
//! - `project_goals/mod.rs`: `compute_projection_goal`, `normalize_associated_term`
//!   ([`Rule::Project`]);
//! - `project_goals/opaque_types.rs`: `normalize_opaque_type`: rigid in analysis (defining uses
//!   are not ported: the defining body has a variable for its own opaque, blaze-typeck
//!   rules/opaque_def.rs), its bounds in coherence, its hidden type in post-analysis;
//! - `normalizes_to.rs`: `compute_normalizes_to_goal`, `match_assumption`, `consider_impl_candidate`
//!   with `fetch_eligible_assoc_item`, `translate_args`, `consider_error_guaranteed_candidate`,
//!   `instantiate_normalizes_to_as_rigid`, `probe_and_consider_object_bound_candidate`;
//! - `assembly/mod.rs`: `assemble_and_evaluate_candidates` (the `NormalizesTo` instance),
//!   `assemble_and_merge_candidates`, `assemble_alias_bound_candidates(_recur)`;
//! - `mod.rs`: `structurally_normalize_term`'s condition ([`needs_normalizing`]).
//!
//! The pinned nightly has no `AliasRelate` goal (aliases carry `IsRigid`, and relating a non-rigid
//! one emits a `Projection` goal: `Cx::eq`), so there is no `alias_relate.rs` to port.
//!
//! Not ported, by reference function:
//! - the `NormalizesTo` builtins other than `consider_builtin_fn_trait_candidates`'
//!   `FnOnce::Output` (`consider_builtin_pointee_candidate`,
//!   `consider_builtin_discriminant_kind_candidate`, the async-fn and coroutine families): the
//!   builtin helper's or a later lane's;
//! - `normalize_inherent_associated_term` and `normalize_free_alias`: `Facts` has no question
//!   for an inherent impl's self type or a free alias's value; such a goal stops with an error;
//! - `evaluate_const_and_instantiate_projection_term` for anonymous consts (no `Facts` question
//!   evaluates one) and `push_const_arg_has_type_goal` (no `Facts` answer has a const item's
//!   declared type);
//! - the GAT's own where-clauses (`own_clauses_of` with `GoalSource::AliasWellFormed`): `AssocTy`
//!   carries none;
//! - the specialization graph's own walk in `fetch_eligible_assoc_item`: an impl's `default
//!   type` is never eligible here (rigid in analysis, ambiguous in coherence), and an impl that
//!   lacks an item and specializes another answers nothing, its ancestors being candidates of
//!   the same goal (`step_impl`), the nearest one that defines the item kept by the merge's
//!   `filter_specialized_impls` (assembly.rs);
//! - `try_assemble_bounds_via_registered_opaques`: no opaque storage; a self type that is a
//!   variable gives the forced ambiguity that function falls back to.

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;

use crate::guarded::guard;

use crate::assembly::{AStep, BuiltinSource, Cand, Cx, Done, Merger, Rule as CandRule, Source, Step, Via};
use crate::canon::RespId;
use crate::error::{Limit, ParamHead, SolveError, Stop, Unsupported};
use crate::facts::{AssocDef, AssocKind, AssocTy, Facts, ImplFlags, ImplPolarity, Portable, TraitDef};
use crate::fold;
use crate::term::{
    AliasKind, Certainty, Children, Def, Flags, GoalSource, Lang, List, Polarity, Pred, Rigid, Ty, TyKind, TypingMode, Var,
    VarKind, children,
};
use crate::trait_goals::TraitGoal;
use crate::tys::Tys;

/// The rules of this module's candidates. Every candidate of a `NormalizesTo` frame keeps the
/// normalized self type in `Cand::a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// A `Projection` goal, by the alias's kind (project_goals/mod.rs `compute_projection_goal`).
    /// Stage 1 reads the `NormalizesTo` term from `Cand::b`.
    Project,
    /// The param env's projection clause at this index (normalizes_to.rs `match_assumption`,
    /// through assembly/mod.rs `assemble_param_env_candidates`).
    Env(u32),
    /// Item bound `Cand::n` of the alias `Cand::c` (`Cand::d` its item or opaque), for a trait
    /// goal or a `NormalizesTo` goal (assembly/mod.rs `assemble_alias_bound_candidates_recur`,
    /// matched as `probe_and_consider_implied_clause` does).
    Bound { self_bounds: bool },
    /// The impl `Cand::d` (normalizes_to.rs `consider_impl_candidate`); stage 1 reads the impl's
    /// fresh arguments from `Cand::b` (a tuple of them).
    Impl,
    /// The `dyn` self type's projection bound at this index of its list, `Cand::d` its trait
    /// (normalizes_to.rs `probe_and_consider_object_bound_candidate`).
    Object(u32),
    /// The alias is rigid (normalizes_to.rs `instantiate_normalizes_to_as_rigid`, the
    /// `inject_normalize_to_rigid_candidate` of `assemble_and_merge_candidates`).
    Rigid,
    /// A GAT argument is an unconstrained variable (`inject_forced_ambiguity_candidate` of
    /// `compute_normalizes_to_goal`).
    GatAmbiguous,
    /// The goal references an error (normalizes_to.rs `consider_error_guaranteed_candidate`).
    ErrorTerm,
    /// `FnOnce::Output` of a callable self type (normalizes_to.rs
    /// `consider_builtin_fn_trait_candidates`; builtin.rs `normalize_fn_once_output`).
    FnOnceOutput,
    /// `Future::Output` of an async coroutine (normalizes_to.rs
    /// `consider_builtin_future_candidate`; builtin.rs `normalize_future_output`).
    FutureOutput,
    /// One of the async traits' associated types of a callable self type (normalizes_to.rs
    /// `consider_builtin_async_fn_trait_candidates`; async_fn.rs `normalize`).
    AsyncFn(crate::async_fn::Assoc),
    /// `DiscriminantKind::Discriminant` (normalizes_to.rs
    /// `consider_builtin_discriminant_kind_candidate`; builtin.rs `normalize_discriminant`).
    Discriminant,
    /// `Pointee::Metadata` (normalizes_to.rs `consider_builtin_pointee_candidate`; builtin.rs
    /// `metadata_ty`).
    Metadata,
    /// Not a candidate: the frame's normalized self type kept from assembly stage 0 to stage 1
    /// in `Cand::a`; removed before assembly is done.
    Stash,
}

/// The error for an alias this port has no rule or no facts for (see the module doc).
fn unsupported(what: Unsupported) -> Stop {
    Stop::Error(SolveError::Unsupported(what))
}

#[track_caller]
fn malformed() -> Stop { Stop::Error(SolveError::Malformed(crate::error::bad_pred())) }

/// Bounds and defaults can ignore every argument. Compare both declared
/// counts before substitution, even when their sum matches the projection.
pub(crate) fn checked_member<'w>(
    trait_: Def, item: Def, assoc: AssocDef, td: TraitDef<'w>,
) -> Result<&'w AssocTy, Stop> {
    let Some(member) = td.assoc.iter().find(|m| m.def == item) else {
        return Err(unsupported(Unsupported::MemberNotFiled { trait_, item }));
    };
    if td.generics != assoc.parent_generics || member.own_generics != assoc.own_generics {
        return Err(malformed());
    }
    Ok(member)
}

/// The parts of an alias term.
fn alias_parts<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, t: Ty) -> Option<(Rigid, AliasKind, Def, List)> {
    let TyKind::Alias(r, k, d, l) = cx.kind(t) else { return None };
    Some((r, k, d, l))
}

/// Validate the whole projection even for rigid bounds and well-formedness,
/// where no substitution need read the last argument.
pub(crate) fn checked_projection<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>, item: Def, kind: AliasKind, args: List,
) -> Result<(Def, u32, AssocDef), Stop> {
    // Keep the declared counts for checks against the trait's member table.
    let declared = cx.assoc(item)?;
    let mut assoc = declared;
    // Async-call lowering can erase the receiver lifetime. Accept either
    // representation only for this GAT, with the callable's own shape check.
    if assoc.parent_generics == 2 && assoc.own_generics <= 1 && matches!(args.len, 2 | 3) {
        let accepted = crate::async_fn::Assoc::CallRefFuture.accepts_args(&*cx.tys, args);
        let exact = assoc.parent_generics + assoc.own_generics == args.len;
        // Even an exact arity can put a type in the receiver lifetime slot.
        // Validate before an env or impl candidate can bypass the builtin.
        if (!exact || !accepted) && cx.is_lang(item, Lang::CallRefFuture)? {
            if !accepted {
                return Err(malformed());
            }
            assoc.own_generics = args.len - assoc.parent_generics;
        }
    }
    assoc.parent_generics = object_parent_generics(cx, assoc, args);
    let (trait_, parent) = projection_signature(assoc, kind, args.len)?;
    Ok((trait_, parent, declared))
}

// Check this before dispatching to the impl, environment, or builtin paths.
// A constant impl value may never index its own arguments, so importing it
// cannot establish that the caller actually supplied the GAT arguments.
fn projection_signature(a: AssocDef, kind: AliasKind, arity: u32) -> Result<(Def, u32), Stop> {
    let Some(trait_) = a.trait_ else { return Err(malformed()) };
    let expected = match a.kind {
        AssocKind::Type => AliasKind::Projection,
        AssocKind::Const => AliasKind::Const,
        AssocKind::Fn => return Err(malformed()),
    };
    if kind != expected || a.parent_generics == 0 || a.parent_generics.checked_add(a.own_generics) != Some(arity) {
        return Err(malformed());
    }
    Ok((trait_, a.parent_generics))
}

/// The type/const arities in facts omit the object's lifetime arguments.
/// Only a complete lifetime prefix witnessed by the principal can extend
/// the trait part of a projection. The item's own arity is unchanged.
pub(crate) fn object_parent_generics<T: Tys, F: Facts>(
    cx: &Cx<'_, '_, T, F>, a: AssocDef, args: List,
) -> u32 {
    let parent = a.parent_generics;
    let Some(arity) = parent.checked_add(a.own_generics) else { return parent };
    if parent == 0 || args.len <= arity {
        return parent;
    }
    let TyKind::Dynamic(preds, _) = cx.kind(cx.arg(args, 0)) else { return parent };
    if preds.len == 0 {
        return parent;
    }
    let TyKind::ExTrait(d, witness) = cx.kind(cx.arg(preds, 0)) else { return parent };
    let extra = args.len - arity;
    if a.trait_ != Some(d) || witness.len != parent - 1 + extra
        || !(0..extra).all(|i| crate::term::is_region(cx.kind(cx.arg(witness, i)))
            && crate::term::is_region(cx.kind(cx.arg(args, i + 1))))
        || (extra < witness.len && crate::term::is_region(cx.kind(cx.arg(witness, extra))))
    {
        return parent;
    }
    parent + extra
}

/// The variable kind of an alias's value.
fn term_var_kind(k: AliasKind) -> VarKind {
    match k {
        AliasKind::Const => VarKind::Const,
        AliasKind::Projection | AliasKind::Opaque | AliasKind::Inherent | AliasKind::Free => VarKind::Ty,
    }
}

/// `alias` marked rigid (`AliasTerm::to_term(cx, IsRigid::Yes)`).
fn rigid<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, alias: Ty) -> Result<Ty, Stop> {
    match alias_parts(cx, alias) {
        Some((_, k, d, l)) => cx.mk(TyKind::Alias(Rigid::Yes, k, d, l)),
        None => Err(malformed()),
    }
}

/// `alias`'s arguments with the self type replaced (`with_replaced_self_ty`).
fn args_with_self<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, args: List, self_ty: Ty) -> Result<List, Stop> {
    if args.len == 0 {
        return Err(malformed());
    }
    if cx.arg(args, 0) == self_ty {
        return Ok(args);
    }
    let mut v = cx.list_small(args)?;
    *v.as_mut_slice().first_mut().ok_or_else(malformed)? = self_ty;
    cx.mk_list(v.as_slice())
}

/// The first `n` terms of `l`.
fn prefix<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, l: List, n: u32) -> Result<List, Stop> {
    if n > l.len {
        return Err(malformed());
    }
    if n == l.len {
        return Ok(l);
    }
    let v = cx.list_range_small(l, 0, n)?;
    cx.mk_list(v.as_slice())
}

/// The frame's `NormalizesTo` goal.
fn nt_goal<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>) -> Result<(Ty, Ty), Stop> {
    let Pred::NormalizesTo { alias, term } = cx.goal.pred else { return Err(malformed()) };
    Ok((alias, term))
}

/// Whether `x` and `y` are the same alias, rigid or not.
fn same_alias<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, x: Ty, y: Ty) -> bool {
    let (Some((_, k1, d1, l1)), Some((_, k2, d2, l2))) = (alias_parts(cx, x), alias_parts(cx, y)) else {
        return false;
    };
    if k1 != k2 || d1 != d2 || l1.len != l2.len {
        return false;
    }
    (0..l1.len).all(|i| cx.resolve(cx.arg(l1, i)) == cx.resolve(cx.arg(l2, i)))
}

/// The self type of a clause (`Clause::self_ty` as `item_self_bounds` splits on it).
fn pred_self<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, p: Pred) -> Option<Ty> {
    match p {
        Pred::Trait { args, .. } | Pred::HostEffect { args, .. } => (args.len > 0).then(|| cx.arg(args, 0)),
        Pred::Projection { alias, .. } => {
            let (_, _, _, l) = alias_parts(cx, alias)?;
            (l.len > 0).then(|| cx.arg(l, 0))
        }
        Pred::TypeOutlives { ty, .. } => Some(ty),
        Pred::NormalizesTo { .. } | Pred::RegionOutlives { .. } | Pred::WellFormed(_)
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. } | Pred::DynCompatible(_)
        | Pred::ConstHolds { .. } | Pred::ForFields { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => None,
    }
}

/// `t` with every non-rigid alias outside a binder replaced by a fresh variable and a
/// `Projection` goal relating them (the reference's `EvalCtxt::normalize`, which registers a
/// projection goal per alias it folds). Aliases inside the replaced ones are normalized by those
/// goals, lazily.
pub(crate) fn normalize<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, t: Ty) -> Result<Ty, Stop> {
    if !cx.tys.flags(t).has(Flags::HAS_NON_RIGID_ALIAS) {
        return Ok(t);
    }
    let alloc = cx.alloc;
    let mut goals = guard(CapVec::new(), alloc);
    let r = fold::fold(cx.tys, cx.scratch, t, |tys, x| {
        let f = tys.flags(x);
        if !f.has(Flags::HAS_NON_RIGID_ALIAS) {
            return Ok(Some(x));
        }
        if f.has(Flags::HAS_BOUND) {
            return Ok(None);
        }
        let TyKind::Alias(Rigid::No, k, ..) = tys.kind(x) else { return Ok(None) };
        let v = tys.fresh(term_var_kind(k))?;
        with alloc = alloc { goals.0.push((x, v)) };
        Ok(Some(v))
    })?;
    for &(alias, term) in goals.0.iter() {
        cx.add(GoalSource::Misc, Pred::Projection { alias, term })?;
    }
    Ok(r)
}

/// Whether the trait assembly must normalize the self type `t` before assembling
/// (mod.rs `structurally_normalize_term`'s condition, with `renormalize_rigid_aliases` false,
/// rustc's default: only a non-rigid alias is normalized; a rigid one is already as normal as it
/// gets, and every alias kind, opaques included, is non-rigid until normalization marks it).
pub fn needs_normalizing<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, t: Ty) -> Result<bool, Stop> {
    Ok(matches!(cx.kind(t), TyKind::Alias(Rigid::No, ..)))
}

/// Assembles the frame's candidates for a `Projection` or `NormalizesTo` goal.
pub fn assemble<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    stage: u8,
    out: &mut CapVec<Cand>,
) -> Result<AStep, Stop> {
    match cx.goal.pred {
        // project_goals/mod.rs `compute_projection_goal`: one way to compute it.
        Pred::Projection { .. } => {
            cx.push_candidate(out, Cand::new(Source::Builtin(BuiltinSource::Misc), CandRule::Alias(Rule::Project)))?;
            Ok(AStep::Done)
        }
        Pred::NormalizesTo { alias, .. } => assemble_normalizes_to(cx, alias, stage, out),
        Pred::Trait { .. } | Pred::HostEffect { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
        | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
        | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ForFields { .. }
        | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => Err(malformed()),
    }
}

/// A candidate of a `NormalizesTo` frame, its normalized self type kept in `a`.
fn cand(source: Source, rule: Rule, self_ty: Ty) -> Cand {
    let mut c = Cand::new(source, CandRule::Alias(rule));
    c.a = self_ty;
    c
}

fn forced_ambiguity(source: Source) -> Cand {
    Cand::new(source, CandRule::Certain(Certainty::Ambiguous))
}

/// normalizes_to.rs `compute_normalizes_to_goal` with assembly/mod.rs
/// `assemble_and_merge_candidates` and `assemble_and_evaluate_candidates`: stage 0 asks how the
/// trait goal is proven (`probe(compute_trait_goal)`) and normalizes the self type
/// (`structurally_normalize_ty`); stage 1 assembles by the proven-via: `ParamEnv` and
/// `AliasBound` assemble alias bounds and the param env (`AssembleCandidatesFrom::EnvAndBounds`)
/// with the rigid and GAT candidates the merge picks from; `Misc` assembles everything.
fn assemble_normalizes_to<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    alias: Ty,
    stage: u8,
    out: &mut CapVec<Cand>,
) -> Result<AStep, Stop> {
    let Some((_, kind, item, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
    let (trait_, tgen, _) = checked_projection(cx, item, kind, args)?;
    if stage == 0 {
        let targs = prefix(cx, args, tgen)?;
        cx.add_via(Pred::Trait { trait_, args: targs, polarity: Polarity::Positive })?;
        let self_ty = cx.resolve(cx.arg(args, 0));
        if needs_normalizing(cx, self_ty)? {
            let v = cx.fresh_ty()?;
            cx.add(GoalSource::NormalizeGoal, Pred::Projection { alias: self_ty, term: v })?;
            cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::Stash, v))?;
        }
        return Ok(AStep::Then(1));
    }

    let mut self_ty = cx.arg(args, 0);
    if let Some(i) = out.as_slice().iter().rposition(|c| c.rule == CandRule::Alias(Rule::Stash)) {
        self_ty = out.remove_shift(i).a;
    }
    let self_ty = cx.resolve(self_ty);
    let via = cx.via();
    // The trait goal has no solution: neither has this one (the `?` after
    // `probe(compute_trait_goal)`).
    if via == Via::Failed {
        return Ok(AStep::No);
    }
    // `proven_via` is `None`: `forced_ambiguity(MaybeInfo::AMBIGUOUS)`.
    if via == Via::None {
        cx.push_candidate(out, forced_ambiguity(Source::Builtin(BuiltinSource::Misc)))?;
        return Ok(AStep::Done);
    }
    // `normalized_self_ty.is_ty_var()`: `try_assemble_bounds_via_registered_opaques`, which with
    // no opaque storage is `forced_ambiguity`.
    if matches!(cx.kind(self_ty), TyKind::Infer(Var { kind: VarKind::Ty, .. })) {
        cx.push_candidate(out, forced_ambiguity(Source::Builtin(BuiltinSource::Misc)))?;
        return Ok(AStep::Done);
    }

    push_alias_bounds(cx, self_ty, Want::Projection(item), out)?;

    let env = cx.env;
    for (i, cl) in env.iter().enumerate() {
        let Pred::Projection { alias: ca, term: ct } = cl.pred else { continue };
        // `fast_reject_assumption`: the same associated item.
        if !matches!(alias_parts(cx, ca), Some((_, _, d, _)) if d == item) {
            continue;
        }
        let flags = cx.tys.flags(ca).union(cx.tys.flags(ct));
        let global = cl.bound == 0
            && !flags.has(
                Flags::HAS_PARAM
                    | Flags::HAS_PLACEHOLDER
                    | Flags::HAS_INFER
                    | Flags::HAS_RE_INFER
                    | Flags::HAS_FREE_REGION
                    | Flags::HAS_BOUND,
            );
        cx.push_candidate(out, cand(Source::ParamEnv { global }, Rule::Env(crate::error::row(i)?), self_ty))?;
    }

    match via {
        Via::ParamEnv | Via::AliasBound => {
            // An assumption for another Self or GAT argument can fail probing.
            // Only successful env candidates take precedence at merge time.
            push_object_bounds(cx, self_ty, trait_, item, out)?;
            cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::Rigid, self_ty))?;
            if gat_args_unconstrained(cx, args, tgen) {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::GatAmbiguous, self_ty))?;
            }
        }
        Via::Misc | Via::None | Via::Failed => {
            if cx.tys.flags(alias).has(Flags::HAS_ERROR) {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::ErrorTerm, self_ty))?;
            }
            // The builtin `NormalizesTo` candidates (`assemble_builtin_impl_candidates`): of
            // them `FnOnce::Output` and `Future::Output` are ported (the module doc).
            if cx.is_lang(item, Lang::FnOnceOutput)? {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::FnOnceOutput, self_ty))?;
            }
            if cx.is_lang(item, Lang::FutureOutput)? {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::FutureOutput, self_ty))?;
            }
            for which in crate::async_fn::Assoc::ALL {
                if cx.is_lang(item, which.lang())? {
                    cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::AsyncFn(which), self_ty))?;
                }
            }
            if cx.is_lang(item, Lang::Discriminant)? {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::Discriminant, self_ty))?;
            }
            if cx.is_lang(item, Lang::Metadata)? {
                cx.push_candidate(out, cand(Source::Builtin(BuiltinSource::Misc), Rule::Metadata, self_ty))?;
            }
            match crate::object_shape::shape_of_ty(&*cx.tys, self_ty) {
                None => cx.push_candidate(out, forced_ambiguity(Source::Builtin(BuiltinSource::Misc)))?,
                Some(shape) => {
                    let set = cx.impls(trait_, shape)?;
                    for &i in set.impls {
                        let mut c = cand(Source::Impl(i), Rule::Impl, self_ty);
                        c.d = i;
                        cx.push_candidate(out, c)?;
                    }
                }
            }
            push_object_bounds(cx, self_ty, trait_, item, out)?;
        }
    }
    Ok(AStep::Done)
}

/// Whether a GAT argument of the alias is an unresolved variable (`compute_normalizes_to_goal`'s
/// forced-ambiguity check; an argument that is itself an alias is not normalized first).
fn gat_args_unconstrained<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, args: List, tgen: u32) -> bool {
    (tgen..args.len)
        .any(|i| matches!(cx.kind(cx.arg(args, i)), TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Const, .. })))
}

/// The projection bounds of a `dyn` self type for `item` (assembly/mod.rs
/// `assemble_object_bound_candidates`, the bounds written on the object type; supertrait
/// elaboration is not done here).
fn push_object_bounds<T: Tys, F: Facts>(
    cx: &Cx<'_, '_, T, F>, self_ty: Ty, trait_: Def, item: Def, out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    let TyKind::Dynamic(l, _) = cx.kind(self_ty) else { return Ok(()) };
    for i in 0..l.len {
        if matches!(cx.kind(cx.arg(l, i)), TyKind::ExProj(d, ..) if d == item) {
            cx.push_candidate(out, Cand { d: trait_, ..cand(Source::Builtin(BuiltinSource::Object), Rule::Object(i), self_ty) })?;
        }
    }
    Ok(())
}

/// Which bounds an alias-bound assembly wants.
#[derive(Clone, Copy)]
enum Want {
    Trait(Def, Polarity),
    Projection(Def),
}

/// Fetch the complete range once. Re-reading the trait and searching its members
/// for each bound makes an item with B bounds in an M-member trait cost B * M.
fn item_bounds<'c, T: Tys, F: Facts>(
    cx: &mut Cx<'c, '_, T, F>,
    kind: AliasKind,
    def: Def,
    args: List,
) -> Result<(&'c [Pred], Portable<'c>), Stop> {
    match kind {
        AliasKind::Opaque => {
            let op = cx.opaque(def)?;
            if u32::try_from(op.bounds.len()).is_err() {
                return Err(Stop::Error(SolveError::Limit(Limit::Walk)));
            }
            Ok((op.bounds, op.portable))
        }
        AliasKind::Projection => {
            let (trait_, _, assoc) = checked_projection(cx, def, kind, args)?;
            let td = cx.trait_def(trait_)?;
            let at = checked_member(trait_, def, assoc, td)?;
            let bounds = crate::builtin::assoc_bounds(td.item_bounds, at)?;
            Ok((bounds, td.portable))
        }
        AliasKind::Const | AliasKind::Inherent | AliasKind::Free => Err(malformed()),
    }
}

/// assembly/mod.rs `assemble_alias_bound_candidates_recur`, as a loop: the self bounds of the
/// rigid alias self type (`AliasBoundKind::SelfBounds`), then the non-self bounds of each
/// projection's self type in turn (`NonSelfBounds`); a variable met below the top is ambiguous.
/// A nested self type is not normalized first: the bounds of a nested alias hold for whatever it
/// normalizes to, so they are read as they are.
fn push_alias_bounds<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    self_ty: Ty,
    want: Want,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    let mut level = self_ty;
    let mut self_bounds = true;
    // Each round moves to a strict subterm, so the rounds are at most the term's size.
    for _ in 0..fold::MAX_WALK {
        let t = cx.resolve(level);
        match cx.kind(t) {
            TyKind::Alias(_, k @ (AliasKind::Projection | AliasKind::Opaque), d, largs) => {
                let (bounds, portable) = item_bounds(cx, k, d, largs)?;
                for (index, &p) in bounds.iter().enumerate() {
                    let i = crate::error::row(index)?;
                    let wanted = match want {
                        Want::Trait(tr, pol) => matches!(p, Pred::Trait { trait_, polarity, .. }
                            if tr == trait_ && pol == polarity),
                        Want::Projection(item) => {
                            let Pred::Projection { alias, .. } = p else { continue };
                            matches!(portable.nodes.get(crate::index(alias.0)), Some(TyKind::Alias(_, _, d2, _)) if *d2 == item)
                        }
                    };
                    if !wanted {
                        continue;
                    }
                    let p = cx.import_alias_bound(d, i, portable, p, largs)?;
                    let is_self = pred_self(cx, p).is_some_and(|s| same_alias(cx, s, t));
                    if is_self != self_bounds {
                        continue;
                    }
                    let mut c = cand(Source::AliasBound { self_bounds }, Rule::Bound { self_bounds }, self_ty);
                    c.c = t;
                    c.d = d;
                    c.n = i;
                    cx.push_candidate(out, c)?;
                }
                if k != AliasKind::Projection || largs.len == 0 {
                    return Ok(());
                }
                level = cx.arg(largs, 0);
                self_bounds = false;
            }
            TyKind::Infer(v) => {
                if v.kind == VarKind::Ty && !self_bounds {
                    cx.push_candidate(out, forced_ambiguity(Source::AliasBound { self_bounds: false }))?;
                }
                return Ok(());
            }
            TyKind::Alias(_, AliasKind::Inherent | AliasKind::Free | AliasKind::Const, ..)
            | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
            | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Dynamic(..) | TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Bound(..)
            | TyKind::Canonical(_) | TyKind::Error | TyKind::ReStatic | TyKind::ReParam(_)
            | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..)
            | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExTrait(..)
            | TyKind::ExProj(..) | TyKind::ExAuto(_) => return Ok(()),
        }
    }
    Err(Stop::Error(SolveError::Limit(Limit::Walk)))
}

/// Whether rigid alias `t` (`AliasKind::Projection | AliasKind::Opaque`) directly declares
/// positive trait `trait_` among its own item bounds (e.g. `trait Built { type Value<'a>: Sized; }`
/// proves `<B as Built>::Value<'a>: Sized` for `<Placed<B> as Pointee>::Metadata == ()`).
pub(crate) fn alias_has_item_bound_trait<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    t: Ty,
    k: AliasKind,
    d: Def,
    largs: List,
    wanted_trait: Def,
) -> Result<bool, Stop> {
    let (bounds, portable) = item_bounds(cx, k, d, largs)?;
    for (index, &p) in bounds.iter().enumerate() {
        let i = crate::error::row(index)?;
        let Pred::Trait { trait_, polarity: Polarity::Positive, .. } = p else { continue };
        if trait_ != wanted_trait {
            continue;
        }
        let p = cx.import_alias_bound(d, i, portable, p, largs)?;
        if pred_self(cx, p).is_some_and(|s| same_alias(cx, s, t)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The alias bounds of a trait goal whose self type `g.self_ty` is a rigid alias
/// (assembly/mod.rs `assemble_alias_bound_candidates`).
pub fn assemble_alias_bounds<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    push_alias_bounds(cx, g.self_ty, Want::Trait(g.trait_, g.polarity), out)
}

/// Runs a candidate's rule.
pub fn step<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    match rule {
        Rule::Project => step_project(cx, cand, stage),
        Rule::Env(i) => step_env(cx, cand, i),
        Rule::Bound { self_bounds } => step_bound(cx, cand, self_bounds),
        Rule::Impl => step_impl(cx, cand, stage),
        Rule::Object(i) => step_object(cx, cand, i),
        // normalizes_to.rs `instantiate_normalizes_to_as_rigid`.
        Rule::Rigid => {
            let (alias, term) = nt_goal(cx)?;
            let r = rigid(cx, alias)?;
            if cx.eq(term, r)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
        Rule::GatAmbiguous => Ok(Step::Done(Certainty::Ambiguous)),
        // normalizes_to.rs `consider_error_guaranteed_candidate`.
        Rule::ErrorTerm => {
            let (_, term) = nt_goal(cx)?;
            let e = cx.mk(TyKind::Error)?;
            if cx.eq(term, e)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
        Rule::FnOnceOutput => {
            let (alias, term) = nt_goal(cx)?;
            let Some((_, _, _, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
            crate::builtin::normalize_fn_once_output(cx, cand.a, args, term)
        }
        Rule::FutureOutput => {
            let (_, term) = nt_goal(cx)?;
            crate::builtin::normalize_future_output(cx, cand.a, term)
        }
        Rule::AsyncFn(which) => {
            let (alias, term) = nt_goal(cx)?;
            let Some((_, _, _, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
            crate::async_fn::normalize(cx, cand.a, args, term, which)
        }
        Rule::Discriminant => {
            let (alias, term) = nt_goal(cx)?;
            match crate::builtin::discriminant_ty(cx, cand.a)? {
                Some(d) => if cx.eq(term, d)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) },
                // A parameter, placeholder or alias: the projection stays (rigid).
                None => {
                    let r = rigid(cx, alias)?;
                    if cx.eq(term, r)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
                }
            }
        }
        Rule::Metadata => {
            let (alias, term) = nt_goal(cx)?;
            let Some((_, kind, item, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
            // Stage 0 walks from the self type; each later stage from the tail the stage before
            // normalized (`cand.b`), as the reference's nested `<tail as Pointee>::Metadata`
            // normalizes its self type before its rule runs.
            let from = if stage == 0 { cand.a } else { cand.b };
            let d = match crate::builtin::metadata_ty(cx, from)? {
                crate::builtin::Metadata::Is(d) => d,
                // `<tail as Pointee>::Metadata`, rigid: the tail's sizedness is not known here.
                crate::builtin::Metadata::Rigid(tail) => {
                    let l = args_with_self(cx, args, tail)?;
                    cx.mk(TyKind::Alias(Rigid::Yes, kind, item, l))?
                }
                crate::builtin::Metadata::Ambiguous => return Ok(Step::Done(Certainty::Ambiguous)),
                crate::builtin::Metadata::Normalize(tail) => {
                    let Some(next) = stage.checked_add(1) else {
                        return Err(Stop::Error(SolveError::Limit(Limit::Walk)));
                    };
                    let v = cx.fresh_ty()?;
                    cand.b = v;
                    cx.add(GoalSource::NormalizeGoal, Pred::Projection { alias: tail, term: v })?;
                    return Ok(Step::Then(next));
                }
            };
            if cx.eq(term, d)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
        Rule::Stash => Err(malformed()),
    }
}

/// project_goals/mod.rs `compute_projection_goal`, by the alias's kind.
fn step_project<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, stage: u8) -> Result<Step, Stop> {
    let Pred::Projection { alias, term } = cx.goal.pred else { return Err(malformed()) };
    let Some((_, kind, def, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
    match kind {
        AliasKind::Projection => normalize_associated_term(cx, cand, alias, term, kind, stage),
        AliasKind::Const => {
            let a = cx.assoc(def)?;
            if a.kind == AssocKind::Const && a.trait_.is_some() {
                normalize_associated_term(cx, cand, alias, term, kind, stage)
            } else if a.trait_.is_none() && a.kind == AssocKind::Const {
                Err(unsupported(Unsupported::InherentAlias))
            } else {
                Err(unsupported(Unsupported::AnonConst))
            }
        }
        AliasKind::Opaque => normalize_opaque_type(cx, alias, term, def, args),
        AliasKind::Inherent => Err(unsupported(Unsupported::InherentAlias)),
        AliasKind::Free => Err(unsupported(Unsupported::FreeAlias)),
    }
}

/// project_goals/mod.rs `normalize_associated_term`: a `NormalizesTo` goal with a fresh term,
/// then the expected term equated with what it gave (the `NormalizesTo` response hands its
/// pending nested goals to this goal: the engine's part).
fn normalize_associated_term<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    cand: &mut Cand,
    alias: Ty,
    term: Ty,
    kind: AliasKind,
    stage: u8,
) -> Result<Step, Stop> {
    if stage == 0 {
        let v = cx.fresh(term_var_kind(kind))?;
        cand.b = v;
        cx.add(GoalSource::NormalizeGoal, Pred::NormalizesTo { alias, term: v })?;
        return Ok(Step::Then(1));
    }
    if cx.eq(term, cand.b)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
}

/// project_goals/opaque_types.rs `normalize_opaque_type`: in coherence, the item bounds with the
/// opaque replaced by the expected type, and ambiguity; in analysis, the hidden type when the
/// asking body may see it, else the opaque as a rigid alias.
fn normalize_opaque_type<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    alias: Ty,
    term: Ty,
    def: Def,
    args: List,
) -> Result<Step, Stop> {
    // The opaque's fact is read only by the modes that use it: in analysis the answer is the
    // alias itself, so neither its bounds nor its hidden type is a read of this goal (an edit
    // of the defining body's hidden type does not recheck a caller through it here).
    match cx.mode {
        TypingMode::Coherence => {
            let op = cx.opaque(def)?;
            // `add_item_bounds_for_hidden_type`.
            for &b in op.bounds {
                let p = cx.import_pred(op.portable, b, args)?;
                let p = cx.map_pred(p, |cx, t| {
                    Ok(fold::fold_at_depth(cx.tys, cx.scratch, t, |tys, scratch, x, depth| {
                        let TyKind::Alias(_, AliasKind::Opaque, d, l) = tys.kind(x) else { return Ok(None) };
                        if d != def || l.len != args.len {
                            return Ok(None);
                        }
                        for i in 0..l.len {
                            let arg = tys.list_get(args, i);
                            if tys.list_get(l, i) != fold::land(tys, scratch, arg, depth)? {
                                return Ok(None);
                            }
                        }
                        Ok(Some(fold::land(tys, scratch, term, depth)?))
                    })?)
                })?;
                cx.add(GoalSource::Misc, p)?;
            }
            Ok(Step::Done(Certainty::Ambiguous))
        }
        // RIGID in analysis (opaque_types.rs, `TypingMode::Analysis` outside the defining
        // scope: `instantiate_normalizes_to_as_rigid`): a caller may not know the hidden type
        // (the Reference, "Abstract return types"), only the opaque's item bounds
        // (`<O as Future>::Output` from `impl Future<Output = u32>`, assembly's alias-bound
        // candidates). The defining body never asks here: it has a variable for its own
        // opaque (blaze-typeck rules/opaque_def.rs). The hidden type is seen only by an auto
        // trait (structural.rs). Revealing it here accepted `let x: u32 = make();` for
        // `fn make() -> impl Sized { 0u32 }`, and over blaze-ty's relation (which, as rustc's
        // `generalize_alias_ty`, replaces each alias nested in a bound type by a variable and
        // a projection goal) a recursive future's hidden type `(.., Box<O>)` asked `O`'s
        // normalization inside `O`'s own, an inductive cycle: overflow, so `spawn(f())`'s
        // `Send` was undecided (`OpaqueAutoUndecided`) where rustc accepts it.
        TypingMode::Analysis => {
            let r = rigid(cx, alias)?;
            if cx.eq(term, r)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
        TypingMode::PostAnalysis => {
            // ONE layer: the hidden type as it is (opaque_types.rs, `TypingMode::PostAnalysis`:
            // `type_of(def).instantiate(args)`), its own aliases kept as aliases for whoever
            // relates them next (the Reference, "Impl trait": after type checking an opaque is
            // its hidden type). By the expected term, resolved:
            //
            // - an unbound variable (the goal's fresh one, `normalize_associated_term`): bound
            //   by structure, deferring nothing. A recursive future's hidden type `(..,
            //   Pin<Box<O>>)` binds it and does NOT ask `O`'s normalization inside `O`'s own
            //   (the lazy relation would generalize the inner `O` into a nested `Projection {
            //   O, ?v }`, canonically this goal: a cycle answered overflow).
            // - the opaque itself at equal arguments: equal, nothing revealed (a recursive
            //   future's interior holds `O` on both sides of a relation).
            // - any other term: equal to the hidden type as the two infinite unfoldings are
            //   ([`eq_revealing`]: a non-rigid opaque met against another term is revealed one
            //   more layer, with coinduction guarded by matching constructors). The LAZY relation this
            //   took deferred the inner `O` against a non-alias as `Projection { O, ?x }` with
            //   `?x` generalized from that term, the `O` inside it a fresh `?y` with its own
            //   `Projection { O, ?y }`; `?y` bound first to the hidden type `F[O]` made the
            //   first goal `Projection { O, F[F[O]] }`, its parent again: an inductive cycle
            //   answered overflow, so `<fn f as FnOnce<()>>::Output == ?U` with `?U` unified
            //   with `f`'s future was Ambiguous and the instance `NotGround` (blaze-typeck
            //   suite/opaque_post_analysis_recursive.rs). rustc never meets the question: its
            //   coroutine type is `Coroutine(def, args)`, the witness computed apart
            //   (`coroutine_hidden_types`); blaze's future carries its interior as a term, so
            //   two recursive futures are equal as regular trees are (equi-recursive types:
            //   Amadio and Cardelli, "Subtyping recursive types", 1993: equal iff their
            //   unfoldings are, assuming pairs only after matching a constructor).
            //
            // In this mode every opaque the caller hands in is non-rigid too (blaze-typeck
            // infer/mod.rs `mk`, `TyView::Opaque`): a rigid `O` in a goal met this hidden type's
            // non-rigid `O` as two terms, and `O_rigid` against the revealed coroutine was a
            // constructor mismatch (an instance's impl `where <fn f as FnOnce<()>>::Output ==
            // {f's future}` was `NoImpl`).
            let op = cx.opaque_hidden(def)?;
            let value = match op.hidden {
                Some(h) => cx.import(op.portable, h, args)?,
                None => rigid(cx, alias)?,
            };
            let related = if matches!(cx.kind(term), TyKind::Infer(Var { kind: VarKind::Ty, .. })) {
                cx.eq_structurally(term, value)?
            } else if cx.eq_structurally(term, alias)? {
                true
            } else {
                eq_revealing(cx, term, alias, value)?
            };
            if related { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
    }
}

/// Bound the whole relation, including every step spent unfolding opaque heads.
const MOST_REVEALING_PAIRS: u32 = 1 << 16;

/// `term == alias` after type checking (`TypingMode::PostAnalysis`), `value` the one layer
/// of `alias` revealed: the two infinite unfoldings equal. A pair is related by structure,
/// both sides resolved:
/// - an inference variable on either side binds by structure (the opaque kept unrevealed);
/// - a pair with no non-rigid alias is the solver's own relation ([`Cx::eq`]);
/// - a non-rigid OPAQUE against another term is revealed one layer (its hidden type, rigid
///   when it has none). Repeating a pair before matching a constructor fails. Once a
///   constructor matches, those pairs can close cycles coinductively;
/// - another non-rigid alias (a projection, a constant) is the solver's lazy relation, a
///   nested goal as everywhere else;
/// - two constructors equal at their heads, their children paired; else not equal.
///
/// `false`: not equal; the caller's probe rolls back what bound.
fn eq_revealing<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, term: Ty, alias: Ty, value: Ty) -> Result<bool, Stop> {
    let alloc = cx.alloc;
    let mut work = guard(with alloc = alloc { CapVec::with_capacity(16) }, alloc);
    let mut assumed: Set<(Ty, Ty), FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc: cx.alloc, capacity: Some(8) });
    let mut unfolding = guard(with alloc = alloc { CapVec::with_capacity(8) }, alloc);
    let mut seen_a: Set<Ty, FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc: cx.alloc, capacity: Some(4) });
    let mut seen_b: Set<Ty, FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc: cx.alloc, capacity: Some(4) });
    with alloc = alloc { work.0.push((term, value)) };
    let mut pairs = 0u32;
    while let Some((mut a, mut b)) = work.0.pop() {
        unfolding.0.clear();
        seen_a.clear();
        seen_b.clear();
        if pairs == 0 {
            // The caller already unfolded the right side once.
            let rterm = cx.resolve(term);
            let ralias = cx.resolve(alias);
            with alloc = alloc { unfolding.0.push((rterm, ralias)) };
            seen_b.insert(ralias);
        }
        loop {
            pairs += 1;
            if pairs > MOST_REVEALING_PAIRS {
                return Err(Stop::Error(SolveError::Limit(Limit::Walk)));
            }
            a = cx.resolve(a);
            b = cx.resolve(b);
            if a == b || assumed.contains(&(a, b)) || seen_b.contains(&a) || seen_a.contains(&b) {
                break;
            }
            let (ka, kb) = (cx.tys.kind(a), cx.tys.kind(b));
            if matches!(ka, TyKind::Infer(_)) || matches!(kb, TyKind::Infer(_)) {
                if !cx.eq_structurally(a, b)? {
                    return Ok(false);
                }
                break;
            }
            let non_rigid = |f: Flags| f.has(Flags::HAS_NON_RIGID_ALIAS);
            if !non_rigid(cx.tys.flags(a)) && !non_rigid(cx.tys.flags(b)) {
                if !cx.eq(a, b)? {
                    return Ok(false);
                }
                break;
            }
            let opaque = |k: TyKind| matches!(k, TyKind::Alias(Rigid::No, AliasKind::Opaque, ..));
            let oa = opaque(ka);
            let ob = opaque(kb);
            if oa || ob {
                if oa && !seen_a.contains(&a) {
                    seen_a.insert(a);
                    with alloc = alloc { unfolding.0.push((a, b)) };
                    a = reveal_one(cx, a)?;
                    continue;
                }
                if ob && !seen_b.contains(&b) {
                    seen_b.insert(b);
                    with alloc = alloc { unfolding.0.push((a, b)) };
                    b = reveal_one(cx, b)?;
                    continue;
                }
                return Ok(false);
            }
            if matches!(ka, TyKind::Alias(Rigid::No, ..)) || matches!(kb, TyKind::Alias(Rigid::No, ..)) {
                if !cx.eq(a, b)? {
                    return Ok(false);
                }
                break;
            }
            if !same_head(ka, kb)
                || (matches!(ka, TyKind::FnPtr(..)) && cx.tys.fn_binder(a) != cx.tys.fn_binder(b))
            {
                return Ok(false);
            }
            // Shared subtrees can occur exponentially often in the unfolding.
            // A matched constructor guards both the alias pairs and this pair.
            assumed.insert((a, b));
            // Only a matching constructor guards the recursive hypotheses.
            for &pair in unfolding.0.iter() {
                assumed.insert(pair);
            }
            let left = children(ka);
            let right = children(kb);
            // Every pending sibling will cost at least one pair. Bound wide
            // lists before allocating or reading them, even on a shared DAG.
            if let Children::List(l) | Children::ListThen(l, _) = left {
                let remaining = crate::index(MOST_REVEALING_PAIRS - pairs);
                let pending = work.0.len() + usize::from(matches!(left, Children::ListThen(..)));
                if pending > remaining || crate::index(l.len) > remaining - pending {
                    return Err(Stop::Error(SolveError::Limit(Limit::Walk)));
                }
            }
            match left {
                Children::None => {
                    let Children::None = right else { return Ok(false) };
                }
                Children::One(x) => {
                    let Children::One(y) = right else { return Ok(false) };
                    with alloc = alloc { work.0.push((x, y)) };
                }
                Children::Two(x1, x2) => {
                    let Children::Two(y1, y2) = right else { return Ok(false) };
                    with alloc = alloc { work.0.push((x1, y1)) };
                    with alloc = alloc { work.0.push((x2, y2)) };
                }
                Children::List(l) => {
                    let Children::List(m) = right else { return Ok(false) };
                    for i in 0..l.len {
                        with alloc = alloc { work.0.push((cx.arg(l, i), cx.arg(m, i))) };
                    }
                }
                Children::ListThen(l, x) => {
                    let Children::ListThen(m, y) = right else { return Ok(false) };
                    for i in 0..l.len {
                        with alloc = alloc { work.0.push((cx.arg(l, i), cx.arg(m, i))) };
                    }
                    with alloc = alloc { work.0.push((x, y)) };
                }
            }
            break;
        }
    }
    Ok(true)
}

/// One layer of the non-rigid opaque `t`: its hidden type at its arguments, or `t` rigid when
/// it has none (`normalize_opaque_type`'s post-analysis arm).
fn reveal_one<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, t: Ty) -> Result<Ty, Stop> {
    let Some((_, _, def, args)) = alias_parts(cx, t) else { return Err(malformed()) };
    let op = cx.opaque_hidden(def)?;
    match op.hidden {
        Some(h) => cx.import(op.portable, h, args),
        None => rigid(cx, t),
    }
}

/// Whether two kinds are one constructor with the same non-child data and child counts (their
/// children then related pairwise by [`eq_revealing`]); a childless kind is its own head.
fn same_head(a: TyKind, b: TyKind) -> bool {
    // Keep constructor data and arity. The worklist compares all child slots.
    let head = |kind: TyKind| {
        let list = |l: List| List { start: 0, len: l.len };
        let t = Ty::NONE;
        match kind {
            TyKind::Tuple(l) => TyKind::Tuple(list(l)),
            TyKind::Union(l) => TyKind::Union(list(l)),
            TyKind::Record(s, _, l) => TyKind::Record(s, 0, list(l)),
            TyKind::Dynamic(l, _) => TyKind::Dynamic(list(l), t),
            TyKind::Pat(_, l) => TyKind::Pat(t, list(l)),
            TyKind::Ref(_, _, m) => TyKind::Ref(t, t, m),
            TyKind::RawPtr(_, m) => TyKind::RawPtr(t, m),
            TyKind::OutRef(..) => TyKind::OutRef(t, t),
            TyKind::Array(..) => TyKind::Array(t, t),
            TyKind::Slice(_) => TyKind::Slice(t),
            TyKind::Adt(d, l) => TyKind::Adt(d, list(l)),
            TyKind::FnDef(d, l) => TyKind::FnDef(d, list(l)),
            TyKind::Closure(d, l) => TyKind::Closure(d, list(l)),
            TyKind::Coroutine(d, l) => TyKind::Coroutine(d, list(l)),
            TyKind::ExTrait(d, l) => TyKind::ExTrait(d, list(l)),
            TyKind::ExProj(d, l, _) => TyKind::ExProj(d, list(l), t),
            TyKind::FnPtr(l, h) => TyKind::FnPtr(list(l), h),
            TyKind::Alias(r, k, d, l) => TyKind::Alias(r, k, d, list(l)),
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Foreign(_) | TyKind::Param(_) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
            | TyKind::ExAuto(_) => kind,
        }
    };
    head(a) == head(b)
}

/// normalizes_to.rs `match_assumption`: the clause's alias against the goal's (arguments
/// related, the self type the normalized one), then its term against the goal's.
fn step_env<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, i: u32) -> Result<Step, Stop> {
    let (alias, term) = nt_goal(cx)?;
    let Some(&cl) = cx.env.get(crate::index(i)) else { return Err(malformed()) };
    let Pred::Projection { alias: ca, term: ct } = cl.pred else { return Ok(Step::No) };
    // `instantiate_binder_with_infer`.
    let (ca, ct) = if cl.bound > 0 {
        let w = cx.fresh_args(cl.bound)?;
        (cx.instantiate_bound(ca, w)?, cx.instantiate_bound(ct, w)?)
    } else {
        (ca, ct)
    };
    let Some((_, _, _, gargs)) = alias_parts(cx, alias) else { return Err(malformed()) };
    let Some((_, _, _, cargs)) = alias_parts(cx, ca) else { return Ok(Step::No) };
    let gargs = args_with_self(cx, gargs, cand.a)?;
    if !cx.eq_lists(gargs, cargs)? || !cx.eq(term, ct)? {
        return Ok(Step::No);
    }
    Ok(Step::Done(Certainty::Yes))
}

/// An item bound matched against the frame's goal (`probe_and_consider_implied_clause`): for a
/// trait goal `TraitPredicate::match_assumption`, for `NormalizesTo` its `match_assumption`. A
/// self bound's self type is the goal's normalized self type, so position 0 is not related again.
fn step_bound<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, self_bounds: bool) -> Result<Step, Stop> {
    let Some((_, lk, ld, largs)) = alias_parts(cx, cand.c) else { return Err(malformed()) };
    if ld != cand.d {
        return Err(malformed());
    }
    let (bounds, portable) = item_bounds(cx, lk, ld, largs)?;
    let p = *bounds.get(crate::index(cand.n)).ok_or_else(malformed)?;
    let p = cx.import_alias_bound(ld, cand.n, portable, p, largs)?;
    match cx.goal.pred {
        Pred::Trait { trait_, args, polarity } => {
            let Pred::Trait { trait_: bt, args: bargs, polarity: bp } = p else { return Ok(Step::No) };
            if bt != trait_ || bp != polarity || bargs.len != args.len {
                return Ok(Step::No);
            }
            for i in 0..args.len {
                if i == 0 && self_bounds {
                    continue;
                }
                let x = if i == 0 { cand.a } else { cx.arg(args, i) };
                let y = cx.arg(bargs, i);
                if !cx.eq(x, y)? {
                    return Ok(Step::No);
                }
            }
            Ok(Step::Done(Certainty::Yes))
        }
        Pred::NormalizesTo { alias, term } => {
            let Pred::Projection { alias: ba, term: bt } = p else { return Ok(Step::No) };
            let Some((_, _, gd, gargs)) = alias_parts(cx, alias) else { return Err(malformed()) };
            let Some((_, _, bd, bargs)) = alias_parts(cx, ba) else { return Ok(Step::No) };
            if gd != bd || gargs.len != bargs.len {
                return Ok(Step::No);
            }
            for i in 0..gargs.len {
                if i == 0 && self_bounds {
                    continue;
                }
                let x = if i == 0 { cand.a } else { cx.arg(gargs, i) };
                let y = cx.arg(bargs, i);
                if !cx.eq(x, y)? {
                    return Ok(Step::No);
                }
            }
            if cx.eq(term, bt)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
        Pred::Projection { .. } | Pred::HostEffect { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
        | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
        | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ForFields { .. }
        | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => Err(malformed()),
    }
}

/// normalizes_to.rs `probe_and_consider_object_bound_candidate`: the object's `Trait<.., A = T>`
/// against the goal (no supertrait goals, as the reference's `NormalizesTo` override).
fn step_object<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, i: u32) -> Result<Step, Stop> {
    let (alias, term) = nt_goal(cx)?;
    let TyKind::Dynamic(l, _) = cx.kind(cand.a) else { return Ok(Step::No) };
    if i >= l.len {
        return Err(malformed());
    }
    let TyKind::ExProj(_, eargs, et) = cx.kind(cx.arg(l, i)) else { return Ok(Step::No) };
    let Some((_, _, _, gargs)) = alias_parts(cx, alias) else { return Err(malformed()) };
    // The projection arguments and value share one existential binder.
    let width = crate::builtin::operand_width(cx, eargs, Some(et))?;
    let (eargs, et) = if width == 0 {
        (eargs, et)
    } else {
        let with = cx.fresh_args(width)?;
        let args = cx.map_list(eargs, &mut |cx, t| cx.instantiate_bound(t, with))?;
        (args, cx.instantiate_bound(et, with)?)
    };
    let Some(start) = crate::builtin::object_args_start(&*cx.tys, gargs, eargs, 0) else {
        return Ok(Step::No);
    };
    // A query with no explicit lifetime slots refers to this principal's
    // instantiation. A binding for another lifetime cannot supply its value.
    if let TyKind::ExTrait(d, principal) = cx.kind(cx.arg(l, 0)) {
        if d == cand.d {
            let principal = crate::builtin::open_assumption(cx, principal, None)?;
            let mut inherited = 0;
            for j in 0..principal.len {
                let slot = cx.arg(principal, j);
                if !crate::term::is_region(cx.kind(slot)) {
                    break;
                }
                inherited += 1;
                if j >= eargs.len || !cx.eq(slot, cx.arg(eargs, j))? {
                    return Ok(Step::No);
                }
            }
            if start != 0 && start != inherited {
                return Ok(Step::No);
            }
        }
    }
    for j in start..eargs.len {
        let (x, y) = (cx.arg(gargs, j - start + 1), cx.arg(eargs, j));
        if !cx.eq(x, y)? {
            return Ok(Step::No);
        }
    }
    let ignore = crate::builtin::planted(crate::builtin::Planted::ObjectProjIgnoresBinding);
    if ignore || cx.eq(term, et)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
}

/// normalizes_to.rs `consider_impl_candidate`. Stage 0: the impl's header against the goal's
/// trait reference and its where-clauses added, evaluated before the item is read (the
/// reference's `try_evaluate_added_goals` before `type_of`). Stage 1: the eligible item
/// (`fetch_eligible_assoc_item`), its value instantiated (`translate_args`) and normalized.
fn step_impl<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, stage: u8) -> Result<Step, Stop> {
    let (alias, term) = nt_goal(cx)?;
    let Some((_, _, item, args)) = alias_parts(cx, alias) else { return Err(malformed()) };
    let assoc = cx.assoc(item)?;
    let Some(trait_) = assoc.trait_ else { return Err(malformed()) };
    let tgen = object_parent_generics(cx, assoc, args);
    let h = cx.impl_header(cand.d)?.for_trait(trait_)?;
    if stage == 0 {
        // "We have to ignore negative impls when projecting"; a reservation impl is absent
        // outside coherence and never defines an item.
        if h.polarity != ImplPolarity::Positive || h.flags.has(ImplFlags::SCOPED) {
            return Ok(Step::No);
        }
        let iargs = cx.fresh_impl_args_of(cand.d, &h)?;
        let itr = cx.import_list(h.portable, h.args, iargs)?;
        let gargs = args_with_self(cx, args, cand.a)?;
        let gtr = prefix(cx, gargs, tgen)?;
        if !cx.eq_lists(gtr, itr)? {
            return Ok(Step::No);
        }
        for (i, &wc) in h.where_clauses.iter().enumerate() {
            let p = cx.import_pred(h.portable, wc, iargs)?;
            let bound = h.where_clause_bounds.get(i).copied().unwrap_or(0);
            cx.add_bound(GoalSource::ImplWhereBound, p, bound)?;
        }
        // The impl's arguments, kept for stage 1 as one term.
        cand.b = cx.mk(TyKind::Tuple(iargs))?;
        return Ok(Step::Then(1));
    }

    let TyKind::Tuple(iargs) = cx.tys.kind(cand.b) else { return Err(malformed()) };
    let value = match h.assoc.iter().find(|a| a.trait_item == item) {
        // `fetch_eligible_assoc_item`: a final item; `translate_args` from the same impl: the
        // impl's arguments, then the item's own (the goal's arguments after the trait's).
        Some(ia) if ia.own_generics != assoc.own_generics => return Err(malformed()),
        Some(ia) if !ia.is_default => {
            let all = if tgen >= args.len {
                iargs
            } else {
                let len = iargs.len.checked_add(args.len - tgen).ok_or(SolveError::Limit(Limit::Walk))?;
                let mut all = crate::assembly::SmallTys::new_with_len(crate::index(len), cx.alloc)?;
                let values = (0..iargs.len).map(|i| cx.arg(iargs, i)).chain((tgen..args.len).map(|i| cx.arg(args, i)));
                for (slot, value) in all.as_mut_slice().iter_mut().zip(values) {
                    *slot = value;
                }
                cx.mk_list(all.as_slice())?
            };
            cx.import_head(ParamHead::ImplValue { impl_: cand.d, item }, h.portable, ia.value, all)?
        }
        // A `default` item is not eligible: ambiguous in coherence, rigid elsewhere.
        Some(_) => return not_eligible(cx, alias, term),
        // The impl does not define the item: it inherits it from the next impl up its
        // specialization graph that does, and from the trait's default past the root (RFC
        // 1210, "Specialization": an impl that does not define an item inherits it; rustc's
        // `fetch_eligible_assoc_item` walks `specialization_graph::assoc_def`'s ancestors, the
        // trait last). Every ancestor applies wherever this impl does (it is more general), so
        // each is another impl candidate of this goal: with a parent this candidate answers
        // nothing and the ancestors answer, the nearest one that defines the item left by the
        // merge's `filter_specialized_impls` (or the root, with the trait's default). The
        // pinned core: `impl<I> FuseImpl<I> for Fuse<I> where I: FusedIterator` has no `type
        // Item` beside `impl<I: Iterator> FuseImpl<I> for Fuse<I> { type Item = <I as
        // Iterator>::Item; .. }` (core/src/iter/adapters/fuse.rs), and `unsafe impl
        // StepByBackImpl<Range<u16>> for StepBy<Range<u16>>` none beside the blanket
        // `StepByBackImpl` impl (step_by.rs).
        None => {
            if has_parent(cx, trait_, cand.a, cand.d)? {
                return Ok(Step::No);
            }
            let td = cx.trait_def(trait_)?;
            // A trait whose facts hold no member for the item: whether it has a default is not
            // known, so neither is this projection's value (never the error type below, which
            // stands for the program's E0046 and silences every use).
            let member = checked_member(trait_, item, assoc, td)?;
            match member.default {
                // The trait's default, final because the impl is (`translate_args` from the
                // trait: the goal's own arguments).
                Some(d) => cx.import_head(ParamHead::TraitDefault { trait_, item }, td.portable, d, args)?,
                // A root impl without the item and no default is the program's E0046 at the
                // impl, reported there; its projections are the error type, so no second
                // error follows at each use (`consider_impl_candidate`'s `error_response`).
                None => cx.mk(TyKind::Error)?,
            }
        }
    };
    let value = normalize(cx, value)?;
    if cx.eq(term, value)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
}

/// Whether impl `child` of `trait_` specializes another impl of it that may apply to
/// `self_ty` (its parent is more general, so it is in the self type's bucket or the blanket
/// one). A self type with no shape has no bucket to look in: then no impl is a candidate
/// either (assembly forced ambiguity), so this is not asked.
fn has_parent<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, trait_: Def, self_ty: Ty, child: Def) -> Result<bool, Stop> {
    let Some(shape) = crate::object_shape::shape_of_ty(&*cx.tys, self_ty) else { return Err(malformed()) };
    let set = cx.impls(trait_, shape)?;
    for &p in set.impls {
        if p != child && cx.specializes(child, p)? {
            let parent = cx.impl_header(p)?.for_trait(trait_)?;
            if parent.polarity == ImplPolarity::Positive && !parent.flags.has(ImplFlags::SCOPED) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `FetchEligibleAssocItemResponse::NotFound`: ambiguous in coherence, rigid elsewhere.
fn not_eligible<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, alias: Ty, term: Ty) -> Result<Step, Stop> {
    match cx.mode {
        TypingMode::Coherence => Ok(Step::Done(Certainty::Ambiguous)),
        TypingMode::Analysis | TypingMode::PostAnalysis => {
            let r = rigid(cx, alias)?;
            if cx.eq(term, r)? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
        }
    }
}

/// Merges a goal's candidates. `NormalizesTo`: assembly/mod.rs `assemble_and_merge_candidates`
/// after assembly chose its candidates by the proven-via, the impls another impl candidate
/// specializes dropped first (`filter_specialized_impls` with inference constraints allowed:
/// "we drop specialized impls to allow normalization via a final impl"); the others:
/// `try_merge_responses`.
pub fn merge(
    m: &mut Merger<'_, '_>,
    mode: TypingMode,
    goal: Pred,
    cands: &mut CapVec<Done>,
    specializes: &mut dyn FnMut(Def, Def) -> Result<bool, Stop>,
) -> Result<Option<RespId>, Stop> {
    if matches!(goal, Pred::NormalizesTo { .. }) {
        crate::assembly::filter_specialized_impls(m, mode, crate::assembly::InferenceConstraints::Allowed, cands, specializes)?;
        Ok(merge_normalizes_to(m, cands)?)
    } else {
        Ok(m.merge_responses(cands)?)
    }
}

fn is_rule(d: &Done, r: Rule) -> bool {
    d.cand.rule == CandRule::Alias(r)
}

/// A candidate the merge weighs (not the rigid or GAT-ambiguity one, which are picked by name).
fn is_real(d: &Done) -> bool {
    !is_rule(d, Rule::Rigid) && !is_rule(d, Rule::GatAmbiguous)
}

/// `assemble_and_merge_candidates`' merge. With `ParamEnv`/`AliasBound` (the rigid candidate
/// was assembled): no applicable candidate means rigid; else the GAT check; then where-bounds
/// over alias bounds. With `Misc`: param-env candidates ("orphaned" normalization bounds) over
/// the rest. Then `try_merge_candidates`, else `flounder`.
fn merge_normalizes_to(m: &mut Merger<'_, '_>, cands: &[Done]) -> Result<Option<RespId>, SolveError> {
    let real = cands.iter().filter(|d| is_real(d)).count();
    if real == 0 {
        return Ok(cands.iter().find(|d| is_rule(d, Rule::Rigid)).map(|d| d.resp));
    }
    if let Some(g) = cands.iter().find(|d| is_rule(d, Rule::GatAmbiguous)) {
        return Ok(Some(g.resp));
    }
    let any_env = cands.iter().any(|d| is_real(d) && matches!(d.cand.source, Source::ParamEnv { .. }));
    // As in trait selection, an unconstrained object response cannot establish
    // which of two competing sources supplies the associated item.
    if !any_env && cands.iter().any(|d| d.cand.source == Source::Builtin(BuiltinSource::Object))
        && cands.iter().any(|d| matches!(d.cand.source, Source::Impl(_)))
    {
        return m.flounder(cands);
    }
    let keep = |d: &Done| is_real(d) && (!any_env || matches!(d.cand.source, Source::ParamEnv { .. }));
    // `try_merge_candidates` over the kept candidates.
    let mut first: Option<RespId> = None;
    let mut all_equal = true;
    for d in cands.iter().filter(|d| keep(d)) {
        if m.certainty(d.resp) == Certainty::Yes && m.no_constraints(d.resp) {
            return Ok(Some(d.resp));
        }
        match first {
            None => first = Some(d.resp),
            Some(f) => {
                if !m.equal(f, d.resp) {
                    all_equal = false;
                }
            }
        }
    }
    match first {
        None => Ok(None),
        Some(f) if all_equal => Ok(Some(f)),
        // `bail_with_ambiguity`.
        Some(_) => {
            m.bail = crate::why_maybe::Bail::of(cands.iter().filter(|d| keep(d)).map(|d| &d.cand));
            let mut c = Certainty::Ambiguous;
            for d in cands.iter().filter(|d| keep(d)) {
                let x = m.certainty(d.resp);
                if x != Certainty::Yes {
                    c = c.or(x);
                }
            }
            Ok(Some(m.no_constraints_resp(c)?))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AliasKind, AssocDef, AssocKind, AssocTy, BuiltinSource, CapVec, Certainty, Cx, Def, Done,
        List, Merger, Portable, Pred, Rigid, Rule, SolveError, Source, Stop, TraitDef, Ty, TyKind,
        TypingMode, Tys, Via, cand, checked_member, eq_revealing, fold, guard, merge_normalizes_to,
        projection_signature,
    };
    use crate::testing::parse::parse_file;
    use crate::testing::run::{PRELUDE, Report, run_text};

    #[test]
    fn projection_needs_exact_parent_and_item_arguments() {
        let item = AssocDef {
            container: Def(1), trait_: Some(Def(1)), kind: AssocKind::Type,
            parent_generics: 2, own_generics: 1, digest: 0,
        };
        assert_eq!(projection_signature(item, AliasKind::Projection, 3), Ok((Def(1), 2)));
        assert!(projection_signature(item, AliasKind::Projection, 2).is_err());
        assert!(projection_signature(item, AliasKind::Projection, 4).is_err());
        assert!(projection_signature(item, AliasKind::Const, 3).is_err());
        let overflow = AssocDef { own_generics: u32::MAX, ..item };
        assert!(projection_signature(overflow, AliasKind::Projection, 1).is_err());
    }

    #[test]
    fn member_arity_must_agree_even_if_the_total_matches() {
        let assoc = AssocDef {
            container: Def(1), trait_: Some(Def(1)), kind: AssocKind::Type,
            parent_generics: 2, own_generics: 1, digest: 0,
        };
        let members = [AssocTy {
            def: Def(2), own_generics: 1, bounds_start: 0, bounds_len: 0, default: None,
        }];
        let td = TraitDef {
            flags: crate::facts::TraitFlags::default(), generics: 2, lang: None, supertraits: &[],
            where_clauses: &[], assoc: &members, item_bounds: &[], portable: Portable::EMPTY, digest: 0,
        };
        assert!(checked_member(Def(1), Def(2), assoc, td).is_ok());
        for (parent_generics, own_generics) in [(1, 2), (1, 1), (2, 2)] {
            let bad = AssocDef { parent_generics, own_generics, ..assoc };
            assert!(matches!(checked_member(Def(1), Def(2), bad, td), Err(Stop::Error(SolveError::Malformed(_)))));
        }
    }

    #[test]
    fn projection_candidates_are_selected_after_matching_self() -> crate::testing::parse::Parsed<()> {
        let text = "
case unrelated_env = alias.rs assemble_normalizes_to
params T
env T: Iterator<Item = u8>; dyn Iterator<Item = u32>: Iterator
goal <dyn Iterator<Item = u32> as Iterator>::Item == u32 => yes
goal <dyn Iterator<Item = u32> as Iterator>::Item == u8 => no

case multiple_bounds = alias.rs item_bounds
trait Many { type A: Clone; type B: Send + Sync; }
params T
env T: Many
goal <T as Many>::B: Sync => yes
goal <T as Many>::B: Clone => no

case scoped_projection = alias.rs step_impl
trait Example { type A; }
impl Example for u32 { type A = bool; }
scoped_impl impl@local Example for u32 { type A = u8; }
goal <u32 as Example>::A == bool => yes
goal <u32 as Example>::A == u8 => no
";
        let mut report = Report::default();
        run_text("alias.rs", &parse_file(PRELUDE)?, text, &|_| true, &mut report)?;
        assert_eq!(report.passed, 6, "{:?}", report.failures);
        Ok(())
    }

    #[test]
    fn object_projection_cannot_hide_a_competing_impl() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut resps = crate::canon::Responses::new_in(alloc);
        let resp = resps.no_constraints(0, Certainty::Yes, Via::None)?;
        let mut m = Merger { resps: &mut resps, vars: 0, bail: None };
        let rows = [
            Done { cand: cand(Source::Builtin(BuiltinSource::Object), Rule::Object(0), Ty(1)), resp },
            Done { cand: cand(Source::Impl(Def(1)), Rule::Impl, Ty(1)), resp },
        ];
        let Some(answer) = merge_normalizes_to(&mut m, &rows)? else {
            panic!("competing candidates must produce an ambiguous response");
        };
        assert_eq!(m.certainty(answer), Certainty::Ambiguous);
        Ok(())
    }

    #[test]
    fn revealing_a_shared_dag_visits_each_constructor_pair_once() -> Result<(), SolveError> {
        use crate::assembly::{EnvId, Goal, Langs};
        use crate::facts::Ask;
        use crate::readlog::ReadLog;
        use crate::testing::tys::TestTys;
        use crate::testing::world::World;

        let alloc = blaze_own::testing::heap().alloc();
        let world = match World::build(&[]) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let mut tys = TestTys::new();
        let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Opaque, Def(1), List::EMPTY))?;
        let leaf = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Opaque, Def(2), List::EMPTY))?;
        let fields = tys.mk_list(&[leaf])?;
        // Record defaults are deliberately irrelevant to structural equality.
        let mut term = tys.mk(TyKind::Record(7, 1, fields))?;
        let mut value = tys.mk(TyKind::Record(7, 2, fields))?;
        for _ in 0..20 {
            let a = tys.mk_list(&[term, term])?;
            let b = tys.mk_list(&[value, value])?;
            term = tys.mk(TyKind::Tuple(a))?;
            value = tys.mk(TyKind::Tuple(b))?;
        }
        let mut added = guard(CapVec::new(), alloc);
        let mut cx = Cx {
            tys: &mut tys, ask: Ask::new(&world), reads: &mut ReadLog::new_in(alloc),
            added: &mut added.0, deferred: &mut blaze_own::Vec::new_in(alloc),
            scratch: &mut fold::Scratch::new_in(alloc), langs: &mut Langs::new(),
            universe: &mut 0, via: Via::None, env: &[], mode: TypingMode::PostAnalysis, alloc,
            goal: Goal { env: EnvId(0), pred: Pred::Projection { alias, term }, bound: 0 },
        };
        assert_eq!(eq_revealing(&mut cx, term, alias, value), Ok(true));
        Ok(())
    }
}
