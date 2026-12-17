//! Builtin impl candidates of trait goals (solve.md, "Candidates and how they merge", helper 1):
//! `assemble_builtin_impl_candidates` and `assemble_object_bound_candidates` of the reference's
//! solve/assembly/mod.rs (vendor/rustc_next_trait_solver), the `consider_builtin_*` rules of
//! solve/trait_goals.rs, and the callable, sizedness and copy/clone helpers of
//! solve/assembly/structural_traits.rs. Auto traits and well-formedness are in `structural`.
//!
//! Each candidate keeps in its scratch fields what its step needs: `a` is the goal's self type
//! (resolved and normalized, as `TraitGoal::self_ty`), `b` a `Tuple` of the goal's arguments
//! with that self type in place of `args[0]` (`with_replaced_self_ty`), `d` the goal's trait,
//! unless a rule's doc says otherwise. A rule whose answer needs no nested goal and no
//! unification is pushed as `assembly::Rule::Certain` (the reference's `probe_builtin_trait_candidate`
//! entered with `evaluate_added_goals_and_make_canonical_response(Certainty::Yes)`, and
//! `forced_ambiguity`).
//!
//! Not ported (solve.md, "Not ported yet"): coroutines and coroutine closures (`Future`,
//! `Iterator`, `FusedIterator` and `AsyncIterator` for gen blocks, `Coroutine`, the coroutine
//! arms of every rule, `try_stall_coroutine`), `AsyncFn*` and `AsyncFnKindHelper`,
//! `TransmuteFrom`, `BikeshedGuaranteedNoDrop`, `TrivialClone`, `TryAsDyn`, `Field`, and blaze's
//! reflection, error-union and arbitrary-width integer markers (no `Lang` names them); pattern
//! types and unsafe binders (no `TyKind`); the reflection typing mode (no `TypingMode` for it).
//!
//! Deviations, each also said where it is made:
//! - `Unsize` with a target that is still an alias after the frame's normalization of the self
//!   type: the reference normalizes `args[1]` structurally inside its unsize probe and then
//!   matches on it, which can make several candidates; an assembly here cannot evaluate a goal
//!   before it pushes rows, so such a goal is one forced-ambiguity candidate.
//! - `projection_may_match` (upcasting and `predicates_for_object_candidate`): unification in a
//!   probe rolled back, without evaluating the alias pairs it defers; a deferred pair counts as a
//!   possible match, which can answer ambiguity where the reference picks one projection.
//! - `predicates_for_object_candidate` takes the supertrait clauses one level deep (each is a
//!   nested goal proven by its own object candidate, which adds the next level), and skips the
//!   associated types with generics of their own (a trait with one is not dyn compatible unless
//!   the item requires `Self: Sized`, which `generics_require_sized_self` would drop); the check
//!   `generics_require_sized_self` itself is not made: `AssocTy` does not carry where-clauses.

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, Vec};

use crate::assembly::{BuiltinSource, Cand, Cx, Rule as CandRule, Source, Step};
use crate::error::{Limit, Malformed, ParamHead, SolveError, Stop, Unsupported};
use crate::facts::{AdtFlags, Facts, FnSigDef, ImplFlags, ImplPolarity, Portable, TraitDef, TraitFlags};
use crate::fold::{self, Scratch};
use crate::guarded::guard;
use crate::term::{
    AliasKind, Certainty, Children, Def, Flags, GoalSource, Lang, List, Mutbl, Polarity, Pred, Rigid, Safety, Shape, Ty, TyKind,
    UintTy, Var, VarKind, children, CLOSURE_FN, CLOSURE_FN_MUT, CLOSURE_FN_ONCE,
};
use crate::trait_goals::TraitGoal;
use crate::tys::{Relate, Tys};

/// The trait-object rules' planted bugs (tests/plant.rs); outside tests none is ever on.
#[cfg(test)]
pub(crate) use crate::tests::plant::Plant as Planted;

#[cfg(test)]
pub(crate) fn planted(p: Planted) -> bool {
    crate::tests::plant::on(p)
}

/// The trait-object rules' planted bugs: outside tests none is ever on.
#[cfg(not(test))]
#[derive(Clone, Copy)]
pub(crate) enum Planted {
    ObjectSized,
    ObjectAnyAuto,
    ObjectProjIgnoresBinding,
    DynUndecidedAsNo,
}

#[cfg(not(test))]
pub(crate) fn planted(_: Planted) -> bool {
    false
}

/// The most trait refs one supertrait elaboration visits (rule 18).
const MAX_ELABORATED: usize = 4096;

/// The rules of this module's candidates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// `consider_builtin_sizedness_candidates`: `Sized` (`meta: false`) or `MetaSized`.
    Sizedness { meta: bool },
    /// `consider_builtin_copy_clone_candidate`.
    CopyClone,
    /// `consider_builtin_fn_trait_candidates` for this goal kind; `c` is `Tuple([inputs, output])`.
    FnTrait(ClosureKind),
    /// `consider_trait_alias_candidate`.
    TraitAlias,
    /// `probe_and_consider_object_bound_candidate`: `d` is the assumption's trait and `c` a
    /// `Tuple` of its arguments, the object type first.
    Object,
    /// `consider_builtin_unsize_to_dyn_candidate`: `c` is the target `dyn` type.
    UnsizeToDyn,
    /// `consider_builtin_upcast_to_principal`: `c` is the target `dyn` type; `n` is 1 when the
    /// source has the principal `d` with the arguments (after `Self`) in the `Tuple` `b`, else 0.
    UnsizeUpcast,
    /// `consider_builtin_array_unsize`: `c` is the target slice.
    UnsizeArray,
    /// `consider_builtin_struct_unsize`: `c` is the target struct.
    UnsizeStruct,
    /// `consider_builtin_async_fn_trait_candidates` for this goal kind; `c` is
    /// `Tuple([inputs, output])` (async_fn.rs).
    AsyncFnTrait(ClosureKind),
    /// Builtin `From<Src> for Dst` where `Dst` is a structural union and `Src` is a strict
    /// member or strict sub-union of `Dst`; `c` is `Src`.
    FromUnion,
    /// Builtin structural `Debug`, `PartialEq`, `Eq`, or `Hash` for Blaze-edition all-`pub`
    /// structs (`AdtFlags::AUTO_STRUCTURAL_PUB`).
    AutoPubStructural,
}

/// A closure kind (`rustc_type_ir::ClosureKind`), in the order of `extends`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
}

impl ClosureKind {
    /// `ClosureKind::extends`: a closure of kind `self` implements the trait of kind `goal`.
    pub fn extends(self, goal: ClosureKind) -> bool {
        matches!(
            (self, goal),
            (ClosureKind::Fn, _)
                | (ClosureKind::FnMut, ClosureKind::FnMut | ClosureKind::FnOnce)
                | (ClosureKind::FnOnce, ClosureKind::FnOnce)
        )
    }

    /// The kind a closure's kind term holds (`to_opt_closure_kind`).
    fn from_value(v: u64) -> Option<ClosureKind> {
        match v {
            CLOSURE_FN => Some(ClosureKind::Fn),
            CLOSURE_FN_MUT => Some(ClosureKind::FnMut),
            CLOSURE_FN_ONCE => Some(ClosureKind::FnOnce),
            _ => None,
        }
    }
}

// Shared helpers (also used by `structural`).

/// The answer for input no correct arena, world or engine can give a rule (the reference's
/// `panic!("unexpected type")` and `unwrap`s, and a lang item the rule requires that the crates
/// in scope do not define, `require_trait_lang_item`).
#[track_caller]
pub(crate) fn malformed() -> Stop { Stop::Error(SolveError::Malformed(crate::error::bad_pred())) }

/// A builtin candidate of `rule` from `source`.
pub(crate) fn cand(source: BuiltinSource, rule: CandRule) -> Cand {
    Cand::new(Source::Builtin(source), rule)
}

/// A candidate that holds with `c` and no constraints, from `BuiltinImplSource::Misc`
/// (`forced_ambiguity` when `c` is ambiguity).
pub(crate) fn certain(c: Certainty) -> Cand {
    cand(BuiltinSource::Misc, CandRule::Certain(c))
}

/// `t` is an unresolved type (or const) variable.
pub(crate) fn is_ty_var(k: TyKind) -> bool {
    matches!(k, TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Const, .. }))
}

/// The list of a `Tuple` term a candidate keeps in a scratch field.
pub(crate) fn tuple_list<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, t: Ty) -> Result<List, Stop> {
    let TyKind::Tuple(l) = cx.tys.kind(t) else { return Err(malformed()) };
    Ok(l)
}

/// `trait_<args[1..]>` for `args[0]`, positive.
pub(crate) fn trait_pred<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, trait_: Def, args: &[Ty]) -> Result<Pred, Stop> {
    Ok(Pred::Trait { trait_, args: cx.mk_list(args)?, polarity: Polarity::Positive })
}

/// The lang item `l`, which the rule requires (`require_trait_lang_item`).
pub(crate) fn require_lang<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, l: Lang) -> Result<Def, Stop> {
    cx.lang(l)?.ok_or_else(malformed)
}

/// `args` with `self_ty` in place of `args[0]`, as a `Tuple` term to keep in a scratch field.
pub(crate) fn pack_args<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, args: List, self_ty: Ty) -> Result<Ty, Stop> {
    let mut v = cx.list_small(args)?;
    let Some(first) = v.as_mut_slice().first_mut() else { return Err(malformed()) };
    *first = self_ty;
    let l = cx.mk_list(v.as_slice())?;
    cx.mk(TyKind::Tuple(l))
}

/// A candidate row with the scratch fields every rule of a trait goal starts from.
pub(crate) fn seeded(c: Cand, self_ty: Ty, packed: Ty, trait_: Def) -> Cand {
    Cand { a: self_ty, b: packed, d: trait_, ..c }
}

/// Adds `ty: trait_` (no further arguments) for every `ty` of `tys`, as `ImplWhereBound`
/// (`probe_and_evaluate_goal_for_constituent_tys`).
pub(crate) fn add_constituent_goals<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    trait_: Def,
    tys: &[Ty],
) -> Result<(), Stop> {
    for &t in tys {
        let p = trait_pred(cx, trait_, &[t])?;
        cx.add(GoalSource::ImplWhereBound, p)?;
    }
    Ok(())
}

/// The fields of the ADT `d` instantiated with `args` (`all_field_tys(..).iter_instantiated`).
pub(crate) fn adt_fields<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    d: Def,
    args: List,
    out: &mut CapVec<Ty>,
) -> Result<(), Stop> using alloc: Alloc<'_> {
    let adt = cx.adt(d)?;
    cx.scratch.stats.adt_fields += crate::len64(adt.fields.len());
    for (field, &f) in adt.fields.iter().enumerate() {
        let head = ParamHead::Field { adt: d, field: crate::error::row(field)? };
        let t = cx.import_head(head, adt.portable, f, args)?;
        out.push(t);
    }
    Ok(())
}

/// Whether `pairs` all unify, in a probe rolled back after: `projection_may_match` without
/// evaluating the alias pairs unification defers (see the module doc).
fn may_unify<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, pairs: &[(Ty, Ty)]) -> Result<bool, Stop> {
    let snap = cx.tys.snapshot();
    let mut deferred: Vec<(Ty, Ty), Alloc<'_>> = Vec::new_in(cx.alloc);
    let mut ok = true;
    for &(x, y) in pairs {
        match cx.tys.unify(x, y, Relate::Lazy, &mut deferred) {
            Ok(true) => {}
            Ok(false) => {
                ok = false;
                break;
            }
            Err(e) => {
                cx.tys.rollback_to(snap);
                return Err(e.into());
            }
        }
    }
    cx.tys.rollback_to(snap);
    Ok(ok)
}

/// The trait refs `elaborate::supertraits` yields from `def<args>` (`args` with `Self` first):
/// the ref itself first, then its supertrait clauses' trait refs, transitively and deduplicated.
/// Sizedness traits are not elaborated through (PERF(sized-hierarchy) in the reference).
fn elaborate_supertraits<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    def: Def,
    args: List,
    out: &mut CapVec<(Def, List)>,
) -> Result<(), Stop> {
    // Both term arenas intern argument lists. Keep the queue in declaration order and
    // use the complete trait ref for membership (two paths can supply different args).
    let mut seen: Set<(Def, List), FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc: cx.alloc, capacity: None });
    seen.insert((def, args));
    let base = out.len();
    with alloc = cx.alloc { out.push((def, args)) };
    let mut i = base;
    while let Some(&(d, a)) = out.get(i) {
        i += 1;
        let td = cx.trait_def(d)?;
        if matches!(td.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized)) {
            continue;
        }
        for &p in td.supertraits {
            let Pred::Trait { polarity: Polarity::Positive, .. } = p else { continue };
            let Pred::Trait { trait_, args: sa, .. } = cx.import_pred(td.portable, p, a)? else {
                return Err(malformed());
            };
            // The supertraits proper (`explicit_super_clauses_of`, `Self` the self type): an
            // associated type's bound from the header (`Tr: Super<A: B>`) is implied by the
            // trait but names no supertrait.
            let self_ty = cx.arg(a, 0);
            if !on_self(cx, Pred::Trait { trait_, args: sa, polarity: Polarity::Positive }, self_ty) {
                continue;
            }
            if seen.insert((trait_, sa)) {
                if out.len() - base >= MAX_ELABORATED {
                    return Err(Stop::Error(SolveError::Limit(Limit::Table)));
                }
                with alloc = cx.alloc { out.push((trait_, sa)) };
            }
        }
    }
    Ok(())
}

/// Whether the imported supertrait clause `p` is on `self_ty` (a trait, projection or
/// outlives clause whose self type is that term; a clause of another kind has no self type
/// and is kept): a supertrait proper, as the reference's `explicit_super_clauses_of`
/// (`PredicateFilter::SelfOnly`) gives it. A trait's `supertraits` are its implied clauses
/// (`explicit_implied_clauses_of`, `SelfAndAssociatedTypeBounds`: also `<Self as Super>::A: B`
/// from `Tr: Super<A: B>`), which the param env elaborates whole (eval.rs `env_once`).
fn on_self<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, p: Pred, self_ty: Ty) -> bool {
    let args = match p {
        Pred::Trait { args, .. } | Pred::HostEffect { args, .. } => args,
        Pred::ForFields { container, .. } => return container == self_ty,
        Pred::Projection { alias, .. } => {
            let TyKind::Alias(_, _, _, al) = cx.kind(alias) else { return false };
            al
        }
        Pred::TypeOutlives { ty, .. } => return ty == self_ty,
        Pred::NormalizesTo { .. } | Pred::RegionOutlives { .. } | Pred::WellFormed(_)
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
        | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ConstArgHasType { .. }
        | Pred::Eq { .. } => return true,
    };
    args.len != 0 && cx.arg(args, 0) == self_ty
}

/// The principal (`ExTrait`) of a `dyn` type's predicate list: its trait and its arguments
/// after `Self` (`principal`).
fn principal<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, preds: List) -> Option<(Def, List)> {
    if preds.len == 0 {
        return None;
    }
    let TyKind::ExTrait(d, l) = cx.tys.kind(cx.arg(preds, 0)) else { return None };
    Some((d, l))
}

/// Align a trait or projection query (Self first) with its object witness.
/// Type-only queries inherit the witness's complete lifetime prefix. An explicit
/// query must relate every slot, even when only some lifetimes are mentioned.
pub(crate) fn object_args_start<T: Tys>(tys: &T, query: List, witness: List, start: u32) -> Option<u32> {
    let count = query.len.checked_sub(1)?;
    let offset = witness.len.checked_sub(count)?;
    if offset == start {
        return Some(start);
    }
    let region = |l, i| crate::term::is_region(tys.kind(tys.list_get(l, i)));
    if offset < start || (1..query.len).any(|i| region(query, i))
        || !(start..offset).all(|i| region(witness, i))
        || (offset < witness.len && region(witness, offset))
    {
        return None;
    }
    Some(offset)
}

/// `[self_ty, rest..]`.
fn with_self<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, self_ty: Ty, rest: List) -> Result<List, Stop> {
    let mut v = guard(CapVec::new(), cx.alloc);
    with alloc = cx.alloc { v.0.push(self_ty) };
    for i in 0..rest.len {
        with alloc = cx.alloc { v.0.push(cx.arg(rest, i)) };
    }
    cx.mk_list(&v.0)
}

/// The principal trait `d` is dyn compatible (`trait_is_dyn_compatible`). A trait whose verdict
/// the world could not reach (`TraitFlags::DYN_UNDECIDED`) is neither: the goal stops with
/// `Unsupported::DynUndecided` naming it (rule 3). Before, the missing verdict read as "not
/// compatible" and removed every object candidate, so `dyn Future<Output = T> + Send: Send`
/// (listed auto trait) and `dyn Transport: Send` (an auto supertrait) answered No: tempo's
/// false "cannot be sent between threads safely" findings (2026-11-18), whose `Future` and
/// `Stream` verdicts were gaps (the run's "the dyn compatibility of
/// `core::future::future::Future` is not decided" notes).
pub(crate) fn dyn_compatible<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, d: Def) -> Result<bool, Stop> {
    let flags = cx.trait_def(d)?.flags;
    if flags.has(TraitFlags::DYN_UNDECIDED) && !planted(Planted::DynUndecidedAsNo) {
        return Err(Stop::Error(SolveError::Unsupported(Unsupported::DynUndecided(d))));
    }
    Ok(flags.has(TraitFlags::DYN_COMPATIBLE))
}

pub(crate) fn non_type(k: TyKind) -> bool {
    crate::term::is_region(k) || crate::term::is_const(k)
        || matches!(k, TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_))
}

// Assembly.

/// `assemble_builtin_impl_candidates` (solve/assembly/mod.rs): the goal's builtin candidates by
/// the self type (an error), the trait's flags (auto, alias) and its lang item, then the
/// structural unsize candidates of `Unsize`.
pub fn assemble<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    def: TraitDef<'_>,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    let self_ty = cx.resolve(g.self_ty);
    let k = cx.tys.kind(self_ty);
    // The unary builtins below do not relate a complete trait ref to an impl header.
    // Check their domain before any unconditional candidate (including error recovery).
    // Items with erased lifetime arguments, e.g. TryAsDyn, have no such fixed arity.
    if matches!(def.lang, Some(
        Lang::Sized | Lang::MetaSized | Lang::PointeeSized | Lang::Copy | Lang::Clone
        | Lang::Send | Lang::Sync | Lang::Unpin | Lang::Tuple | Lang::FnPtrTrait
        | Lang::Pointee | Lang::DiscriminantKind | Lang::Destruct | Lang::Future
        | Lang::Enum | Lang::UnitEnum | Lang::Eq | Lang::Hash | Lang::Debug
    )) && g.args.len != 1 {
        return Err(malformed());
    }
    if non_type(k) {
        return Err(malformed());
    }
    let positive = g.polarity == Polarity::Positive;
    if matches!(k, TyKind::Error) {
        // `consider_error_guaranteed_candidate`.
        cx.push_candidate(out, certain(Certainty::Yes))?;
    } else if def.flags.has(TraitFlags::AUTO) {
        crate::structural::assemble_auto(cx, g, def, out)?;
    } else if def.flags.has(TraitFlags::ALIAS) {
        // `consider_trait_alias_candidate`.
        if positive {
            let packed = pack_args(cx, g.args, self_ty)?;
            cx.push_candidate(out, seeded(cand(BuiltinSource::Misc, CandRule::Builtin(Rule::TraitAlias)), self_ty, packed, g.trait_))?;
        }
    } else {
        match def.lang {
            Some(Lang::Sized) => assemble_sizedness(cx, g, self_ty, false, out)?,
            Some(Lang::MetaSized) => assemble_sizedness(cx, g, self_ty, true, out)?,
            // `PointeeSized` is the bound every type meets (RFC 3729, the sized hierarchy: the
            // absence of any sizedness bound). rustc strips it while lowering and calls the goal
            // unreachable; here it holds wherever it reaches the solver, so no front end and no
            // importer (an impl's where-clauses, a callee's predicates, an ADT's) must strip it:
            // core writes `impl<T: PointeeSized> Clone for &T`.
            Some(Lang::PointeeSized) => {
                if positive {
                    cx.push_candidate(out, certain(Certainty::Yes))?;
                }
            }
            Some(Lang::Copy | Lang::Clone) => {
                // `consider_builtin_copy_clone_candidate`.
                if positive {
                    let packed = pack_args(cx, g.args, self_ty)?;
                    cx.push_candidate(out, seeded(
                        cand(BuiltinSource::Misc, CandRule::Builtin(Rule::CopyClone)),
                        self_ty,
                        packed,
                        g.trait_,
                    ))?;
                }
            }
            Some(Lang::Fn) => assemble_fn_trait(cx, g, self_ty, ClosureKind::Fn, out)?,
            Some(Lang::FnMut) => assemble_fn_trait(cx, g, self_ty, ClosureKind::FnMut, out)?,
            Some(Lang::FnOnce) => assemble_fn_trait(cx, g, self_ty, ClosureKind::FnOnce, out)?,
            Some(Lang::FnPtrTrait) => assemble_fn_ptr_trait(cx, g, k, out)?,
            Some(l @ (Lang::AsyncFn | Lang::AsyncFnMut | Lang::AsyncFnOnce)) => {
                if let Some(kind) = crate::async_fn::goal_kind(l) {
                    crate::async_fn::assemble_async_fn_trait(cx, g, self_ty, kind, out)?;
                }
            }
            // `consider_builtin_future_candidate`: an async coroutine implements `Future`
            // (its `Output` by `normalize_future_output`).
            Some(Lang::Future) => {
                if positive && matches!(k, TyKind::Coroutine(..)) {
                    cx.push_candidate(out, certain(Certainty::Yes))?;
                }
            }
            Some(Lang::Tuple) => {
                // `consider_builtin_tuple_candidate`.
                if positive && matches!(k, TyKind::Tuple(_)) {
                    cx.push_candidate(out, certain(Certainty::Yes))?;
                }
            }
            Some(lang @ (Lang::Enum | Lang::UnitEnum)) => {
                if let (true, TyKind::Adt(ad, _)) = (positive, k) {
                    let flag = if lang == Lang::Enum { AdtFlags::ENUM } else { AdtFlags::UNIT_ENUM };
                    if cx.adt(ad)?.flags.has(flag) {
                        cx.push_candidate(out, certain(Certainty::Yes))?;
                    }
                }
            }
            // `consider_builtin_pointee_candidate`, `consider_builtin_discriminant_kind_candidate`,
            // `consider_builtin_destruct_candidate` (every type, in a non-const environment).
            Some(Lang::Pointee | Lang::DiscriminantKind | Lang::Destruct) => {
                if positive {
                    cx.push_candidate(out, certain(Certainty::Yes))?;
                }
            }
            Some(Lang::From) => assemble_from(cx, g, self_ty, out)?,
            Some(Lang::TryAsDyn) => assemble_try_as_dyn(cx, g, self_ty, out)?,
            Some(Lang::PartialEq | Lang::Eq | Lang::Hash | Lang::Debug) => {
                if positive && matches!(k, TyKind::Adt(..)) {
                    let packed = pack_args(cx, g.args, self_ty)?;
                    cx.push_candidate(out, seeded(
                        cand(BuiltinSource::Misc, CandRule::Builtin(Rule::AutoPubStructural)),
                        self_ty,
                        packed,
                        g.trait_,
                    ))?;
                }
            }
            None | Some(Lang::Send | Lang::Sync | Lang::Unpin | Lang::FnOnceOutput
                | Lang::Metadata | Lang::DynMetadata | Lang::Discriminant | Lang::Drop
                | Lang::Unsize | Lang::CoerceUnsized | Lang::DispatchFromDyn | Lang::PhantomData
                | Lang::OwnedBox | Lang::ManuallyDrop | Lang::FutureOutput | Lang::AsyncFnOnceOutput
                | Lang::CallOnceFuture | Lang::CallRefFuture) => {}
        }
    }
    if def.lang == Some(Lang::Unsize) {
        assemble_unsize(cx, g, self_ty, out)?;
    }
    Ok(())
}

/// `TryAsDynCompatible<'a>` (`#[lang = "try_as_dyn"]`, library/core/src/any.rs):
/// automatically implemented for every `dyn Trait + 'a` without associated type bounds whose
/// principal trait is dyn-compatible.
fn assemble_try_as_dyn<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    self_ty: Ty,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive {
        return Ok(());
    }
    let TyKind::Dynamic(preds, object_region) = cx.kind(self_ty) else {
        return Ok(());
    };
    // The erased form has only Self. With an explicit region the marker is
    // invariant in the object's own lifetime (see blaze-borrow's relate).
    let mut certainty = Certainty::Yes;
    if g.args.len != 1 {
        if g.args.len != 2 {
            return Err(malformed());
        }
        let requested = cx.resolve(cx.arg(g.args, 1));
        let actual = cx.resolve(object_region);
        let (a, b) = (cx.kind(requested), cx.kind(actual));
        if !crate::term::is_region(a) || !crate::term::is_region(b) {
            return Err(malformed());
        }
        if requested != actual && !matches!(a, TyKind::ReErased) && !matches!(b, TyKind::ReErased) {
            if !may_unify(cx, &[(requested, actual)])? {
                return Ok(());
            }
            // A rolled-back probe cannot establish a binding for a Certain candidate.
            if matches!(a, TyKind::Infer(_)) || matches!(b, TyKind::Infer(_)) {
                certainty = Certainty::Ambiguous;
            }
        }
    }
    for i in 0..preds.len {
        let p = cx.arg(preds, i);
        if let TyKind::ExTrait(d, _) = cx.kind(p) {
            if !dyn_compatible(cx, d)? {
                return Ok(());
            }
        } else if !matches!(cx.kind(p), TyKind::ExAuto(_)) {
            return Ok(());
        }
    }
    cx.push_candidate(out, certain(certainty))?;
    Ok(())
}

/// `consider_builtin_sizedness_candidates` (trait_goals.rs): one `Trivial` candidate whose step
/// takes the constituent types.
fn assemble_sizedness<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    self_ty: Ty,
    meta: bool,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive {
        return Ok(());
    }
    let packed = pack_args(cx, g.args, self_ty)?;
    cx.push_candidate(out, seeded(cand(BuiltinSource::Trivial, CandRule::Builtin(Rule::Sizedness { meta })), self_ty, packed, g.trait_))?;
    Ok(())
}

/// `consider_builtin_fn_ptr_trait_candidate` (trait_goals.rs): `impl FnPtr for fn(..)`, and
/// `impl !FnPtr for T` where `T` is rigid and not a fn pointer (`is_known_rigid`).
fn assemble_fn_ptr_trait<T: Tys, F: Facts>(
    cx: &Cx<'_, '_, T, F>, g: TraitGoal, k: TyKind, out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    let is_fn_ptr = matches!(k, TyKind::FnPtr(..));
    let holds = match g.polarity {
        Polarity::Positive => is_fn_ptr,
        Polarity::Negative => !is_fn_ptr && is_known_rigid(k),
    };
    if holds {
        cx.push_candidate(out, certain(Certainty::Yes))?;
    }
    Ok(())
}

/// `TyKind::is_known_rigid` (rustc_type_ir).
fn is_known_rigid(k: TyKind) -> bool {
    matches!(
        k,
        TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Adt(..)
            | TyKind::Foreign(_)
            | TyKind::Str
            | TyKind::Array(..)
            | TyKind::Slice(_)
            | TyKind::Pat(..)
            | TyKind::RawPtr(..)
            | TyKind::Ref(..)
            | TyKind::OutRef(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(..)
            | TyKind::Dynamic(..)
            | TyKind::Closure(..)
            | TyKind::Coroutine(..)
            | TyKind::Never
            | TyKind::Tuple(_)
            | TyKind::Record(..)
            | TyKind::Union(_)
    )
}

/// What `extract_tupled_inputs_and_output_from_callable` answers.
pub(crate) enum Callable {
    /// `Err(NoSolution)`.
    No,
    /// `Ok(None)`: the closure's kind is not known yet.
    Ambiguous,
    /// The tupled inputs and the output.
    Sig(Ty, Ty),
}

/// `extract_tupled_inputs_and_output_from_callable` (structural_traits.rs), for fn items, fn
/// pointers and closures.
///
/// A closure's signature (the second-to-last of its args) is the reference's "rust-call" form:
/// its one input is the tuple of the closure's arguments (`sig.inputs().get(0)`).
pub(crate) fn callable<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, self_ty: Ty, goal_kind: ClosureKind) -> Result<Callable, Stop> {
    match cx.kind(self_ty) {
        TyKind::FnDef(d, args) => {
            let sig: FnSigDef<'_> = cx.fn_sig(d)?;
            // `is_fn_trait_compatible` (a safe fn of the Rust ABI) and `has_target_features`.
            if sig.flags & (FnSigDef::UNSAFE | FnSigDef::TARGET_FEATURE | FnSigDef::NOT_FN_ABI) != 0 {
                return Ok(Callable::No);
            }
            let io = cx.import_list(sig.portable, sig.inputs_output, args)?;
            let io = open_assumption(cx, io, Some(self_ty))?;
            split_sig(cx, io)
        }
        // `FnSig::is_fn_trait_compatible`: "!self.c_variadic() && self.safety().is_safe() &&
        // self.abi() == ExternAbi::Rust" in the pinned nightly's rustc_type_ir: only a safe,
        // non-variadic fn pointer of the Rust ABI; `extern "C" fn(u8) -> u8` is not `Fn(u8)`.
        TyKind::FnPtr(_, h) if h.c_variadic => Ok(Callable::No),
        TyKind::FnPtr(io, h) => {
            if h.safety == Safety::Safe && h.abi == crate::term::Abi::Rust {
                let io = open_assumption(cx, io, Some(self_ty))?;
                split_sig(cx, io)
            } else {
                Ok(Callable::No)
            }
        }
        TyKind::Closure(_, args) => {
            if args.len < 3 {
                return Err(malformed());
            }
            let kind = cx.arg(args, args.len - 3);
            if let TyKind::ConstValue(_, v) = cx.kind(kind) {
                let Ok(value) = u64::try_from(v) else { return Err(malformed()) };
                let ck = ClosureKind::from_value(value).ok_or_else(malformed)?;
                if !ck.extends(goal_kind) {
                    return Ok(Callable::No);
                }
            } else if matches!(cx.kind(kind), TyKind::Infer(Var { kind: VarKind::Const, .. })) {
                if goal_kind != ClosureKind::FnOnce {
                    return Ok(Callable::Ambiguous);
                }
            } else {
                return Err(malformed());
            }
            let sig = cx.arg(args, args.len - 2);
            let TyKind::FnPtr(io, header) = cx.kind(sig) else { return Err(malformed()) };
            // A closure signature has exactly one tupled input. Never discard extra
            // arguments or let a non-tuple witness satisfy FnOnce<Args: Tuple>.
            if io.len != 2 || header.c_variadic || header.safety != Safety::Safe
                || !matches!(header.abi, crate::term::Abi::Rust | crate::term::Abi::RustCall)
            {
                return Ok(Callable::No);
            }
            let io = open_assumption(cx, io, Some(sig))?;
            let inputs = cx.arg(io, 0);
            if is_ty_var(cx.kind(inputs)) {
                return Ok(Callable::Ambiguous);
            }
            if !matches!(cx.kind(inputs), TyKind::Tuple(_)) {
                return Ok(Callable::No);
            }
            Ok(Callable::Sig(inputs, cx.arg(io, 1)))
        }
        TyKind::Bound(..) | TyKind::Canonical(_) => Err(malformed()),
        TyKind::Infer(Var { kind: VarKind::Ty, .. }) => Ok(Callable::Ambiguous),
        TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float | VarKind::Const | VarKind::Region, .. })
        | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
        | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
        | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
        | TyKind::Coroutine(..) | TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(_)
        | TyKind::Placeholder(..) | TyKind::Error | TyKind::ReStatic | TyKind::ReParam(_)
        | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..) | TyKind::ConstValue(..)
        | TyKind::ConstParam(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => Ok(Callable::No),
    }
}

/// Function items and existential predicates have no explicit slot count.
/// Count uses across all operands before opening their shared binder.
pub(crate) fn operand_width<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>, args: List, term: Option<Ty>,
) -> Result<u32, Stop> {
    let mut width = match term {
        Some(t) => fold::bound_width(cx.tys, cx.scratch, t)?,
        None => 0,
    };
    for i in 0..args.len {
        let t = cx.arg(args, i);
        width = width.max(fold::bound_width(cx.tys, cx.scratch, t)?);
    }
    Ok(width)
}

/// Even a nullary signature needs a type as its output. Check operand sorts
/// before opening bound slots or skipping leaves during well-formedness.
pub(crate) fn signature_width<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>, sig: Ty, io: List,
) -> Result<u32, Stop> {
    if io.len == 0 {
        return Err(malformed());
    }
    let mut width = 0;
    for i in 0..io.len {
        let t = cx.arg(io, i);
        if non_type(cx.kind(t)) {
            return Err(malformed());
        }
        width = width.max(fold::bound_width(cx.tys, cx.scratch, t)?);
    }
    if matches!(cx.kind(sig), TyKind::FnPtr(..)) && width > u32::from(cx.tys.fn_binder(cx.resolve(sig)).bound_vars) {
        return Err(malformed());
    }
    Ok(width)
}

/// Instantiate an assumption once, sharing each late-bound slot across all operands.
/// Existential arguments can include lifetimes and consts and have no signature.
pub(crate) fn open_assumption<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>, io: List, signature: Option<Ty>,
) -> Result<List, Stop> {
    let width = match signature {
        Some(sig) => signature_width(cx, sig, io)?,
        None => operand_width(cx, io, None)?,
    };
    if width == 0 {
        return Ok(io);
    }
    let with = cx.fresh_args(width)?;
    cx.map_list(io, &mut |cx, t| cx.instantiate_bound(t, with))
}

/// A signature's inputs (tupled) and output.
fn split_sig<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, io: List) -> Result<Callable, Stop> {
    let output = io.len.checked_sub(1).ok_or_else(malformed)?;
    let inputs = cx.mk_list(cx.list_range_small(io, 0, output)?.as_slice())?;
    let tupled = cx.mk(TyKind::Tuple(inputs))?;
    Ok(Callable::Sig(tupled, cx.arg(io, output)))
}

/// `consider_builtin_fn_trait_candidates` (trait_goals.rs): a callable type implements
/// `Fn*<Inputs>` of a kind it extends, if its output is `Sized`; an unknown closure kind is a
/// forced ambiguity unless the goal is `FnOnce`.
fn assemble_fn_trait<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    self_ty: Ty,
    goal_kind: ClosureKind,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive {
        return Ok(());
    }
    match callable(cx, self_ty, goal_kind)? {
        Callable::No => {}
        Callable::Ambiguous => cx.push_candidate(out, certain(Certainty::Ambiguous))?,
        Callable::Sig(inputs, output) => {
            let packed = pack_args(cx, g.args, self_ty)?;
            let io = cx.mk_list(&[inputs, output])?;
            let c = cx.mk(TyKind::Tuple(io))?;
            let row = seeded(cand(BuiltinSource::Misc, CandRule::Builtin(Rule::FnTrait(goal_kind))), self_ty, packed, g.trait_);
            cx.push_candidate(out, Cand { c, ..row })?;
        }
    }
    Ok(())
}

/// `consider_structural_builtin_unsize_candidates` (trait_goals.rs): by the source and target
/// shapes, trait upcasting, unsizing to `dyn`, array to slice and struct tail unsizing.
fn assemble_unsize<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    self_ty: Ty,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive {
        return Ok(());
    }
    if g.args.len != 2 {
        return Err(malformed());
    }
    let b_ty = cx.resolve(cx.arg(g.args, 1));
    let (ka, kb) = (cx.tys.kind(self_ty), cx.tys.kind(b_ty));
    let packed = pack_args(cx, g.args, self_ty)?;
    let row = |rule: Rule, source: BuiltinSource| Cand { c: b_ty, ..seeded(cand(source, CandRule::Builtin(rule)), self_ty, packed, g.trait_) };
    if is_ty_var(ka) || is_ty_var(kb) || matches!(kb, TyKind::Alias(Rigid::No, ..)) {
        cx.push_candidate(out, certain(Certainty::Ambiguous))?;
    } else if let (TyKind::Dynamic(a_preds, _), TyKind::Dynamic(b_preds, _)) = (ka, kb) {
        // `consider_builtin_dyn_upcast_candidates`.
        let a_principal = principal(cx, a_preds);
        let b_principal = principal(cx, b_preds);
        if let Some((d, _)) = a_principal {
            if !dyn_compatible(cx, d)? {
                return Ok(());
            }
        }
        let same = a_principal.map(|p| p.0) == b_principal.map(|p| p.0) || b_principal.is_none();
        // Auto bounds do not depend on which instantiation of the target principal
        // succeeds. Discharge them once here, sharing the BFS with principal selection.
        let mut autos: Set<Def, FixedState, Alloc<'_>> =
            Set::new(SetOpts { hasher: FixedState, alloc: cx.alloc, capacity: None });
        for i in 0..a_preds.len {
            if let TyKind::ExAuto(d) = cx.tys.kind(cx.arg(a_preds, i)) {
                autos.insert(d);
            }
        }
        let mut supers = guard(CapVec::new(), cx.alloc);
        let needs_auto = (0..b_preds.len).any(|i| {
            matches!(cx.tys.kind(cx.arg(b_preds, i)), TyKind::ExAuto(d) if !autos.contains(&d))
        });
        if !same || needs_auto {
            let Some((ad, al)) = a_principal else { return Ok(()) };
            let args = with_self(cx, self_ty, al)?;
            elaborate_supertraits(cx, ad, args, &mut supers.0)?;
        }
        if needs_auto {
            for &(d, _) in supers.0.iter() {
                if cx.trait_def(d)?.flags.has(TraitFlags::AUTO) {
                    autos.insert(d);
                }
            }
            for i in 0..b_preds.len {
                if matches!(cx.tys.kind(cx.arg(b_preds, i)), TyKind::ExAuto(d) if !autos.contains(&d)) {
                    return Ok(());
                }
            }
        }
        if same {
            let (d, n, rest) = match a_principal {
                Some((d, l)) => (d, 1, l),
                None => (Def(0), 0, List::EMPTY),
            };
            let b = cx.mk(TyKind::Tuple(rest))?;
            cx.push_candidate(out, Cand { b, d, n, ..row(Rule::UnsizeUpcast, BuiltinSource::Misc) })?;
        } else if let Some((target, _)) = b_principal {
            for &(d, l) in supers.0.iter().skip(1) {
                if d != target {
                    continue;
                }
                if !dyn_compatible(cx, target)? {
                    return Ok(());
                }
                // `ExistentialTraitRef::erase_self_ty`.
                let rest = cx.mk_list(cx.list_range_small(l, 1, l.len)?.as_slice())?;
                let b = cx.mk(TyKind::Tuple(rest))?;
                cx.push_candidate(out, Cand { b, d, n: 1, ..row(Rule::UnsizeUpcast, BuiltinSource::TraitUpcasting) })?;
            }
        }
    } else if let TyKind::Dynamic(b_preds, _) = kb {
        if let Some((d, _)) = principal(cx, b_preds) {
            if !dyn_compatible(cx, d)? {
                return Ok(());
            }
        }
        cx.push_candidate(out, row(Rule::UnsizeToDyn, BuiltinSource::Misc))?;
    } else if matches!((ka, kb), (TyKind::Array(..), TyKind::Slice(_))) {
        cx.push_candidate(out, row(Rule::UnsizeArray, BuiltinSource::Misc))?;
    } else if let (TyKind::Adt(ad, _), TyKind::Adt(bd, _)) = (ka, kb) {
        if ad == bd && cx.adt(ad)?.flags.has(AdtFlags::STRUCT) {
            cx.push_candidate(out, row(Rule::UnsizeStruct, BuiltinSource::Misc))?;
        }
    }
    Ok(())
}

/// `assemble_object_bound_candidates` (solve/assembly/mod.rs): for a `dyn` self type, one
/// candidate per auto-trait bound of the goal's trait, and one per trait ref of the principal's
/// elaborated supertraits (the principal first, `BuiltinImplSource::Object`) of the goal's trait
/// (`fast_reject_assumption`). Projection bounds are not trait clauses: they never match a trait
/// goal. Nothing for a sizedness trait, or a principal that is not dyn compatible.
pub fn assemble_object<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    def: TraitDef<'_>,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if matches!(def.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized)) {
        return Ok(());
    }
    if g.polarity != Polarity::Positive {
        // `fast_reject_assumption`: every object assumption is positive.
        return Ok(());
    }
    let self_ty = cx.resolve(g.self_ty);
    let TyKind::Dynamic(preds, _) = cx.tys.kind(self_ty) else { return Ok(()) };
    let p = principal(cx, preds);
    if let Some((d, _)) = p {
        if !dyn_compatible(cx, d)? {
            return Ok(());
        }
    }
    let packed = pack_args(cx, g.args, self_ty)?;
    for i in 0..preds.len {
        if let TyKind::ExAuto(d) = cx.tys.kind(cx.arg(preds, i)) {
            if d != g.trait_ && !planted(Planted::ObjectAnyAuto) {
                continue;
            }
            let l = cx.mk_list(&[self_ty])?;
            let c = cx.mk(TyKind::Tuple(l))?;
            let row = seeded(cand(BuiltinSource::Misc, CandRule::Builtin(Rule::Object)), self_ty, packed, g.trait_);
            cx.push_candidate(out, Cand { c, d, ..row })?;
        }
    }
    if let Some((pd, pl)) = p {
        let pl = open_assumption(cx, pl, None)?;
        let args = with_self(cx, self_ty, pl)?;
        let mut supers = guard(CapVec::new(), cx.alloc);
        elaborate_supertraits(cx, pd, args, &mut supers.0)?;
        for &(d, l) in supers.0.iter() {
            if d != g.trait_ {
                continue;
            }
            let c = cx.mk(TyKind::Tuple(l))?;
            let row = seeded(cand(BuiltinSource::Object, CandRule::Builtin(Rule::Object)), self_ty, packed, g.trait_);
            cx.push_candidate(out, Cand { c, d, ..row })?;
        }
    }
    Ok(())
}

// Steps.

/// Runs `rule`'s stage `stage` for `cand` in its probe. Every rule here has one stage.
pub fn step<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    if stage != 0 {
        return Err(malformed());
    }
    match rule {
        Rule::Sizedness { meta } => step_sizedness(cx, cand, meta),
        Rule::CopyClone => step_copy_clone(cx, cand),
        Rule::FnTrait(_) => step_fn_trait(cx, cand),
        Rule::TraitAlias => step_trait_alias(cx, cand),
        Rule::Object => step_object(cx, cand),
        Rule::UnsizeToDyn => step_unsize_to_dyn(cx, cand),
        Rule::UnsizeUpcast => step_upcast(cx, cand),
        Rule::UnsizeArray => step_array_unsize(cx, cand),
        Rule::UnsizeStruct => step_struct_unsize(cx, cand),
        Rule::AsyncFnTrait(_) => crate::async_fn::step_async_fn_trait(cx, cand),
        Rule::FromUnion => step_from_union(cx, cand),
        Rule::AutoPubStructural => step_auto_pub_structural(cx, cand),
    }
}

/// Builtin `From<Src> for Dst` where `Dst` is a structural union and `Src` is a strict member or
/// strict sub-union of `Dst`. Does not fire when `Src` has the same arity as `Dst` (or larger) so
/// `impl<T> From<T> for T` stays unambiguous for `Dst == Src`.
fn assemble_from<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    self_ty: Ty,
    out: &mut CapVec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive || g.args.len != 2 {
        return Ok(());
    }
    let TyKind::Union(dst_l) = cx.tys.kind(self_ty) else {
        return Ok(());
    };
    let src_ty = cx.resolve(cx.arg(g.args, 1));
    let k = cx.tys.kind(src_ty);
    if is_ty_var(k) || matches!(k, TyKind::Alias(Rigid::No, ..)) {
        cx.push_candidate(out, certain(Certainty::Ambiguous))?;
        return Ok(());
    }
    if dst_l.len == 0 || matches!(k, TyKind::Union(l) if l.len == 0 || l.len >= dst_l.len) {
        return Ok(());
    }
    let packed = pack_args(cx, g.args, self_ty)?;
    cx.push_candidate(out, Cand {
        c: src_ty,
        ..seeded(cand(BuiltinSource::Misc, CandRule::Builtin(Rule::FromUnion)), self_ty, packed, g.trait_)
    })?;
    Ok(())
}

/// Preserve probe order within each key. The table owns the single allocation
/// grant for all buckets, including a partially built index on early return.
pub(crate) struct ProbeBuckets<'a, K, T> {
    table: Map<K, CapVec<T>, FixedState, Alloc<'a>>,
}

impl<'a, K: Eq + core::hash::Hash, T> ProbeBuckets<'a, K, T> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { table: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }) }
    }

    fn push(&mut self, key: K, value: T) {
        let alloc = *self.table.allocator();
        let bucket = self.table.entry(key).or_insert_with(CapVec::new);
        with alloc = alloc { bucket.push(value) };
    }

    fn get(&self, key: &K) -> Option<&[T]> {
        self.table.get(key).map(|bucket| bucket.as_slice())
    }
}

impl<K, T> Drop for ProbeBuckets<'_, K, T> {
    fn drop(&mut self) {
        let alloc = *self.table.allocator();
        for (_, bucket) in self.table.drain() {
            bucket.drop_with(alloc);
        }
    }
}

/// Different rigid heads cannot unify. A flexible target would have to be considered
/// in every bucket, so leave those unions on the general probe path.
fn union_heads<'a, T: Tys>(
    tys: &T,
    dst: &[Ty],
    alloc: Alloc<'a>,
) -> Option<ProbeBuckets<'a, Shape, Ty>> {
    let mut heads = ProbeBuckets::new_in(alloc);
    for &member in dst {
        let kind = tys.kind(tys.shallow_resolve(member));
        if !is_known_rigid(kind) {
            return None;
        }
        let shape = crate::term::shape_of_kind(kind)?;
        heads.push(shape, member);
    }
    Some(heads)
}

/// Verifies that every member of `cand.c` (or `cand.c` itself if non-union) unifies with a unique
/// member of `cand.a = TyKind::Union(dst_l)`.
fn step_from_union<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let TyKind::Union(dst_l) = cx.kind(cand.a) else {
        return Ok(Step::No);
    };
    let src_ty = cx.resolve(cand.c);
    let dst = cx.list_small(dst_l)?;
    let members;
    let src = if let TyKind::Union(l) = cx.kind(src_ty) {
        if l.len == 0 || l.len >= dst_l.len {
            return Ok(Step::No);
        }
        members = cx.list_small(l)?;
        members.as_slice()
    } else {
        core::slice::from_ref(&src_ty)
    };
    let heads = if src.len() > 1 { union_heads(cx.tys, dst.as_slice(), cx.alloc) } else { None };
    for &sm in src {
        let mut candidates = dst.as_slice();
        if let Some(index) = &heads {
            let kind = cx.kind(sm);
            if is_known_rigid(kind) {
                let shape = crate::term::shape_of_kind(kind).ok_or_else(malformed)?;
                let Some(bucket) = index.get(&shape) else { return Ok(Step::No) };
                candidates = bucket;
            }
        }
        let mut found = None;
        for &dm in candidates {
            if may_unify(cx, &[(sm, dm)])? {
                if found.is_some() {
                    return Ok(Step::Done(Certainty::Ambiguous));
                }
                found = Some(dm);
            }
        }
        let Some(dm) = found else { return Ok(Step::No) };
        if !cx.eq(sm, dm)? {
            return Ok(Step::No);
        }
    }
    Ok(Step::Done(Certainty::Yes))
}

/// `instantiate_constituent_tys_for_sizedness_trait` (structural_traits.rs), then
/// `probe_and_evaluate_goal_for_constituent_tys`.
fn step_sizedness<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand, meta: bool) -> Result<Step, Stop> {
    let k = cx.kind(cand.a);
    if matches!(k, TyKind::Dynamic(..)) && planted(Planted::ObjectSized) {
        return Ok(Step::Done(Certainty::Yes));
    }
    let one = match k {
        // impl {Meta,}Sized for numbers, bool, char, fn items and pointers, raw pointers,
        // references, arrays, closures, `!` and errors.
        TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
        | TyKind::Uint(_)
        | TyKind::Int(_)
        | TyKind::Bool
        | TyKind::Float(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::RawPtr(..)
        | TyKind::Char
        | TyKind::Ref(..)
        | TyKind::OutRef(..)
        | TyKind::Array(..)
        | TyKind::Closure(..)
        | TyKind::Coroutine(..)
        | TyKind::Never
        // A pattern type's base is an integer, `char` or a thin pointer: always sized.
        | TyKind::Pat(..)
        | TyKind::Error => None,
        // impl MetaSized for str, [T], dyn Trait.
        TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(..) => {
            if meta {
                None
            } else {
                return Ok(Step::No);
            }
        }
        // impl {} for extern types; aliases, params and placeholders only by where-bounds.
        TyKind::Foreign(_) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::Placeholder(..) => return Ok(Step::No),
        // impl {Meta,}Sized for (T1, .., Tn) where Tn: {Meta,}Sized.
        TyKind::Tuple(l) => {
            if l.len == 0 {
                None
            } else {
                Some(cx.arg(l, l.len - 1))
            }
        }
        // impl {Meta,}Sized for Record / Union where every field/member: {Meta,}Sized.
        TyKind::Record(_, _, l) | TyKind::Union(l) => {
            let elems = cx.list_small(l)?;
            add_constituent_goals(cx, cand.d, elems.as_slice())?;
            return Ok(Step::Done(Certainty::Yes));
        }
        // impl {Meta,}Sized for Adt<..> where its tail field: {Meta,}Sized (the reference's
        // `sizedness_constraint` is the deepest such tail; its nested goal reaches it).
        // Check `adt_always_sized` first so ADTs syntactically guaranteed `Sized` (enums, unions,
        // empty structs, or structs with array/ref/ptr/fn-ptr/!/() tails) avoid forcing field
        // lowering when `Sized` is checked while evaluating a const inside the ADT's own fields.
        TyKind::Adt(d, args) => {
            if cx.adt_always_sized(d)? {
                None
            } else {
                let adt = cx.adt(d)?;
                match adt.sized_tail {
                    Some(t) => Some(cx.import_head(ParamHead::SizedTail { adt: d }, adt.portable, t, args)?),
                    None => None,
                }
            }
        }
        TyKind::Infer(Var { kind: VarKind::Ty, .. }) => return Ok(Step::Done(Certainty::Ambiguous)),
        TyKind::Infer(Var { kind: VarKind::Region | VarKind::Const, .. })
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) | TyKind::Canonical(_) | TyKind::Bound(..) => return Err(malformed()),
    };
    if let Some(t) = one {
        add_constituent_goals(cx, cand.d, &[t])?;
    }
    Ok(Step::Done(Certainty::Yes))
}

/// `instantiate_constituent_tys_for_copy_clone_trait` (structural_traits.rs), then
/// `probe_and_evaluate_goal_for_constituent_tys`. Numbers, `bool`, `char`, raw pointers, `!`,
/// shared references and arrays have their impls in core, so no builtin one here.
fn step_copy_clone<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let mut tys = guard(CapVec::new(), cx.alloc);
    match cx.kind(cand.a) {
        TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Error => {}
        TyKind::Uint(_)
        | TyKind::Int(_)
        | TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
        | TyKind::Bool
        | TyKind::Float(_)
        | TyKind::Char
        | TyKind::RawPtr(..)
        | TyKind::Never
        | TyKind::Ref(_, _, Mutbl::Not)
        | TyKind::Array(..) => return Ok(Step::No),
        TyKind::Dynamic(..)
        | TyKind::Str
        | TyKind::Slice(_)
        | TyKind::Foreign(_)
        | TyKind::Ref(_, _, Mutbl::Mut)
        | TyKind::OutRef(..)
        | TyKind::Alias(..)
        | TyKind::Param(_)
        | TyKind::Placeholder(..) => return Ok(Step::No),
        TyKind::Adt(def, args) => {
            // Check explicit positive/negative impls first so ADTs with explicit `Copy`/`Clone`
            // impls never incur an extra `Question::Adt` read (they already read `Impls` and
            // `ImplHeader` in `assemble_impls` / `step_impl`).
            if has_explicit_adt_impl(cx, cand.d, def, cand.a, None)? {
                return Ok(Step::No);
            }
            let adt = cx.adt(def)?;
            if !adt.flags.has(AdtFlags::STRUCT)
                || !adt.flags.has(AdtFlags::AUTO_COPY_PUB)
                || adt.flags.has(AdtFlags::HAS_DROP)
                || adt.flags.has(AdtFlags::IMMOVABLE)
            {
                return Ok(Step::No);
            }
            let is_copy = cx.lang(Lang::Copy)? == Some(cand.d);
            if adt.flags.has(AdtFlags::NO_AUTO_CLONE) || (is_copy && adt.flags.has(AdtFlags::NO_AUTO_COPY)) {
                return Ok(Step::No);
            }
            // An explicit `Clone` impl can have stricter bounds than the fields' `Copy` impls.
            if is_copy {
                let Some(clone) = cx.lang(Lang::Clone)? else {
                    return Ok(Step::No);
                };
                let p = trait_pred(cx, clone, &[cand.a])?;
                cx.add(GoalSource::ImplWhereBound, p)?;
            }
            with alloc = cx.alloc { adt_fields(cx, def, args, &mut tys.0) }?;
        }
        // An async coroutine is immovable: never `Copy` or `Clone`.
        TyKind::Coroutine(..) => return Ok(Step::No),
        TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
            with alloc = cx.alloc { tys.0.extend_from_slice(cx.list_small(l)?.as_slice()) }
        }
        // A pattern type is `Copy`/`Clone` as its base (core's `niche_types` derives both over
        // one; no impl in core).
        TyKind::Pat(base, _) => with alloc = cx.alloc { tys.0.push(base) },
        // impl Copy/Clone for Closure where its tupled upvars: Copy/Clone.
        TyKind::Closure(def, args) => with alloc = cx.alloc { tys.0.push(closure_upvars(cx, def, args)?) },
        TyKind::Infer(Var { kind: VarKind::Ty, .. }) => return Ok(Step::Done(Certainty::Ambiguous)),
        TyKind::Infer(Var { kind: VarKind::Region | VarKind::Const, .. })
        | TyKind::Bound(..)
        | TyKind::Canonical(_)
        | TyKind::ReStatic
        | TyKind::ReParam(_)
        | TyKind::ReErased
        | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..)
        | TyKind::ConstValue(..)
        | TyKind::ConstParam(_)
        | TyKind::ExTrait(..)
        | TyKind::ExProj(..)
        | TyKind::ExAuto(_) => return Err(malformed()),
    }
    add_constituent_goals(cx, cand.d, &tys.0)?;
    Ok(Step::Done(Certainty::Yes))
}

/// Automatic structural `Debug`, `PartialEq<Self>`, `Eq`, and `Hash` for Blaze-edition
/// all-`pub` structs (`AdtFlags::AUTO_STRUCTURAL_PUB`), conditional on every field satisfying the
/// trait and suppressed cleanly by explicit positive/negative impls or `#[blaze::no_auto(...)]`.
fn step_auto_pub_structural<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let TyKind::Adt(def, args) = cx.kind(cand.a) else {
        return Ok(Step::No);
    };
    let Some(lang) = cx.trait_def(cand.d)?.lang else {
        return Ok(Step::No);
    };
    let rhs_self = (lang == Lang::PartialEq).then_some(cand.a);
    // Check explicit positive/negative impls first so ADTs with explicit impls win without
    // ambiguity and without an extra `Question::Adt` read. For `PartialEq`, only impls whose
    // `Rhs` matches `Self` disqualify the auto `PartialEq<Self>` candidate (heterogeneous
    // `impl PartialEq<Other> for S` leaves `S: PartialEq<S>` intact).
    if has_explicit_adt_impl(cx, cand.d, def, cand.a, rhs_self)? {
        return Ok(Step::No);
    }
    let adt = cx.adt(def)?;
    if !adt.flags.has(AdtFlags::STRUCT) || !adt.flags.has(AdtFlags::AUTO_STRUCTURAL_PUB) {
        return Ok(Step::No);
    }
    let suppression_flag = if lang == Lang::Debug {
        AdtFlags::NO_AUTO_DEBUG
    } else if lang == Lang::PartialEq {
        AdtFlags::NO_AUTO_PARTIAL_EQ
    } else if lang == Lang::Eq {
        AdtFlags::NO_AUTO_EQ
    } else if lang == Lang::Hash {
        AdtFlags::NO_AUTO_HASH
    } else {
        return Ok(Step::No);
    };
    if adt.flags.has(suppression_flag) {
        return Ok(Step::No);
    }
    if lang == Lang::PartialEq {
        let goal_args = tuple_list(cx, cand.b)?;
        if goal_args.len != 2 {
            return Err(malformed());
        }
        let rhs = cx.arg(goal_args, 1);
        if !cx.eq(cand.a, rhs)? {
            return Ok(Step::No);
        }
    }
    // `bstd::reflect::auto_*` `inline for` hooks take `T: Sized`, so require `Self: Sized`
    // (unsized structs with a DST tail such as `[u8]` / `str` do not get structural auto-impls).
    let sized = require_lang(cx, Lang::Sized)?;
    let p = trait_pred(cx, sized, &[cand.a])?;
    cx.add(GoalSource::ImplWhereBound, p)?;
    // `Eq: PartialEq<Self>`: enforce the supertrait so `#[blaze::no_auto(PartialEq)]` or
    // `impl !PartialEq for S` also prevents automatic `Eq`, while an explicit `impl PartialEq`
    // still satisfies the supertrait.
    if lang == Lang::Eq {
        let peq = require_lang(cx, Lang::PartialEq)?;
        let p = trait_pred(cx, peq, &[cand.a, cand.a])?;
        cx.add(GoalSource::ImplWhereBound, p)?;
    }
    let mut tys = guard(CapVec::new(), cx.alloc);
    with alloc = cx.alloc { adt_fields(cx, def, args, &mut tys.0) }?;
    if lang == Lang::PartialEq {
        for &ft in tys.0.iter() {
            let p = trait_pred(cx, cand.d, &[ft, ft])?;
            cx.add(GoalSource::ImplWhereBound, p)?;
        }
    } else {
        add_constituent_goals(cx, cand.d, &tys.0)?;
    }
    Ok(Step::Done(Certainty::Yes))
}

/// Whether `trait_` has any global non-reservation explicit impl whose self type relates with
/// `self_ty` (an `Adt(def, _)`), and when `rhs_ty` is `Some`
/// whose second trait arg (`Rhs`, for `PartialEq`) also relates with `rhs_ty`: disqualifies
/// automatic `AUTO_COPY_PUB` / `AUTO_STRUCTURAL_PUB` so explicit positive impls win without
/// ambiguity and negative impls reject.
fn has_explicit_adt_impl<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    trait_: Def,
    def: Def,
    self_ty: Ty,
    rhs_ty: Option<Ty>,
) -> Result<bool, Stop> {
    let set = cx.impls(trait_, Shape::Adt(def))?;
    for &imp in set.impls {
        let h = cx.impl_header(imp)?.for_trait(trait_)?;
        // A lexical witness never competes with an ambient candidate (step_impl).
        if h.flags.has(ImplFlags::SCOPED) {
            continue;
        }
        match h.polarity {
            ImplPolarity::Reservation => continue,
            ImplPolarity::Positive | ImplPolarity::Negative => {}
        }
        let min_args = if rhs_ty.is_some() { 2 } else { 1 };
        if h.args.len < min_args {
            return Err(malformed());
        }
        let start = portable_usize(h.args.start)?;
        let Some(&s) = h.portable.lists.get(start) else {
            return Err(malformed());
        };
        let node = portable_usize(s.0)?;
        let Some(&sk) = h.portable.nodes.get(node) else {
            return Err(malformed());
        };
        if let TyKind::Param(_) = sk {
            if rhs_ty.is_none() {
                return Ok(true);
            }
        } else if let TyKind::Adt(hd, hl) = sk {
            if hd != def {
                continue;
            }
            if rhs_ty.is_none() && portable_adt_all_distinct_params(h.portable, hl, cx.alloc)? {
                return Ok(true);
            }
        } else {
            continue;
        }
        let snap = cx.tys.snapshot();
        let added = cx.added.len();
        let matched = (|| -> Result<bool, Stop> {
            let impl_args = cx.fresh_impl_args_of(imp, &h)?;
            let hdr_self = cx.import(h.portable, s, impl_args)?;
            if !cx.eq(self_ty, hdr_self)? {
                return Ok(false);
            }
            if let Some(rhs) = rhs_ty {
                let Some(&r) = h.portable.lists.get(start + 1) else {
                    return Err(malformed());
                };
                let hdr_rhs = cx.import(h.portable, r, impl_args)?;
                return cx.eq(rhs, hdr_rhs);
            }
            Ok(true)
        })();
        cx.added.truncate(added);
        cx.tys.rollback_to(snap);
        if matched? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn portable_usize(value: u32) -> Result<usize, Stop> {
    usize::try_from(value).map_err(|cause| Stop::Error(SolveError::Malformed(Malformed::PortableWidth { value, cause })))
}

pub(crate) fn assoc_bounds<'a>(pool: &'a [Pred], at: &crate::facts::AssocTy) -> Result<&'a [Pred], Stop> {
    let end = at.bounds_start.checked_add(at.bounds_len).ok_or_else(malformed)?;
    pool.get(portable_usize(at.bounds_start)?..portable_usize(end)?).ok_or_else(malformed)
}

/// Whether `hl` in `p` consists solely of distinct generic parameters (so `Adt<P0, P1, ..>`
/// unconditionally matches every instantiation of that ADT without importing any term).
fn portable_adt_all_distinct_params(p: Portable<'_>, hl: List, alloc: Alloc<'_>) -> Result<bool, Stop> {
    let start = portable_usize(hl.start)?;
    let len = portable_usize(hl.len)?;
    let end = start.checked_add(len).ok_or_else(malformed)?;
    let Some(items) = p.lists.get(start..end) else {
        return Err(malformed());
    };
    // Keep ordinary parameter lists allocation-free, even when checking for duplicates.
    let mut low = 0u64;
    let mut high: Set<u32, FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    for &t in items {
        let idx = portable_usize(t.0)?;
        let Some(&k) = p.nodes.get(idx) else {
            return Err(malformed());
        };
        let (TyKind::Param(param) | TyKind::ConstParam(param)) = k else { return Ok(false) };
        if let Some(bit) = 1u64.checked_shl(param) {
            if low & bit != 0 {
                return Ok(false);
            }
            low |= bit;
        } else if !high.insert(param) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A known environment is a tuple, possibly still an inference variable during
/// body checking: the stored type of each captured PLACE (`T`, `&T` or `&mut T` by its mode,
/// the Reference's "Capture precision"; blaze-typeck capture_places.rs), in capture order. A
/// closure whose capture places are unavailable has an opaque environment type identified by
/// the closure definition. Only a candidate that actually inspects the environment needs its
/// witness.
pub(crate) fn closure_upvars<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, def: Def, args: List) -> Result<Ty, Stop> {
    if args.len < 3 {
        return Err(malformed());
    }
    let env = cx.arg(args, args.len - 1);
    if cx.kind(env) == TyKind::Foreign(def) {
        return Err(Stop::Error(SolveError::Unsupported(Unsupported::ClosureCaptureWitness(def))));
    }
    Ok(env)
}

/// `consider_builtin_fn_trait_candidates`, its probe: `probe_and_consider_implied_clause` with
/// the assumption `Self: Fn*<Inputs>` and the requirement `Output: Sized` (`ImplWhereBound`).
fn step_fn_trait<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let io = tuple_list(cx, cand.c)?;
    let args = tuple_list(cx, cand.b)?;
    if io.len != 2 || args.len != 2 {
        return Err(malformed());
    }
    let (inputs, output) = (cx.arg(io, 0), cx.arg(io, 1));
    // `match_assumption`: the goal's trait ref equals `Self: Fn*<Inputs>` (the self types are
    // the same term).
    if !cx.eq(cx.arg(args, 1), inputs)? {
        return Ok(Step::No);
    }
    let sized = require_lang(cx, Lang::Sized)?;
    let p = trait_pred(cx, sized, &[output])?;
    cx.add(GoalSource::ImplWhereBound, p)?;
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_builtin_future_candidate` (normalizes_to.rs): `<C as Future>::Output` of an async
/// coroutine `C` is its output, `args[0]`; any other self type has no candidate.
/// `<Self as DiscriminantKind>::Discriminant` (normalizes_to.rs
/// `consider_builtin_discriminant_kind_candidate`, `Ty::discriminant_ty`). The trait has no impl
/// in the library; the language gives it for every type. library/core/src/marker.rs, on
/// `DiscriminantKind`: "Compiler-internal trait used to indicate the type of enum
/// discriminants. This trait is automatically implemented for every type and does not add any
/// guarantees to `mem::Discriminant`." An enum's is its discriminant type ([`Discr`]); a
/// coroutine's is `u32` (its state index); every other type's is `u8`. `None`: a parameter,
/// placeholder or alias, whose projection stays rigid.
pub(crate) fn discriminant_ty<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, self_ty: Ty) -> Result<Option<Ty>, Stop> {
    use crate::facts::Discr;
    let k = match cx.kind(self_ty) {
        TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Alias(..) | TyKind::Bound(..) => return Ok(None),
        TyKind::Infer(Var { kind: VarKind::Region | VarKind::Const, .. })
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) | TyKind::Canonical(_) | TyKind::Infer(Var { kind: VarKind::Ty, .. }) => return Err(malformed()),
        TyKind::Coroutine(..) => TyKind::Uint(UintTy::U32),
        TyKind::Adt(d, _) => {
            let adt = cx.adt(d)?;
            if !adt.flags.has(AdtFlags::ENUM) {
                TyKind::Uint(UintTy::U8)
            } else {
                match adt.discr {
                    Discr::Int(i) => TyKind::Int(i),
                    Discr::Uint(u) => TyKind::Uint(u),
                    Discr::Unread => return Err(Stop::Error(SolveError::Unsupported(Unsupported::ReprNotRead(d)))),
                }
            }
        }
        TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
        | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
        | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
        | TyKind::Pat(..) | TyKind::Foreign(_) | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..)
        | TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(..) | TyKind::Error => TyKind::Uint(UintTy::U8),
    };
    Ok(Some(cx.mk(k)?))
}

/// The most struct fields and tuple elements [`metadata_ty`] walks down to a tail.
const MAX_TAIL_DEPTH: u32 = 256;

/// What `<Self as Pointee>::Metadata` is (normalizes_to.rs
/// `consider_builtin_pointee_candidate`). library/core/src/ptr/metadata.rs, on `Pointee`: "For
/// structs whose last field is a DST, metadata is the metadata for the last field; For the `str`
/// type, metadata is the length in bytes as `usize`; For slice types like `[T]`, metadata is
/// the length in items as `usize`; For trait objects like `dyn SomeTrait`, metadata is
/// [`DynMetadata<Self>`][DynMetadata] (e.g. `DynMetadata<dyn SomeTrait>`)"; and "For sized types
/// ... the metadata is `()`". The tail is found by a loop over the last field (a struct's, a
/// tuple's), never by recursion. A parameter, placeholder or alias tail is `()` when the env
/// says it is `Sized`, else its own projection stays (rigid): [`Metadata::Rigid`].
pub(crate) fn metadata_ty<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, self_ty: Ty) -> Result<Metadata, Stop> {
    let mut t = self_ty;
    for _ in 0..MAX_TAIL_DEPTH {
        let k = match cx.kind(t) {
            TyKind::Adt(d, args) => {
                let adt = cx.adt(d)?;
                if adt.flags.has(AdtFlags::ENUM) {
                    TyKind::Tuple(List::EMPTY)
                } else {
                    match adt.sized_tail {
                        Some(tail) => {
                            t = cx.import(adt.portable, tail, args)?;
                            continue;
                        }
                        None => TyKind::Tuple(List::EMPTY),
                    }
                }
            }
            TyKind::Tuple(l) if l.len > 0 => {
                t = cx.arg(l, l.len - 1);
                continue;
            }
            TyKind::Str | TyKind::Slice(_) => TyKind::Uint(UintTy::Usize),
            TyKind::Dynamic(..) => {
                let dm = require_lang(cx, Lang::DynMetadata)?;
                let l = cx.mk_list(&[t])?;
                TyKind::Adt(dm, l)
            }
            // An alias not yet normalized (`UnsafeCell<<bool as AtomicPrimitive>::Storage>`, the
            // tail of core's `Atomic<bool>`): its metadata is that of what it normalizes to.
            TyKind::Alias(Rigid::No, ..) => return Ok(Metadata::Normalize(t)),
            TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Alias(..) => {
                let sized = require_lang(cx, Lang::Sized)?;
                let mut known = cx.env.iter().any(|c| {
                    matches!(c.pred, Pred::Trait { trait_, args, polarity: Polarity::Positive }
                        if trait_ == sized && args.len == 1 && cx.arg(args, 0) == t)
                });
                if !known {
                    if let TyKind::Alias(_, k @ (AliasKind::Projection | AliasKind::Opaque), d, largs) = cx.kind(t) {
                        known = crate::alias::alias_has_item_bound_trait(cx, t, k, d, largs, sized)?;
                    }
                }
                if !known {
                    return Ok(Metadata::Rigid(t));
                }
                TyKind::Tuple(List::EMPTY)
            }
            TyKind::Infer(Var { kind: VarKind::Ty, .. }) => return Ok(Metadata::Ambiguous),
            TyKind::Error => return Ok(Metadata::Is(t)),
            TyKind::Infer(Var { kind: VarKind::Region | VarKind::Const, .. })
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
            | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) | TyKind::Canonical(_) | TyKind::Bound(..) => return Err(malformed()),
            TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
            | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Pat(..) | TyKind::Foreign(_) | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..)
            | TyKind::Coroutine(..) => TyKind::Tuple(List::EMPTY),
        };
        return Ok(Metadata::Is(cx.mk(k)?));
    }
    Err(Stop::Error(SolveError::Limit(Limit::Walk)))
}

/// [`metadata_ty`]'s answer.
pub(crate) enum Metadata {
    /// The metadata type.
    Is(Ty),
    /// The tail is a parameter, placeholder or alias not known `Sized`: `<tail as
    /// Pointee>::Metadata` stays a rigid projection.
    Rigid(Ty),
    /// The tail is a type variable: not decided yet.
    Ambiguous,
    /// The tail is an alias not yet normalized: the walk goes on from what it normalizes to
    /// (the reference's nested `<tail as Pointee>::Metadata` normalizes its self type first).
    Normalize(Ty),
}

pub(crate) fn normalize_future_output<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, self_ty: Ty, term: Ty) -> Result<Step, Stop> {
    let TyKind::Coroutine(_, args) = cx.kind(self_ty) else { return Ok(Step::No) };
    if args.len < 2 {
        return Err(malformed());
    }
    if cx.eq(term, cx.arg(args, 0))? { Ok(Step::Done(Certainty::Yes)) } else { Ok(Step::No) }
}

/// `consider_builtin_fn_trait_candidates` for a `NormalizesTo` goal of `FnOnce::Output`
/// (normalizes_to.rs): the callable's tupled inputs and output (goal kind `FnOnce`, so a closure
/// of unknown kind still has them), then `probe_and_consider_implied_clause` with the assumption
/// `<Self as FnOnce<Inputs>>::Output == Output` (the self types are the same term: the goal's
/// arguments after `Self` are equated with `Inputs`, its term with `Output`) and the requirement
/// `Output: Sized` (`ImplWhereBound`). A type that is not callable has no candidate.
pub(crate) fn normalize_fn_once_output<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    self_ty: Ty,
    goal_args: List,
    term: Ty,
) -> Result<Step, Stop> {
    let (inputs, output) = match callable(cx, self_ty, ClosureKind::FnOnce)? {
        Callable::No => return Ok(Step::No),
        // `forced_ambiguity(MaybeCause::Ambiguity)`.
        Callable::Ambiguous => return Ok(Step::Done(Certainty::Ambiguous)),
        Callable::Sig(i, o) => (i, o),
    };
    if goal_args.len != 2 {
        return Err(malformed());
    }
    if !cx.eq(cx.arg(goal_args, 1), inputs)? || !cx.eq(term, output)? {
        return Ok(Step::No);
    }
    let sized = require_lang(cx, Lang::Sized)?;
    let p = trait_pred(cx, sized, &[output])?;
    cx.add(GoalSource::ImplWhereBound, p)?;
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_trait_alias_candidate` (trait_goals.rs): the alias's clauses (its supertraits and
/// where-clauses, `clauses_of`) instantiated with the goal's arguments, as `Misc` goals.
fn step_trait_alias<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let args = tuple_list(cx, cand.b)?;
    let td = cx.trait_def(cand.d)?;
    for &p in td.supertraits.iter().chain(td.where_clauses.iter()) {
        let q = cx.import_pred(td.portable, p, args)?;
        cx.add(GoalSource::Misc, q)?;
    }
    Ok(Step::Done(Certainty::Yes))
}

/// `probe_and_consider_object_bound_candidate` (solve/assembly/mod.rs): the goal's trait ref
/// equals the assumption's, then `predicates_for_object_candidate` (structural_traits.rs): the
/// assumption trait's supertrait clauses and its associated types' item bounds, with every
/// `<dyn .. as Trait>::A` replaced by the object type's projection term for `A`
/// (`ReplaceProjectionWith`), as `ImplWhereBound` goals; ambiguity when two projection bounds
/// may give the term.
fn step_object<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let self_ty = cand.a;
    let TyKind::Dynamic(bounds, _) = cx.kind(self_ty) else { return Err(malformed()) };
    let goal_args = tuple_list(cx, cand.b)?;
    let assumption = tuple_list(cx, cand.c)?;
    let Some(start) = object_args_start(&*cx.tys, goal_args, assumption, 1) else {
        return Ok(Step::No);
    };
    // The self types are the same term; the rest of the trait refs are equated.
    for i in 1..goal_args.len {
        if !cx.eq(cx.arg(goal_args, i), cx.arg(assumption, start + (i - 1)))? {
            return Ok(Step::No);
        }
    }
    let td = cx.trait_def(cand.d)?;
    let mut reqs = guard(CapVec::new(), cx.alloc);
    // Deviation: the reference takes `explicit_super_clauses_of` (the clauses on `Self`) and
    // elaborates them; `supertraits` here are the implied clauses, so a header's associated
    // type bound (`Tr: Super<A: B>`) is a requirement too. Over an object it is
    // `<projection's term>: B`, which the object type's well-formedness needs anyway; blaze-cert
    // check.rs replays this list as it is.
    for &p in td.supertraits {
        with alloc = cx.alloc { reqs.0.push(cx.import_pred(td.portable, p, assumption)?) };
    }
    for at in td.assoc {
        // Deviation (module doc): no `generics_require_sized_self`; GATs are skipped.
        if at.own_generics != 0 {
            continue;
        }
        for &p in assoc_bounds(td.item_bounds, at)? {
            with alloc = cx.alloc { reqs.0.push(cx.import_pred(td.portable, p, assumption)?) };
        }
    }
    let projs = projection_index(cx, bounds);
    if !projs.table.is_empty() {
        // Projection obligations imported from the trait may only mention
        // Self and type arguments. Check the omitted parent lifetimes against
        // the same trait witness before using any associated value.
        for at in td.assoc {
            if let Some(bindings) = projs.get(&at.def) {
                for &(args, _) in bindings.iter() {
                    // A non-GAT binding carries exactly the parent arguments
                    // without Self. A longer prefix would invent lifetimes
                    // absent from the trait witness on an implicit query.
                    if at.own_generics == 0 && args.len.checked_add(1) != Some(assumption.len) {
                        return Ok(Step::No);
                    }
                    for i in 1..assumption.len {
                        let region = cx.arg(assumption, i);
                        if !crate::term::is_region(cx.kind(region)) {
                            break;
                        }
                        if i > args.len || !cx.eq(region, cx.arg(args, i - 1))? {
                            return Ok(Step::No);
                        }
                    }
                }
            }
        }
        let mut found = guard(CapVec::new(), cx.alloc);
        let mut ambiguous = false;
        for r in reqs.0.iter_mut() {
            *r = cx.map_pred(*r, |cx, t| replace_projections(cx, t, self_ty, &projs, &mut found.0, &mut ambiguous))?;
            if ambiguous {
                // `Err(AmbiguousOrRerunNonErased::Ambiguous)`: no requirement is added.
                return Ok(Step::Done(Certainty::Ambiguous));
            }
        }
        // `eq_and_get_goals(alias_term, replacement.projection_term)`.
        for &(alias, args) in found.0.iter() {
            let TyKind::Alias(_, _, _, al) = cx.tys.kind(alias) else { return Err(malformed()) };
            let Some(start) = object_args_start(&*cx.tys, al, args, 0) else { return Err(malformed()) };
            for i in 1..al.len {
                if !cx.eq(cx.arg(al, i), cx.arg(args, start + (i - 1)))? {
                    return Ok(Step::No);
                }
            }
        }
    }
    for &p in reqs.0.iter() {
        cx.add(GoalSource::ImplWhereBound, p)?;
    }
    Ok(Step::Done(Certainty::Yes))
}

pub(crate) type ProjectionIndex<'a> = ProbeBuckets<'a, Def, (List, Ty)>;

/// Group existential projections by associated item without losing duplicate witnesses
/// or changing probe order. The arguments exclude Self.
pub(crate) fn projection_index<'a, T: Tys, F: Facts>(cx: &Cx<'_, 'a, T, F>, bounds: List) -> ProjectionIndex<'a> {
    let mut index = ProjectionIndex::new_in(cx.alloc);
    for i in 0..bounds.len {
        if let TyKind::ExProj(d, args, term) = cx.tys.kind(cx.arg(bounds, i)) {
            index.push(d, (args, term));
        }
    }
    index
}

/// `ReplaceProjectionWith::try_fold_ty` over `t`: every `<self_ty as Trait<..>>::A` for which
/// exactly one of `projs` may match is replaced by its term (and noted in `found` with the
/// projection's arguments); two that may match set `ambiguous`.
pub(crate) fn replace_projections<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    t: Ty,
    self_ty: Ty,
    projs: &ProjectionIndex<'_>,
    found: &mut CapVec<(Ty, List)>,
    ambiguous: &mut bool,
) -> Result<Ty, Stop> {
    if !cx.tys.flags(t).has(Flags::HAS_ALIAS) {
        return Ok(t);
    }
    let alloc = cx.alloc;
    let mut probes = fold::WalkFuel(fold::MAX_WALK);
    Ok(fold::fold_at_depth(cx.tys, cx.scratch, t, |tys, scratch, x, depth| {
        if !tys.flags(x).has(Flags::HAS_ALIAS) {
            return Ok(Some(x));
        }
        let TyKind::Alias(_, AliasKind::Projection, d, al) = tys.kind(x) else { return Ok(None) };
        if al.len == 0 {
            return Ok(None);
        }
        let first = tys.list_get(al, 0);
        let Some(bucket) = projs.get(&d) else { return Ok(None) };
        if tys.shallow_resolve(first) != fold::land(tys, scratch, self_ty, depth)? {
            return Ok(None);
        }
        let mut hit = None;
        for &(pl, term) in bucket.iter() {
            probes.charge(1)?;
            probes.charge(crate::index(pl.len))?;
            let Some(start) = object_args_start(tys, al, pl, 0) else { continue };
            // Probe and replay in the occurrence's scope. Shift before taking
            // the snapshot so an overflow cannot leave a probe open.
            let pl = if depth != 0 && (start..pl.len).any(|i| tys.flags(tys.list_get(pl, i)).has(Flags::HAS_BOUND)) {
                let mut args = crate::assembly::SmallTys::from_list(tys, pl, alloc)?;
                for arg in args.as_mut_slice().iter_mut().skip(crate::index(start)) {
                    *arg = fold::land(tys, scratch, *arg, depth)?;
                }
                tys.mk_list(args.as_slice())?
            } else {
                pl
            };
            // `projection_may_match`, in a probe rolled back after.
            let snap = tys.snapshot();
            let mut deferred: Vec<(Ty, Ty), Alloc<'_>> = Vec::new_in(alloc);
            let mut ok = true;
            for j in 0..al.len - 1 {
                let (x1, y1) = (tys.list_get(al, j + 1), tys.list_get(pl, start + j));
                match tys.unify(x1, y1, Relate::Lazy, &mut deferred) {
                    Ok(true) => {}
                    Ok(false) => {
                        ok = false;
                        break;
                    }
                    Err(e) => {
                        tys.rollback_to(snap);
                        return Err(e);
                    }
                }
            }
            tys.rollback_to(snap);
            if ok {
                if hit.is_some() {
                    *ambiguous = true;
                    return Ok(Some(x));
                }
                hit = Some((pl, term));
            }
        }
        let Some((args, term)) = hit else {
            return Err(SolveError::Malformed(crate::error::bad_pred()));
        };
        if non_type(tys.kind(tys.shallow_resolve(term))) {
            return Err(SolveError::Malformed(crate::error::bad_pred()));
        }
        let shifted = fold::land(tys, scratch, term, depth)?;
        with alloc = alloc { found.push((x, args)) };
        Ok(Some(shifted))
    })?)
}

/// `consider_builtin_unsize_to_dyn_candidate` (trait_goals.rs): the source implements every
/// predicate of the target object with itself as `Self`, is `Sized`, and outlives the object's
/// region.
fn step_unsize_to_dyn<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let a = cand.a;
    let TyKind::Dynamic(preds, region) = cx.kind(cand.c) else { return Err(malformed()) };
    for i in 0..preds.len {
        let (p, bound) = match cx.tys.kind(cx.arg(preds, i)) {
            TyKind::ExTrait(d, l) => {
                let bound = operand_width(cx, l, None)?;
                (Pred::Trait { trait_: d, args: with_self(cx, a, l)?, polarity: Polarity::Positive }, bound)
            }
            TyKind::ExProj(d, l, term) => {
                let bound = operand_width(cx, l, Some(term))?;
                let args = with_self(cx, a, l)?;
                let alias = cx.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, d, args))?;
                (Pred::Projection { alias, term }, bound)
            }
            TyKind::ExAuto(d) => (trait_pred(cx, d, &[a])?, 0),
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
            | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_) => return Err(malformed()),
        };
        cx.add_bound(GoalSource::ImplWhereBound, p, bound)?;
    }
    let sized = require_lang(cx, Lang::Sized)?;
    let p = trait_pred(cx, sized, &[a])?;
    cx.add(GoalSource::ImplWhereBound, p)?;
    cx.add(GoalSource::Misc, Pred::TypeOutlives { ty: a, region })?;
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_builtin_upcast_to_principal` (trait_goals.rs): the target's principal equals the
/// (upcast) source principal, each target projection equals exactly one source projection,
/// each target auto trait is one of the source's (listed, or an auto supertrait of its
/// principal), and the source region outlives the target's.
fn step_upcast<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let TyKind::Dynamic(a_preds, a_region) = cx.kind(cand.a) else { return Err(malformed()) };
    let TyKind::Dynamic(b_preds, b_region) = cx.kind(cand.c) else { return Err(malformed()) };
    let projections = projection_index(cx, a_preds);
    for i in 0..b_preds.len {
        match cx.tys.kind(cx.arg(b_preds, i)) {
            TyKind::ExTrait(bd, bl) => {
                if cand.n == 0 {
                    return Err(malformed());
                }
                if bd != cand.d {
                    return Ok(Step::No);
                }
                let src = tuple_list(cx, cand.b)?;
                if !cx.eq_lists(src, bl)? {
                    return Ok(Step::No);
                }
            }
            TyKind::ExProj(bd, bl, bt) => {
                let mut matching = None;
                let Some(bucket) = projections.get(&bd) else { return Ok(Step::No) };
                for &(al, at) in bucket.iter() {
                    if al.len != bl.len {
                        continue;
                    }
                    let mut pairs = guard(CapVec::new(), cx.alloc);
                    for x in 0..al.len {
                        with alloc = cx.alloc { pairs.0.push((cx.arg(al, x), cx.arg(bl, x))) };
                    }
                    with alloc = cx.alloc { pairs.0.push((at, bt)) };
                    if may_unify(cx, &pairs.0)? {
                        if matching.is_some() {
                            return Ok(Step::Done(Certainty::Ambiguous));
                        }
                        matching = Some((al, at));
                    }
                }
                let Some((al, at)) = matching else { return Ok(Step::No) };
                if !cx.eq_lists(al, bl)? || !cx.eq(at, bt)? {
                    return Ok(Step::No);
                }
            }
            // Already proved for every candidate by assemble_unsize.
            TyKind::ExAuto(_) => {}
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
            | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_) => return Err(malformed()),
        }
    }
    cx.add(GoalSource::ImplWhereBound, Pred::RegionOutlives { a: a_region, b: b_region })?;
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_builtin_array_unsize` (trait_goals.rs): `impl<T, const N: usize> Unsize<[T]> for
/// [T; N]`.
fn step_array_unsize<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let TyKind::Array(a_elem, _) = cx.kind(cand.a) else { return Err(malformed()) };
    let TyKind::Slice(b_elem) = cx.kind(cand.c) else { return Err(malformed()) };
    if !cx.eq(a_elem, b_elem)? {
        return Ok(Step::No);
    }
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_builtin_struct_unsize` (trait_goals.rs): `Struct<.., T, ..>: Unsize<Struct<.., U,
/// ..>>` where only parameters that appear in the tail field and in no other field change
/// (`unsizing_params_for_adt`), and the tail field unsizes.
fn step_struct_unsize<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let TyKind::Adt(def, a_args) = cx.kind(cand.a) else { return Err(malformed()) };
    let TyKind::Adt(_, b_args) = cx.kind(cand.c) else { return Err(malformed()) };
    let adt = cx.adt(def)?;
    let Some(tail) = adt.sized_tail else { return Ok(Step::No) };
    // `unsizing_params_for_adt`: the type and const parameters of the tail field, less those of
    // every other field. The other fields are the ones before the last by POSITION: a field of
    // the same type as the tail (`struct Twice<D: ?Sized> { first: D, data: D }`) is one node
    // of the portable table, so comparing types would skip it and let `D` change.
    // The masks use type/const ordinals. Lifetimes precede those arguments
    // in each ADT list and must be preserved by the final equality check.
    let regions = fold::region_prefix(a_args.len, |i| Some(cx.kind(cx.arg(a_args, i))))?;
    if a_args.len != b_args.len || a_args.len - regions != adt.generics
        || fold::region_prefix(b_args.len, |i| Some(cx.kind(cx.arg(b_args, i))))? != regions
    {
        return Ok(Step::No);
    }
    let n = crate::index(adt.generics);
    let mut in_tail = guard(with alloc = cx.alloc { CapVec::from_elem(false, n) }, cx.alloc);
    let mut elsewhere = guard(with alloc = cx.alloc { CapVec::from_elem(false, n) }, cx.alloc);
    portable_params(adt.portable, &[tail], &mut in_tail.0, cx.scratch)?;
    let Some((&last, before)) = adt.fields.split_last() else { return Err(malformed()) };
    if last != tail {
        return Err(malformed());
    }
    portable_params(adt.portable, before, &mut elsewhere.0, cx.scratch)?;
    let mut any = false;
    for (change, &other) in in_tail.0.iter_mut().zip(elsewhere.0.iter()) {
        *change &= !other;
        any |= *change;
    }
    if !any {
        return Ok(Step::No);
    }
    let a_tail = cx.import(adt.portable, tail, a_args)?;
    let b_tail = cx.import(adt.portable, tail, b_args)?;
    let mut new_a = cx.list_small(a_args)?;
    for (slot, &change) in (regions..a_args.len).zip(in_tail.0.iter()) {
        if change {
            *new_a.as_mut_slice().get_mut(crate::index(slot)).ok_or_else(malformed)? = cx.arg(b_args, slot);
        }
    }
    let new_a = cx.mk_list(new_a.as_slice())?;
    let unsized_a = cx.mk(TyKind::Adt(def, new_a))?;
    if !cx.eq(unsized_a, cand.c)? {
        return Ok(Step::No);
    }
    let p = trait_pred(cx, cand.d, &[a_tail, b_tail])?;
    cx.add(GoalSource::ImplWhereBound, p)?;
    Ok(Step::Done(Certainty::Yes))
}

/// Marks in `out` every type and const parameter the `roots` of `p` mention. Children come before
/// parents in a portable table, so a max-ordered worklist visits only the nodes reached from
/// `roots` (no recursion or table-sized mark array).
fn portable_params(p: Portable<'_>, roots: &[Ty], out: &mut [bool], scratch: &mut Scratch<'_>) -> Result<(), Stop> {
    let any = |k: TyKind| {
        if let TyKind::Param(x) | TyKind::ConstParam(x) = k { Some(x) } else { None }
    };
    let (alloc, _, work) = scratch.params_buffers();
    with alloc = alloc { params_reached(p, roots, any, out, work) }.map_err(Stop::Error)
}

/// Marks in `out` every parameter `which` picks among the nodes of `p` the `roots` reach, and
/// no other node of `p`: a record's table may hold other items' terms, over other parameters
/// (fold.rs `import`). A max-ordered worklist visits only reached nodes (no recursion).
pub(crate) fn params_reached(
    p: Portable<'_>,
    roots: &[Ty],
    mut which: impl FnMut(TyKind) -> Option<u32>,
    out: &mut [bool],
    work: &mut CapVec<u32>,
) -> Result<(), SolveError> using alloc: Alloc<'_> {
    let bad_heap = || SolveError::Malformed(crate::error::bad_pred());
    let push = |work: &mut CapVec<u32>, node: u32| -> Result<(), SolveError> {
        let mut at = work.len();
        work.push(node);
        while at != 0 {
            let parent = (at - 1) / 2;
            let value = *work.get(parent).ok_or_else(bad_heap)?;
            if value >= node {
                break;
            }
            *work.get_mut(at).ok_or_else(bad_heap)? = value;
            at = parent;
        }
        *work.get_mut(at).ok_or_else(bad_heap)? = node;
        Ok(())
    };
    let bad_node = |node| SolveError::Malformed(Malformed::PortableIndex {
        node, len: u32::try_from(p.nodes.len()).unwrap_or(u32::MAX),
    });
    work.clear();
    for t in roots {
        if crate::index(t.0) >= p.nodes.len() {
            return Err(bad_node(t.0));
        }
        push(work, t.0)?;
    }
    // A max heap visits parents before their smaller children. Since every parent is popped
    // before it can enqueue a duplicate child, the last popped index is enough to deduplicate
    // without a table-sized visited bitset.
    let mut last = None;
    while let Some(tail) = work.pop() {
        let i = work.first().copied().unwrap_or(tail);
        if !work.is_empty() {
            let mut at = 0;
            while at < work.len() / 2 {
                let left = at * 2 + 1;
                let left_value = *work.get(left).ok_or_else(bad_heap)?;
                let (child, value) = match work.get(left + 1) {
                    Some(&right) if right > left_value => (left + 1, right),
                    Some(_) | None => (left, left_value),
                };
                if tail >= value {
                    break;
                }
                *work.get_mut(at).ok_or_else(bad_heap)? = value;
                at = child;
            }
            *work.get_mut(at).ok_or_else(bad_heap)? = tail;
        }
        if Some(i) == last {
            continue;
        }
        last = Some(i);
        let k = *p.nodes.get(crate::index(i)).ok_or_else(|| bad_node(i))?;
        if let Some(x) = which(k) {
            let Some(slot) = out.get_mut(crate::index(x)) else {
                return Err(SolveError::Malformed(Malformed::Param {
                    index: x,
                    args: u32::try_from(out.len()).unwrap_or(u32::MAX),
                    head: None,
                    at: core::panic::Location::caller(),
                    goal: None,
                }));
            };
            *slot = true;
        }
        let mut mark = |c: Ty| -> Result<(), SolveError> {
            if c.0 >= i {
                return Err(SolveError::Malformed(Malformed::PortableIndex { node: c.0, len: i }));
            }
            #[cfg(test)]
            if crate::tests::plant::on(crate::tests::plant::Plant::ParamsReachedDropsChild) {
                return Ok(());
            }
            push(work, c.0)
        };
        let list = |l: List, mark: &mut dyn FnMut(Ty) -> Result<(), SolveError>| -> Result<(), SolveError> {
            for j in 0..l.len {
                let at = l.start.checked_add(j).ok_or(SolveError::Limit(Limit::Walk))?;
                let Some(&c) = p.lists.get(crate::index(at)) else {
                    return Err(SolveError::Malformed(Malformed::PortableIndex {
                        node: at, len: u32::try_from(p.lists.len()).unwrap_or(u32::MAX),
                    }));
                };
                mark(c)?;
            }
            Ok(())
        };
        match children(k) {
            Children::None => {}
            Children::One(a) => mark(a)?,
            Children::Two(a, b) => {
                mark(a)?;
                mark(b)?;
            }
            Children::List(l) => list(l, &mut mark)?,
            Children::ListThen(l, t) => {
                list(l, &mut mark)?;
                mark(t)?;
            }
        }
    }
    Ok(())
}

/// The type `usize`, for the length of an array (`structural`'s well-formedness rule).
pub(crate) fn usize_ty<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>) -> Result<Ty, Stop> {
    cx.mk(TyKind::Uint(UintTy::Usize))
}

#[cfg(test)]
mod tests {
    use super::{portable_params, union_heads};
    use blaze_own::Vec;
    use crate::error::{Malformed, SolveError, Stop};
    use crate::facts::Portable;
    use crate::fold::Scratch;
    use crate::term::{AliasKind, Def, List, Polarity, Pred, Rigid, Shape, Ty, TyKind, VarKind};
    use crate::testing::parse::parse_file;
    use crate::testing::run::{PRELUDE, Report, run_text};
    use crate::tys::Tys;

    #[test]
    fn builtin_witnesses() -> crate::testing::parse::Parsed<()> {
        let cases = r#"
trait Base<T>
trait Left: Base<u8> + Send
trait Right: Base<u8> + Base<u16>
trait Diamond: Left + Right

case upcast_diamond = builtin.rs::assemble_unsize
goal dyn Diamond: Unsize<dyn Base<u8> + Send> => yes
goal dyn Diamond: Unsize<dyn Base<u16>> => yes
goal dyn Diamond: Unsize<dyn Base<u32>> => no
goal dyn Diamond: Unsize<dyn Base<u8> + Sync> => no
goal dyn Diamond: Unsize<dyn Diamond + Send> => yes

case projection_upcast = builtin.rs::step_upcast
goal dyn Iterator<Item = u8> + Send: Unsize<dyn Iterator<Item = u8>> => yes
goal dyn Iterator<Item = u8>: Unsize<dyn Iterator<Item = u16>> => no

case closure_signature = builtin.rs::callable
goal closure#0<fn, fn((u8,), u16) -> u8, ()>: Fn<(u8,)> => no
goal closure#1<fn, fn(u8) -> u8, ()>: FnOnce<u8> => no

case numeric_projection = builtin.rs::metadata_ty
goal <?i0 as DiscriminantKind>::Discriminant == u8 => yes
goal <?f0 as Pointee>::Metadata == () => yes
"#;
        let prelude = parse_file(PRELUDE)?;
        let mut report = Report::default();
        run_text("builtin_witnesses", &prelude, cases, &|_| true, &mut report)?;
        assert_eq!(report.cases, 4);
        assert!(report.failures.is_empty(), "{:#?}", report.failures);
        Ok(())
    }

    #[test]
    fn object_queries_inherit_only_an_entire_lifetime_prefix() -> Result<(), Stop> {
        use crate::assembly::Goal;
        use crate::eval::{Answer, Solver};
        use crate::term::TypingMode;
        use crate::testing::world::{World, def_of};

        let file = match parse_file(PRELUDE) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let alloc = blaze_own::testing::heap().alloc();
        let mut decls = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        with alloc = alloc {
            decls.0.reserve(file.decls.len());
            for (line, decl) in &file.decls {
                decls.0.push((*line, decl));
            }
        }
        let world = match World::build(&decls.0) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let mut tys = crate::testing::tys::TestTys::new();
        let mut solver = Solver::new_in(alloc);
        let mut reads = Vec::new_in(alloc);
        let env = solver.env(&mut tys, &world, &[], &mut reads)?;
        let trait_ = def_of("trait", "Iterator");
        let item = def_of("assoc", "Iterator::Item");
        let first = tys.mk(TyKind::ReParam(0))?;
        let second = tys.mk(TyKind::ReParam(1))?;
        let outer = tys.mk(TyKind::ReStatic)?;
        let term = tys.mk(TyKind::Char)?;
        let slots = tys.mk_list(&[first, second])?;
        let reversed = tys.mk_list(&[second, first])?;
        let extra = tys.mk_list(&[first, second, outer])?;
        let principal = tys.mk(TyKind::ExTrait(trait_, slots))?;
        for (bindings, expected) in [(slots, Answer::Yes), (reversed, Answer::No), (extra, Answer::No)] {
            let projection = tys.mk(TyKind::ExProj(item, bindings, term))?;
            let bounds = tys.mk_list(&[principal, projection])?;
            let obj = tys.mk(TyKind::Dynamic(bounds, outer))?;
            let implicit = tys.mk_list(&[obj])?;
            let explicit = tys.mk_list(&[obj, first, second])?;
            let partial = tys.mk_list(&[obj, second])?;
            let wrong = tys.mk_list(&[obj, second, first])?;
            for (args, answer) in [(implicit, expected), (explicit, expected), (partial, Answer::No), (wrong, Answer::No)] {
                let pred = Pred::Trait { trait_, args, polarity: Polarity::Positive };
                let goal = Goal { env, pred, bound: 0 };
                assert_eq!(solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads)?, answer);
            }
            for args in [implicit, explicit] {
                let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args))?;
                let goal = Goal { env, pred: Pred::Projection { alias, term }, bound: 0 };
                assert_eq!(solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads)?, expected);
            }
        }
        Ok(())
    }

    #[test]
    fn unary_builtins_reject_extra_arguments_and_non_type_self() -> Result<(), Stop> {
        use crate::assembly::Goal;
        use crate::eval::Solver;
        use crate::term::TypingMode;
        use crate::testing::world::{World, def_of};

        let file = match parse_file(PRELUDE) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let decls: alloc::vec::Vec<_> = file.decls.iter().map(|(line, decl)| (*line, decl)).collect();
        let world = match World::build(&decls) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = crate::testing::tys::TestTys::new();
        let unit = tys.mk(TyKind::Tuple(List::EMPTY))?;
        let region = tys.mk(TyKind::ReStatic)?;
        let extra = tys.mk_list(&[unit, unit])?;
        let invalid = tys.mk_list(&[region])?;
        let placeholder = tys.mk(TyKind::Placeholder(1, crate::term::CONST_SLOT))?;
        let const_self = tys.mk_list(&[placeholder])?;
        for (name, args) in [
            ("Tuple", extra), ("Sized", extra), ("Copy", extra),
            ("PointeeSized", invalid), ("PointeeSized", const_self),
        ] {
            let mut solver = Solver::new_in(alloc);
            let mut reads = Vec::new_in(alloc);
            let env = solver.env(&mut tys, &world, &[], &mut reads)?;
            let pred = Pred::Trait { trait_: def_of("trait", name), args, polarity: Polarity::Positive };
            let goal = Goal { env, pred, bound: 0 };
            assert!(matches!(
                solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads),
                Err(Stop::Error(SolveError::Malformed(_)))
            ));
        }
        Ok(())
    }

    #[test]
    fn union_heads_retains_ambiguous_buckets_and_flexible_targets() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = crate::testing::tys::TestTys::new();
        let a = tys.mk(TyKind::Bool)?;
        let b = tys.mk(TyKind::Char)?;
        let c = tys.mk(TyKind::Slice(a))?;
        let d = tys.mk(TyKind::Slice(b))?;
        let Some(heads) = union_heads(&tys, &[a, c, b, d], alloc) else {
            panic!("expected rigid union heads");
        };
        assert_eq!(heads.get(&Shape::Slice), Some(&[c, d][..]));
        let unknown = tys.fresh(VarKind::Ty)?;
        assert!(union_heads(&tys, &[a, unknown], alloc).is_none());
        let int = tys.fresh(VarKind::Int)?;
        let float = tys.fresh(VarKind::Float)?;
        let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(5), List::EMPTY))?;
        let error = tys.mk(TyKind::Error)?;
        for flexible in [int, float, alias, error] {
            assert!(union_heads(&tys, &[a, flexible], alloc).is_none());
        }
        let pat = tys.mk(TyKind::Pat(b, List::EMPTY))?;
        let Some(heads) = union_heads(&tys, &[b, pat], alloc) else {
            panic!("expected rigid union heads");
        };
        assert_eq!(heads.get(&Shape::Pat), Some(&[pat][..]));
        Ok(())
    }

    #[test]
    fn unsize_parameter_walk_rejects_out_of_range_parameters() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = Scratch::new_in(alloc);
        let mut marked = [false];
        let nodes = [TyKind::Param(0), TyKind::ConstParam(1)];
        let p = Portable { nodes: &nodes, lists: &[] };
        assert!(matches!(
            portable_params(p, &[Ty(0), Ty(1)], &mut marked, &mut scratch),
            Err(Stop::Error(SolveError::Malformed(Malformed::Param { index: 1, args: 1, .. })))
        ));
    }
}
