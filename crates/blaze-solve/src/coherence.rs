//! Coherence (solve.md, "Candidates and how they merge", helper 3): the orphan check and the
//! knowability rules of vendor/rustc_next_trait_solver/src/coherence.rs, the unknowable candidate
//! of solve/assembly/mod.rs, and the overlap check between two impl headers of
//! rustc_trait_selection's traits/coherence.rs (not vendored: ported from memory, said so on
//! each function).
//!
//! Every walk over a term uses an explicit stack (no recursion on a term's depth).
//!
//! Aliases: the reference normalizes each type the orphan checker meets
//! (`lazily_normalize_ty`, `structurally_normalize_ty` in the solver) and only a rigid alias
//! reaches its `ty::Alias` arm. Here a rule cannot evaluate a nested goal while it decides
//! (trait assembly asks [`unknowable`] synchronously), so a non-rigid alias (`Rigid::No`) is
//! checked exactly as the reference checks a rigid one: with a type variable, placeholder or
//! bound type inside, it may become anything (uncovered here, possibly local remotely); without,
//! it is non-local. That is the conservative reading for knowability (it can only add
//! ambiguity: coherence reports "may overlap", never a wrong "disjoint"), and it rejects an
//! impl whose header names a projection that normalizes to a local type
//! (`impl Foreign for <Local as Id>::Out`), which the reference accepts. The goal's self type
//! is already normalized by trait assembly (`TraitGoal::self_ty`).
//!
//! Not ported (named):
//! - `OrphanCheckMode::Compat` (projections with parameters counted as covered): only the
//!   `Proper` mode the solver and `orphan_check` use.
//! - The diagnostics of `OrphanCheckErr`: the list of non-local input types with
//!   `IsFirstInputType`, and `UncoveredTyParams::local_ty` (the second walk with
//!   `search_first_local_ty`). [`Orphan`] carries the verdict and the first uncovered parameter.
//! - The negative-coherence overlap mode (`impl_intersection_has_negative_obligation`, behind
//!   `#[rustc_strict_coherence]` and `with_negative_coherence`): `TraitFlags` has no bit for it.
//! - The leak check and `involves_placeholder` of `overlap`, and its intercrate ambiguity causes.
//! - `impls_are_allowed_to_overlap`'s rule that impls referencing an error may overlap.

use blaze_hash::cap::Set;
use blaze_own::{Alloc, Vec, cap};
use crate::guarded::{Guarded, guard};

use crate::assembly::{Cand, Cx, Goal, Source, Step};
use crate::error::{Limit, Malformed, SolveError, Stop};
use crate::eval::{Answer, Solver};
use crate::facts::{AdtFlags, Ask, Facts, ImplFlags, ImplHeader, ImplPolarity, Log, Portable, Read, TraitFlags};
use crate::fold::{self, Inst, Scratch};
use crate::term::{AliasKind, Certainty, Def, GoalSource, Lang, List, Polarity, Pred, Ty, TyKind, TypingMode, Var, VarKind};
use crate::trait_goals::TraitGoal;
use crate::tys::{Relate, Tys};

/// The rules of this module's candidates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// The goal may hold in a downstream or future upstream crate
    /// (assembly/mod.rs `consider_coherence_unknowable_candidate`).
    Unknowable,
}

/// The most predicates the unknowable candidate's supertrait elaboration holds (rule 18).
const MAX_ELABORATED: usize = 4096;

/// The most rounds `overlap` re-evaluates its pending where-clauses (rule 18). Each round that
/// does not end the loop either binds a variable or settles a goal, so a correct world never
/// comes near it.
const MAX_ROUNDS: u32 = 1 << 16;

/// Whether the orphan check runs relative to this crate or to some other crate
/// (coherence.rs `InCrate`; only `OrphanCheckMode::Proper` for `Local`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InCrate {
    Local,
    Remote,
}

/// How a walk of the trait ref ended (coherence.rs `OrphanCheckEarlyExit`, and `Continue`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Walk {
    /// Every input type was non-local (`ControlFlow::Continue`: `NonLocalInputType`).
    NonLocal,
    /// A local type was reached through fundamental types (`LocalTy`).
    LocalTy,
    /// A type parameter (here: its variable) was reached before any local type
    /// (`UncoveredTyParam`).
    Uncovered(Ty),
}

/// The orphan check's verdict for an impl (coherence.rs `orphan_check_trait_ref`'s result, as
/// rustc_trait_selection's `orphan_check` maps it back to the impl's parameters).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Orphan {
    Ok,
    /// No input type is local or reaches a local type through fundamental types
    /// (`OrphanCheckErr::NonLocalInputType`).
    NotLocal,
    /// The impl's type parameter at this index is reachable before the first local type
    /// (`OrphanCheckErr::UncoveredTyParams`: the first parameter met in the uncovered type).
    UncoveredParam(u32),
    /// A `#[blaze::scoped_impl]` attempted to scope an intrinsic soundness trait
    /// (`Copy`, `Drop`, `DropWith`, `Send`, `Sync`, `Sized`, `Unpin`, `Freeze`) or a
    /// `#[blaze::coherent]` marker trait, which MUST remain globally coherent.
    CoherentTraitNotScopable,
}

/// Whether two impl headers can apply to one type (rustc_trait_selection traits/coherence.rs
/// `overlap`'s answer, with its ambiguity kept apart).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Overlap {
    /// The headers do not unify, or a where-clause of the intersection has no solution.
    Disjoint,
    /// Every where-clause of the intersection holds.
    Overlap,
    /// Some where-clause is ambiguous (a downstream or upstream crate may make it hold): an
    /// overlap for coherence's purposes, reported as "may overlap".
    MayOverlap,
}

/// Why two impls are allowed to overlap (rustc_middle's `ImplOverlapKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Permit {
    /// Both impls are of a `#[marker]` trait.
    Marker,
    /// One impl is a `#[rustc_reservation_impl]`, which overlaps with nothing.
    Reservation,
    /// At least one impl is a `#[blaze::scoped_impl]` of a non-coherent behavioral trait,
    /// which never enters ambient global trait selection and therefore cannot overlap globals.
    ScopedImpl,
}

/// Whether `trait_` (or any transitive supertrait) is an intrinsic soundness trait (`Copy`,
/// `Drop`, `DropWith`, `Send`, `Sync`, `Sized`, `MetaSized`, `PointeeSized`, `Unpin`, `Destruct`,
/// `Freeze`), an auto trait or explicitly marked `#[blaze::coherent]`: these stay globally coherent
/// and can never be scoped via `with` or `#[blaze::scoped_impl]`.
///
/// Note: `Sized` / `MetaSized` / `PointeeSized` are checked on `trait_` directly (not on
/// supertraits) so ordinary behavioral traits declaring `trait MyOrd: Sized` remain scopable.
pub fn is_coherent_or_intrinsic<F: Facts, L: Log + ?Sized>(
    ask: &Ask<'_, F>,
    reads: &mut L,
    trait_: Def,
) -> Result<bool, Stop> {
    const MAX_SUPERTRAITS: usize = 64;
    let mut stack = [trait_; MAX_SUPERTRAITS];
    let mut seen = [trait_; MAX_SUPERTRAITS];
    let mut sp = 1usize;
    let mut seen_len = 1usize;
    while sp > 0 {
        sp -= 1;
        let cur = *stack.get(sp).ok_or(SolveError::Limit(Limit::Walk))?;
        let def = ask.trait_def(reads, cur)?;
        if def.flags.has(TraitFlags::COHERENT) || def.flags.has(TraitFlags::AUTO) {
            return Ok(true);
        }
        let is_intrinsic_lang = match def.lang {
            Some(
                Lang::Copy | Lang::Drop | Lang::Destruct | Lang::Send | Lang::Sync | Lang::Unpin,
            ) => true,
            Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized) => cur == trait_,
            None
            | Some(
                Lang::Clone | Lang::Fn | Lang::FnMut | Lang::FnOnce | Lang::FnOnceOutput
                | Lang::FnPtrTrait | Lang::Tuple | Lang::Pointee | Lang::Metadata | Lang::DynMetadata
                | Lang::DiscriminantKind | Lang::Discriminant | Lang::Unsize | Lang::CoerceUnsized
                | Lang::DispatchFromDyn | Lang::PhantomData | Lang::OwnedBox | Lang::ManuallyDrop
                | Lang::Future | Lang::FutureOutput | Lang::AsyncFn | Lang::AsyncFnMut
                | Lang::AsyncFnOnce | Lang::AsyncFnOnceOutput | Lang::CallOnceFuture
                | Lang::CallRefFuture | Lang::From | Lang::Enum | Lang::UnitEnum | Lang::TryAsDyn
                | Lang::PartialEq | Lang::Eq | Lang::Hash | Lang::Debug,
            ) => false,
        };
        if is_intrinsic_lang {
            return Ok(true);
        }
        for &sup in def.supertraits {
            let Pred::Trait { trait_: sup_tr, args, polarity: Polarity::Positive } = sup else { continue };
            if args.len == 0 {
                return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
            }
            // `Super<Item: Copy>` also implies a bound on the projection, not on Self.
            let p = def.portable;
            let Some(&self_ty) = p.lists.get(crate::index(args.start)..)
                .and_then(|tail| tail.get(..crate::index(args.len)))
                .and_then(|args| args.first())
            else {
                return Err(Stop::Error(SolveError::Malformed(Malformed::PortableIndex {
                    node: args.start.saturating_add(args.len - 1), len: u32::try_from(p.lists.len()).unwrap_or(u32::MAX),
                })));
            };
            let Some(&kind) = p.nodes.get(crate::index(self_ty.0)) else {
                return Err(Stop::Error(SolveError::Malformed(Malformed::PortableIndex {
                    node: self_ty.0, len: u32::try_from(p.nodes.len()).unwrap_or(u32::MAX),
                })));
            };
            let visited = seen.get(..seen_len).ok_or(SolveError::Limit(Limit::Walk))?;
            if kind != TyKind::Param(0) || visited.contains(&sup_tr) {
                continue;
            }
            *seen.get_mut(seen_len).ok_or(SolveError::Limit(Limit::Walk))? = sup_tr;
            seen_len += 1;
            *stack.get_mut(sp).ok_or(SolveError::Limit(Limit::Walk))? = sup_tr;
            sp += 1;
        }
    }
    Ok(false)
}

/// The term is a type variable, placeholder or bound type somewhere inside
/// (`has_type_flags(HAS_TY_PLACEHOLDER | HAS_TY_BOUND | HAS_TY_INFER)` in coherence.rs
/// `OrphanChecker::visit_ty`'s alias arm). Region and const variables do not count.
fn has_ty_var<T: Tys>(
    tys: &T,
    work: &mut cap::Vec<(Ty, u32)>,
    t: Ty,
    fuel: &mut fold::WalkFuel,
) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    let mut found = false;
    fold::visit_with_fuel(tys, work, t, fuel, |_, k, depth| {
        if found {
            return Ok(false);
        }
        // A slot owned by an inner binder cannot make the alias normalize
        // to a caller's type variable. Const slots share the same IR kinds.
        found = !crate::term::is_const(k)
            && (matches!(k, TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Int | VarKind::Float, .. })
                | TyKind::Placeholder(..))
                || matches!(k, TyKind::Bound(d, _) if d >= depth));
        Ok(!found)
    })?;
    Ok(found)
}

/// Walks the trait ref `self_ty: trait<args[1..]>` in generic order, preorder, the way
/// coherence.rs `OrphanChecker` (`visit_ty`, `visit_region`, `visit_const`) visits it, with an
/// explicit stack. `stack` is left as it was found.
fn orphan_walk<T: Tys, F: Facts, L: Log + ?Sized>(
    tys: &T,
    ask: &Ask<'_, F>,
    reads: &mut L,
    buffers: &mut Guarded<'_, (cap::Vec<Ty>, cap::Vec<(Ty, u32)>)>,
    self_ty: Ty,
    args: List,
    in_crate: InCrate,
) -> Result<Walk, Stop> {
    let alloc = buffers.1;
    let (stack, work) = &mut buffers.0;
    let base = stack.len();
    let r = with alloc = alloc {
        orphan_walk_inner(tys, ask, reads, stack, work, base, self_ty, args, in_crate)
    };
    stack.truncate(base);
    r
}

fn orphan_walk_inner<T: Tys, F: Facts, L: Log + ?Sized>(
    tys: &T,
    ask: &Ask<'_, F>,
    reads: &mut L,
    stack: &mut cap::Vec<Ty>,
    work: &mut cap::Vec<(Ty, u32)>,
    base: usize,
    self_ty: Ty,
    args: List,
    in_crate: InCrate,
) -> Result<Walk, Stop> using alloc: Alloc<'_> {
    // Charge before expanding each batch. A wide fundamental ADT can leave
    // siblings pending at every level, even when the input is a small DAG.
    let mut fuel = fold::WalkFuel(fold::MAX_WALK);
    let initial = crate::index(args.len.max(1));
    fuel.charge(initial)?;
    stack.try_reserve(initial).map_err(SolveError::Allocation)?;
    for i in (1..args.len).rev() {
        stack.push(tys.list_get(args, i));
    }
    stack.push(self_ty);
    while stack.len() > base {
        let Some(t) = stack.pop() else { break };
        let t = tys.shallow_resolve(t);
        let k = tys.kind(t);
        let local = |reads: &mut L, d: Def| -> Result<bool, Stop> {
            match in_crate {
                // `def_id_is_local`: remotely nothing is local.
                InCrate::Local => ask.is_local(reads, d),
                InCrate::Remote => Ok(false),
            }
        };
        // A type variable: uncovered here, possibly local in the remote crate.
        let var_exit = match in_crate {
            InCrate::Local => Walk::Uncovered(t),
            InCrate::Remote => Walk::LocalTy,
        };
        match k {
            // `visit_region` and `visit_const`: ignored.
            TyKind::ReStatic
            | TyKind::ReParam(_)
            | TyKind::ReErased
            | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..)
            | TyKind::ConstValue(..)
            | TyKind::ConstParam(_)
            | TyKind::Infer(Var { kind: VarKind::Region | VarKind::Const, .. })
            | TyKind::Alias(_, AliasKind::Const, ..) => {}
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::FnPtr(..)
            | TyKind::Array(..)
            | TyKind::Slice(_)
            | TyKind::Pat(..)
            | TyKind::RawPtr(..)
            | TyKind::Never
            | TyKind::Tuple(_)
            | TyKind::Record(..)
            | TyKind::Union(_) => {}
            // The reference panics: the orphan check expects only inference variables.
            TyKind::Param(index) => {
                let at = core::panic::Location::caller();
                return Err(Stop::Error(SolveError::Malformed(Malformed::Param { index, args: 0, head: None, at, goal: None })));
            }
            TyKind::Placeholder(..) | TyKind::Bound(..) if crate::term::is_const(k) => {}
            TyKind::Placeholder(..) | TyKind::Bound(..) | TyKind::Infer(_) => return Ok(var_exit),
            // A rigid alias (and, here, a non-rigid one: see the module doc) may normalize to
            // anything: with a type variable inside, to that variable.
            TyKind::Alias(..) => {
                if has_ty_var(tys, work, t, &mut fuel)? {
                    return Ok(var_exit);
                }
                // Otherwise non-local, opaque types included (they hide their hidden type).
            }
            // Fundamental types: look inside.
            TyKind::Ref(_, pointee, _) | TyKind::OutRef(_, pointee) => {
                fuel.charge(1)?;
                stack.try_push(pointee).map_err(|e| SolveError::Allocation(e.why))?;
            }
            TyKind::Adt(d, l) => {
                if local(reads, d)? {
                    return Ok(Walk::LocalTy);
                }
                let flags = ask.adt(reads, d)?.flags;
                if flags.has(AdtFlags::FUNDAMENTAL) {
                    if flags.has(AdtFlags::BOX) {
                        // `Box<T, A>`: only `T` (the `OwnedBox` lang item's special case).
                        if l.len > 0 {
                            fuel.charge(1)?;
                            stack.try_push(tys.list_get(l, 0)).map_err(|e| SolveError::Allocation(e.why))?;
                        }
                    } else {
                        fuel.charge(crate::index(l.len))?;
                        stack.try_reserve(crate::index(l.len)).map_err(SolveError::Allocation)?;
                        for i in (0..l.len).rev() {
                            stack.push(tys.list_get(l, i));
                        }
                    }
                }
            }
            TyKind::Foreign(d) => {
                if local(reads, d)? {
                    return Ok(Walk::LocalTy);
                }
            }
            TyKind::Dynamic(l, _) => {
                if l.len > 0 {
                    if let TyKind::ExTrait(principal, _) = tys.kind(tys.list_get(l, 0)) {
                        if local(reads, principal)? {
                            return Ok(Walk::LocalTy);
                        }
                    }
                }
            }
            TyKind::Error => return Ok(Walk::LocalTy),
            TyKind::Canonical(at) => {
                return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at })));
            }
            // `unreachable!("unnameable type in coherence")` in the reference; existential
            // predicates are never a generic argument.
            TyKind::FnDef(..) | TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => {
                return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
            }
        }
    }
    Ok(Walk::NonLocal)
}

/// Whether every impl that could apply to `self_ty: trait_<args[1..]>` is known to this crate
/// (coherence.rs `trait_ref_is_knowable`, with blaze's sealed-trait rule; `true` is
/// `Ok(())`, `false` either `Conflict`).
fn trait_ref_is_knowable<T: Tys, F: Facts, L: Log + ?Sized>(
    tys: &T,
    ask: &Ask<'_, F>,
    reads: &mut L,
    alloc: Alloc<'_>,
    trait_: Def,
    self_ty: Ty,
    args: List,
) -> Result<bool, Stop> {
    let mut buffers = guard((cap::Vec::<Ty>::new(), cap::Vec::<(Ty, u32)>::new()), alloc);
    let def = ask.trait_def(reads, trait_)?;
    // blaze: a sealed trait has no downstream or cousin implementor.
    if !def.flags.has(TraitFlags::SEALED)
        && orphan_walk(tys, ask, reads, &mut buffers, self_ty, args, InCrate::Remote)? == Walk::LocalTy
    {
        // `Conflict::Downstream`.
        return Ok(false);
    }
    // `trait_ref_is_local_or_fundamental`.
    if ask.is_local(reads, trait_)? || def.flags.has(TraitFlags::FUNDAMENTAL) {
        return Ok(true);
    }
    // A remote non-fundamental trait: knowable only where this crate is an owner, else
    // `Conflict::Upstream`.
    Ok(orphan_walk(tys, ask, reads, &mut buffers, self_ty, args, InCrate::Local)? == Walk::LocalTy)
}

/// The unknowable candidate (solve/assembly/mod.rs `assemble_and_evaluate_candidates`'s
/// coherence branch and `consider_coherence_unknowable_candidate`): in `TypingMode::Coherence`,
/// when the trait ref is not knowable, push one candidate whose step is [`Rule::Unknowable`]
/// and answer `true`: the caller assembles nothing else, as the reference returns early.
///
/// Called before any other candidate, with the self type resolved and normalized; in any other
/// mode it answers `false` and pushes nothing.
///
/// The reference returns early only when the candidate's probe succeeds: a supertrait goal
/// with no solution makes it fall through to the other candidates. Here the decision is made
/// before the probe, so such a goal has no candidate (no solution). The two differ only where
/// an impl of the trait applies to a type its supertrait does not hold for, which the impl's
/// own well-formedness check refuses.
pub fn unknowable<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, g: TraitGoal, out: &mut blaze_own::cap::Vec<Cand>) -> Result<bool, Stop> {
    if cx.mode != TypingMode::Coherence {
        return Ok(false);
    }
    let alloc = cx.alloc;
    if trait_ref_is_knowable(&*cx.tys, &cx.ask, &mut *cx.reads, alloc, g.trait_, g.self_ty, g.args)? {
        return Ok(false);
    }
    let mut cand = Cand::new(Source::CoherenceUnknowable, crate::assembly::Rule::Coherence(Rule::Unknowable));
    cand.a = g.self_ty;
    cand.d = g.trait_;
    cx.push_candidate(out, cand)?;
    Ok(true)
}

/// A candidate's step for this module's rules.
///
/// `Rule::Unknowable` (assembly/mod.rs `consider_coherence_unknowable_candidate`): the goal's
/// trait ref is elaborated (`elaborate::elaborate`, every supertrait clause transitively, each
/// once) and every clause but the goal itself is added as a `Misc` goal, since a supertrait may
/// still be provably unimplemented. A negative predicate entails no positive supertraits.
pub fn step<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    match (rule, stage) {
        (Rule::Unknowable, 0) => {
            let Pred::Trait { args, polarity, .. } = cx.goal.pred else {
                return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
            };
            if args.len == 0 {
                return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
            }
            if polarity == Polarity::Negative {
                return Ok(Step::Done(Certainty::Ambiguous));
            }
            let mut items = cx.list_small(args)?;
            *items.as_mut_slice().first_mut().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))? = cand.a;
            let args = cx.mk_list(items.as_slice())?;
            let root = Pred::Trait { trait_: cand.d, args, polarity };
            let mut seen = guard(Set::<Pred>::new(), cx.alloc);
            let mut queue = guard(cap::Vec::<Pred>::new(), cx.alloc);
            with alloc = cx.alloc {
                seen.0.try_insert(root).map_err(|e| SolveError::Allocation(e.why))?;
                queue.0.try_push(root).map_err(|e| SolveError::Allocation(e.why))?;
            }
            let mut i = 0;
            while let Some(&p) = queue.0.get(i) {
                i += 1;
                let Pred::Trait { trait_, args, polarity: Polarity::Positive } = p else { continue };
                let def = cx.trait_def(trait_)?;
                for &s in def.supertraits {
                    let q = cx.import_pred(def.portable, s, args)?;
                    let inserted = with alloc = cx.alloc {
                        seen.0.try_insert(q).map_err(|e| SolveError::Allocation(e.why))?
                    };
                    if !inserted {
                        continue;
                    }
                    if queue.0.len() >= MAX_ELABORATED {
                        return Err(Stop::Error(SolveError::Limit(Limit::Table)));
                    }
                    with alloc = cx.alloc { queue.0.try_push(q).map_err(|e| SolveError::Allocation(e.why))?; }
                }
            }
            for &q in queue.0.iter().skip(1) {
                cx.add(GoalSource::Misc, q)?;
            }
            Ok(Step::Done(Certainty::Ambiguous))
        }
        (Rule::Unknowable, _) => Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred()))),
    }
}

/// Fresh variables for an impl's generics. Regions occupy a prefix of their own.
/// The following type/const slots keep their portable numbering, with a const variable
/// wherever the impl's own terms name `ConstParam(i)`.
///
/// It takes the header, never a bare table: a record's table is shared (the world answers each
/// record in one table that holds every item built so far), so a scan of the whole table read
/// another item's `ConstParam(i)` as this impl's, and made the impl's type parameter `i` a
/// const as soon as such an item had been built: the result of checking a body depended on
/// what was checked before it (tests/front2_order.rs in blaze-ladder).
pub fn fresh_for<'a, T: Tys>(tys: &mut T, s: &mut Scratch<'_>, h: &ImplHeader<'_>, alloc: Alloc<'a>) -> Result<Vec<Ty, Alloc<'a>>, SolveError> {
    let (regions, is_const) = impl_params(s, h, alloc)?;
    let mut v = Vec::try_with_capacity_in(crate::index(h.generics), alloc).map_err(SolveError::Allocation)?;
    for kind in param_kinds(regions, &is_const.0) {
        v.push(tys.fresh(kind)?);
    }
    Ok(v)
}

fn param_kinds(regions: u32, is_const: &[bool]) -> impl Iterator<Item = VarKind> + '_ {
    (0..regions).map(|_| VarKind::Region).chain(
        is_const.iter().map(|&c| if c { VarKind::Const } else { VarKind::Ty }),
    )
}

pub(crate) fn fresh_args<'a, T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    h: &ImplHeader<'_>,
    alloc: Alloc<'a>,
) -> Result<crate::assembly::SmallTys<'a>, SolveError> {
    let (regions, is_const) = impl_params(s, h, alloc)?;
    let mut args = crate::assembly::SmallTys::new_with_len(crate::index(h.generics), alloc)?;
    for (slot, kind) in args.as_mut_slice().iter_mut().zip(param_kinds(regions, &is_const.0)) {
        *slot = tys.fresh(kind)?;
    }
    Ok(args)
}

/// [`fresh_for`] for the impl `impl_`, its parameter sorts found once per solver: kept in
/// `s` by the impl and its header's digest (an impl met as a candidate of many questions
/// walked its whole header each time: `fresh_for` was 7.9% of a `blaze run`, runner 2's
/// sample of 2026-11-16). An impl of more than 64 parameters is walked each time.
pub(crate) fn fresh_for_impl<'a, T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    impl_: Def,
    h: &ImplHeader<'_>,
    alloc: Alloc<'a>,
) -> Result<crate::assembly::SmallTys<'a>, SolveError> {
    if h.generics > 64 {
        return fresh_args(tys, s, h, alloc);
    }
    let (mask, regions) = match s.param_layout(impl_, h.digest) {
        Some(m) => m,
        None => {
            let mut m = 0u64;
            let (regions, is_const) = impl_params(s, h, alloc)?;
            for (i, c) in is_const.0.iter().copied().enumerate() {
                if c {
                    m |= 1 << (crate::index(regions) + i);
                }
            }
            s.keep_param_layout(impl_, h.digest, (m, regions))?;
            (m, regions)
        }
    };
    let mut v = crate::assembly::SmallTys::new_with_len(crate::index(h.generics), alloc)?;
    for (i, slot) in v.as_mut_slice().iter_mut().enumerate() {
        let kind = if i < crate::index(regions) {
            VarKind::Region
        } else if (mask >> i) & 1 == 1 {
            VarKind::Const
        } else {
            VarKind::Ty
        };
        *slot = tys.fresh(kind)?;
    }
    Ok(v)
}

/// Region prefix length and const marks relative to the remaining slots.
fn impl_params<'a>(s: &mut Scratch<'_>, h: &ImplHeader<'_>, alloc: Alloc<'a>) -> Result<(u32, Guarded<'a, cap::Vec<bool>>), SolveError> {
    if h.generics > crate::canon::MAX_VARS {
        return Err(SolveError::Limit(Limit::Arena));
    }
    // An empty binder column means all zero. A truncated nonempty column
    // must not silently turn a higher-ranked obligation into a free one.
    if h.args.len == 0 || (!h.where_clause_bounds.is_empty() && h.where_clause_bounds.len() != h.where_clauses.len()) {
        return Err(SolveError::Malformed(crate::error::bad_pred()));
    }
    let p = h.portable;
    let (scratch_alloc, roots, work) = s.params_buffers();
    roots.clear();
    let room = |used: usize, extra: usize| {
        if extra > fold::MAX_WALK.saturating_sub(used) {
            Err(SolveError::Limit(Limit::Walk))
        } else {
            Ok(())
        }
    };
    let list = |l: List, roots: &mut cap::Vec<Ty>| -> Result<(), SolveError> {
        if l.len == 0 {
            return Ok(());
        }
        room(roots.len(), crate::index(l.len))?;
        let len = u32::try_from(p.lists.len()).unwrap_or(u32::MAX);
        let bad = || SolveError::Malformed(Malformed::PortableIndex {
            node: l.start.max(len), len,
        });
        let end = l.start.checked_add(l.len).ok_or_else(bad)?;
        let slice = p.lists.get(crate::index(l.start)..crate::index(end)).ok_or_else(bad)?;
        with alloc = scratch_alloc { roots.try_extend_from_slice(slice).map_err(SolveError::Allocation)?; }
        Ok(())
    };
    list(h.args, roots)?;
    room(0, h.where_clauses.len())?;
    for c in h.where_clauses {
        match *c {
            Pred::Trait { args, .. } | Pred::HostEffect { args, .. } | Pred::ConstHolds { args, .. } => list(args, roots)?,
            Pred::ForFields { container, args_after_self, .. } => {
                room(roots.len(), 1)?;
                with alloc = scratch_alloc { roots.try_push(container).map_err(|e| SolveError::Allocation(e.why))?; }
                list(args_after_self, roots)?;
            }
            Pred::Projection { alias: a, term: b }
            | Pred::NormalizesTo { alias: a, term: b }
            | Pred::TypeOutlives { ty: a, region: b }
            | Pred::RegionOutlives { a, b }
            | Pred::Subtype { a, b }
            | Pred::Coerce { a, b }
            | Pred::ConstArgHasType { ct: a, ty: b } => {
                room(roots.len(), 2)?;
                with alloc = scratch_alloc { roots.try_extend_from_slice(&[a, b]).map_err(SolveError::Allocation)?; }
            }
            Pred::WellFormed(a) | Pred::ConstEvaluatable(a) => {
                room(roots.len(), 1)?;
                with alloc = scratch_alloc { roots.try_push(a).map_err(|e| SolveError::Allocation(e.why))?; }
            }
            Pred::DynCompatible(_) => {}
            Pred::Eq { .. } => return Err(SolveError::Malformed(crate::error::bad_pred())),
        }
    }
    room(roots.len(), h.assoc.len())?;
    with alloc = scratch_alloc {
        for item in h.assoc.iter().filter(|a| a.own_generics == 0) {
            roots.try_push(item.value).map_err(|e| SolveError::Allocation(e.why))?;
        }
    }
    let mut is_const = with alloc = alloc {
        guard(cap::Vec::try_from_elem(false, crate::index(h.generics)).map_err(SolveError::Allocation)?, alloc)
    };
    // A GAT can extend either namespace. Each value must fit its combined
    // arity, and only the excess over its own slots constrains the impl.
    let check = |arity: u32, lifetimes: u32, terms: u32| {
        let available = arity.saturating_sub(lifetimes);
        if lifetimes > arity || terms > available {
            let (index, args) = if lifetimes > arity { (lifetimes - 1, arity) } else { (terms - 1, available) };
            return Err(SolveError::Malformed(Malformed::Param {
                index, args, head: None, at: core::panic::Location::caller(), goal: None,
            }));
        }
        Ok(available)
    };
    let mut regions = 0u32;
    let mut required = 0u32;
    let mut scan = |xs: &[Ty], own: u32, marks: &mut [bool]| {
        let mut lifetimes = 0u32;
        let mut terms = 0u32;
        let classify = |k: TyKind| {
            if let TyKind::ReParam(i) = k {
                lifetimes = lifetimes.max(i.saturating_add(1));
            }
            if let TyKind::Param(i) | TyKind::ConstParam(i) = k {
                terms = terms.max(i.saturating_add(1));
            }
            if let TyKind::ConstParam(i) = k { Some(i) } else { None }
        };
        with alloc = scratch_alloc { crate::builtin::params_reached(p, xs, classify, marks, work) }?;
        check(crate::error::row(marks.len())?, lifetimes, terms)?;
        regions = regions.max(lifetimes.saturating_sub(own));
        required = required.max(terms.saturating_sub(own));
        Ok::<(), SolveError>(())
    };
    scan(roots, 0, is_const.0.as_mut_slice())?;
    // A GAT's parameters follow the impl's. Check each value against its
    // own arity, retaining only marks for the enclosing impl's slots.
    for item in h.assoc.iter().filter(|a| a.own_generics != 0) {
        if item.own_generics > crate::canon::MAX_VARS - h.generics {
            return Err(SolveError::Limit(Limit::Arena));
        }
        let arity = crate::index(h.generics + item.own_generics);
        if arity > is_const.0.len() {
            with alloc = alloc { is_const.0.try_resize(arity, false).map_err(SolveError::Allocation)?; }
        }
        let marks = is_const.0.get_mut(..arity).ok_or(SolveError::Limit(Limit::Arena))?;
        scan(&[item.value], item.own_generics, marks)?;
    }
    let available = check(h.generics, regions, required)?;
    is_const.0.truncate(crate::index(available));
    Ok((regions, is_const))
}

/// The portable list `l` of `p`, imported with `args`; a parameter past `args` names the
/// caller's line.
#[track_caller]
fn import_list<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, p: Portable<'_>, l: List, args: &[Ty], _alloc: Alloc<'_>) -> Result<List, SolveError> {
    let site = core::panic::Location::caller();
    fold::import_list_at(tys, s, p, l, Inst { args, bound: &[] }, site)
}


/// An impl header's trait arguments with fresh variables for its generics
/// (`fresh_impl_header`'s trait ref), and the variables.
fn fresh_header<'a, T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    h: &ImplHeader<'_>,
    alloc: Alloc<'a>,
) -> Result<(crate::assembly::SmallTys<'a>, List), SolveError> {
    let vars = fresh_args(tys, s, h, alloc)?;
    let args = import_list(tys, s, h.portable, h.args, vars.as_slice(), alloc)?;
    Ok((vars, args))
}

/// The orphan check of an impl (rustc_trait_selection traits/coherence.rs `orphan_check`, not
/// vendored, from memory, over the vendored coherence.rs `orphan_check_trait_ref` with
/// `InCrate::Local { mode: Proper }`): an impl of a local trait is always allowed; else the
/// impl's parameters become fresh variables and its trait ref is walked, and an uncovered
/// variable is mapped back to the first impl parameter met in it (`UncoveredTyParamCollector`).
/// Leaves `tys` as it found it.
pub fn orphan_check<T: Tys, F: Facts>(
    tys: &mut T, facts: &Ask<'_, F>, reads: &mut impl Log, impl_: Def,
) -> Result<Orphan, Stop> using alloc: Alloc<'_> {
    let h = facts.impl_header(reads, impl_)?;
    if h.flags.has(ImplFlags::SCOPED) {
        if is_coherent_or_intrinsic(facts, reads, h.trait_)? {
            return Ok(Orphan::CoherentTraitNotScopable);
        }
        // Scoped behavioral impls are never global ambient defaults, so they bypass orphan rules.
        return Ok(Orphan::Ok);
    }
    // "If the *trait* is local to the crate, ok."
    if facts.is_local(reads, h.trait_)? {
        return Ok(Orphan::Ok);
    }
    let snap = tys.snapshot();
    let r = orphan_check_inner(tys, facts, reads, &h, alloc);
    tys.rollback_to(snap);
    r
}

fn orphan_check_inner<T: Tys, F: Facts>(
    tys: &mut T,
    facts: &Ask<'_, F>,
    reads: &mut impl Log,
    h: &ImplHeader<'_>,
    alloc: Alloc<'_>,
) -> Result<Orphan, Stop> {
    let mut s = Scratch::new_in(alloc);
    let (vars, args) = fresh_header(tys, &mut s, h, alloc)?;
    if args.len == 0 {
        return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
    }
    let self_ty = tys.list_get(args, 0);
    // Foreign auto traits require a local nominal self type (E0321).
    // Fundamental wrappers only transfer locality for ordinary traits.
    if facts.trait_def(reads, h.trait_)?.flags.has(TraitFlags::AUTO) {
        if let TyKind::Adt(def, _) | TyKind::Foreign(def) = tys.kind(self_ty) {
            if facts.is_local(reads, def)? {
                return Ok(Orphan::Ok);
            }
        }
        return Ok(Orphan::NotLocal);
    }
    let mut buffers = guard((cap::Vec::<Ty>::new(), cap::Vec::<(Ty, u32)>::new()), alloc);
    match orphan_walk(&*tys, facts, reads, &mut buffers, self_ty, args, InCrate::Local)? {
        Walk::LocalTy => Ok(Orphan::Ok),
        Walk::NonLocal => Ok(Orphan::NotLocal),
        Walk::Uncovered(t) => {
            // Param(i) counts type and const arguments only, even when the
            // impl's fresh substitutions begin with lifetime variables.
            let vars = vars.as_slice();
            let prefix = vars.partition_point(|&v| crate::term::is_region(tys.kind(v)));
            let params = vars.get(prefix..).ok_or(SolveError::Limit(Limit::Arena))?;
            let mut first = None;
            let (_, work) = &mut buffers.0;
            with alloc = alloc {
                fold::visit_cap(&*tys, work, t, |x, k| {
                    if first.is_some() {
                        return false;
                    }
                    if let TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Int | VarKind::Float, .. }) = k {
                        first = params.iter().position(|&v| v == x);
                    }
                    true
                })?;
            }
            match first {
                Some(i) => Ok(Orphan::UncoveredParam(crate::error::row(i)?)),
                // An uncovered term holds a variable, and the only variables are the impl's.
                None => Err(Stop::Error(SolveError::Malformed(Malformed::Param {
                    index: u32::MAX,
                    args: crate::error::row(params.len())?,
                    head: None,
                    at: core::panic::Location::caller(),
                    goal: None,
                }))),
            }
        }
    }
}

/// Whether impls `a` and `b` overlap (rustc_trait_selection traits/coherence.rs `overlap`, not
/// vendored, from memory, in its stable mode): both headers are instantiated with fresh
/// variables (`fresh_impl_header`), their trait refs equated (`equate_impl_headers`; a
/// non-rigid alias becomes a `Projection` goal as `Cx::eq` makes one), then in
/// `TypingMode::Coherence` and the empty param env every resulting goal and every where-clause
/// of both impls is evaluated to a fixpoint (`impl_intersection_has_impossible_obligation`
/// through `try_evaluate_obligations`): any goal with no solution makes them disjoint; all
/// holding is an overlap; goals left ambiguous are "may overlap", which coherence counts as an
/// overlap.
///
/// Polarity does not enter: a positive and a negative impl of one header overlap (E0751), and
/// whether an overlap is allowed (marker traits, reservation impls) is [`permitted`]'s. Impls of
/// two different traits are disjoint. Each where-clause retains its own binder count.
/// Leaves `tys` as it found it.
pub fn overlap<'a, T: Tys, F: Facts>(
    solver: &mut Solver<'a>,
    tys: &mut T,
    facts: &F,
    reads: &mut Vec<Read, Alloc<'a>>,
    a: Def,
    b: Def,
) -> Result<Overlap, Stop> {
    let snap = tys.snapshot();
    let r = overlap_inner(solver, tys, facts, reads, a, b);
    tys.rollback_to(snap);
    r
}

fn overlap_inner<'a, T: Tys, F: Facts>(
    solver: &mut Solver<'a>,
    tys: &mut T,
    facts: &F,
    reads: &mut Vec<Read, Alloc<'a>>,
    a: Def,
    b: Def,
) -> Result<Overlap, Stop> {
    let alloc = solver.alloc();
    let ask = Ask::new(facts);
    let ha = ask.impl_header(reads, a)?;
    let hb = ask.impl_header(reads, b)?;
    if ha.trait_ != hb.trait_ {
        return Ok(Overlap::Disjoint);
    }
    let mut s = Scratch::new_in(alloc);
    let (va, la) = fresh_header(tys, &mut s, &ha, alloc)?;
    let (vb, lb) = fresh_header(tys, &mut s, &hb, alloc)?;
    if la.len == 0 || la.len != lb.len {
        return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
    }
    let mut goals = guard(cap::Vec::<(Pred, u32)>::new(), alloc);
    let mut deferred: Vec<(Ty, Ty), Alloc<'a>> = Vec::new_in(alloc);
    for i in 0..la.len {
        let (x, y) = (tys.list_get(la, i), tys.list_get(lb, i));
        if !tys.unify(x, y, Relate::Lazy, &mut deferred)? {
            return Ok(Overlap::Disjoint);
        }
        // As `Cx::eq`: each deferred non-rigid alias is `Projection { alias, term: fresh }` and
        // `fresh` relates with the other side.
        while let Some((alias, other)) = deferred.pop() {
            let kind = if matches!(tys.kind(alias), TyKind::Alias(_, AliasKind::Const, ..)) {
                VarKind::Const
            } else {
                VarKind::Ty
            };
            let fresh = tys.fresh(kind)?;
            with alloc = alloc {
                goals.0.try_push((Pred::Projection { alias, term: fresh }, 0))
                    .map_err(|e| SolveError::Allocation(e.why))?;
            }
            if !tys.unify(fresh, other, Relate::Lazy, &mut deferred)? {
                return Ok(Overlap::Disjoint);
            }
        }
    }
    for (i, &wc) in ha.where_clauses.iter().enumerate() {
        let bound = ha.where_clause_bounds.get(i).copied().unwrap_or(0);
        let pred = crate::assembly::import_pred(tys, &mut s, ha.portable, wc, va.as_slice())?;
        with alloc = alloc { goals.0.try_push((pred, bound)).map_err(|e| SolveError::Allocation(e.why))?; }
    }
    for (i, &wc) in hb.where_clauses.iter().enumerate() {
        let bound = hb.where_clause_bounds.get(i).copied().unwrap_or(0);
        let pred = crate::assembly::import_pred(tys, &mut s, hb.portable, wc, vb.as_slice())?;
        with alloc = alloc { goals.0.try_push((pred, bound)).map_err(|e| SolveError::Allocation(e.why))?; }
    }
    let env = solver.env(tys, facts, &[], reads)?;
    let mut pending = goals;
    let mut next = guard(cap::Vec::<(Pred, u32)>::new(), alloc);
    for _ in 0..MAX_ROUNDS {
        let bound_before = tys.bindings_len();
        next.0.clear();
        for &(pred, bound) in pending.0.iter() {
            match solver.evaluate(tys, facts, TypingMode::Coherence, Goal { env, pred, bound }, reads)? {
                Answer::No => return Ok(Overlap::Disjoint),
                Answer::Yes => {}
                Answer::Maybe(_) => with alloc = alloc {
                    next.0.try_push((pred, bound)).map_err(|e| SolveError::Allocation(e.why))?;
                },
            }
        }
        if next.0.is_empty() {
            return Ok(Overlap::Overlap);
        }
        // No goal settled and nothing was bound: evaluating again gives the same answers.
        if next.0.len() == pending.0.len() && tys.bindings_len() == bound_before {
            return Ok(Overlap::MayOverlap);
        }
        core::mem::swap(&mut pending, &mut next);
    }
    Err(Stop::Error(SolveError::Limit(Limit::Rounds)))
}

/// Whether impls `a` and `b` may overlap without a coherence error (rustc_middle's
/// `TyCtxt::impls_are_allowed_to_overlap`, not vendored, from memory): a reservation impl
/// overlaps with anything; a positive and a negative impl never; two impls of a `#[marker]`
/// trait of one polarity may. `None`: an overlap of the two is an error.
pub fn permitted<F: Facts>(ask: &Ask<'_, F>, reads: &mut impl Log, a: Def, b: Def) -> Result<Option<Permit>, Stop> {
    let ha = ask.impl_header(reads, a)?;
    let hb = ask.impl_header(reads, b)?;
    match (ha.polarity, hb.polarity) {
        (ImplPolarity::Reservation, _) | (_, ImplPolarity::Reservation) => return Ok(Some(Permit::Reservation)),
        (ImplPolarity::Positive, ImplPolarity::Negative) | (ImplPolarity::Negative, ImplPolarity::Positive) => return Ok(None),
        (ImplPolarity::Positive, ImplPolarity::Positive) | (ImplPolarity::Negative, ImplPolarity::Negative) => {}
    }
    if (ha.flags.has(ImplFlags::SCOPED) || hb.flags.has(ImplFlags::SCOPED))
        && !is_coherent_or_intrinsic(ask, reads, ha.trait_)?
        && !is_coherent_or_intrinsic(ask, reads, hb.trait_)?
    {
        return Ok(Some(Permit::ScopedImpl));
    }
    let marker_a = ask.trait_def(reads, ha.trait_)?.flags.has(TraitFlags::MARKER);
    let marker_b = ask.trait_def(reads, hb.trait_)?.flags.has(TraitFlags::MARKER);
    Ok(if marker_a && marker_b { Some(Permit::Marker) } else { None })
}

#[cfg(test)]
mod tests {
    use super::{
        Ask, Def, ImplFlags, ImplHeader, ImplPolarity, InCrate, Limit, List, Malformed,
        Portable, Pred, Scratch, SolveError, Stop, Ty, TyKind, Tys, VarKind, cap, fold,
        fresh_for, fresh_for_impl, fresh_header, guard, has_ty_var, impl_params, orphan_walk,
    };
    use crate::testing::parse::{Parsed, parse_file};
    use crate::testing::run::{PRELUDE, Report, run_text};

    #[test]
    fn orphan_walk_reserves_arguments_before_reading_them() -> Parsed<()> {
        let alloc = blaze_own::testing::heap().alloc();
        let tys = crate::testing::tys::TestTys::new();
        let world = crate::testing::world::World::build(&[])?;
        let mut reads = crate::readlog::ReadLog::new_in(alloc);
        let mut buffers = guard((cap::Vec::new(), cap::Vec::new()), alloc);
        with alloc = alloc { buffers.0.0.push(Ty::NONE); }
        let args = List { start: 0, len: u32::MAX };
        let result = orphan_walk(&tys, &Ask::new(&world), &mut reads, &mut buffers, Ty::NONE, args, InCrate::Local);
        assert_eq!(result, Err(Stop::Error(SolveError::Limit(Limit::Walk))));
        assert_eq!(buffers.0.0.as_slice(), &[Ty::NONE]);
        Ok(())
    }

    #[test]
    fn impl_regions_are_fresh_shared_and_separate_from_const_slots() -> Result<(), crate::error::SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = crate::testing::tys::TestTys::new();
        let mut scratch = Scratch::new_in(alloc);
        let h = ImplHeader {
            generics: 4,
            polarity: ImplPolarity::Positive,
            flags: ImplFlags::default(),
            trait_: Def(1),
            args: List { start: 0, len: 2 },
            where_clauses: &[Pred::RegionOutlives { a: Ty(0), b: Ty(3) }],
            where_clause_bounds: &[],
            assoc: &[],
            portable: Portable {
                nodes: &[
                    TyKind::ReParam(0), TyKind::Param(0), TyKind::ConstParam(1), TyKind::ReParam(1),
                    TyKind::Ref(Ty(0), Ty(1), crate::term::Mutbl::Not),
                    TyKind::ReParam(u32::MAX), // Belongs to an unrelated header.
                ],
                lists: &[Ty(4), Ty(2)],
            },
            digest: 0,
        };
        let (vars, args) = fresh_header(&mut tys, &mut scratch, &h, alloc)?;
        let vars = vars.as_slice();
        assert_eq!(vars.len(), 4);
        assert_eq!(tys.kind(tys.list_get(args, 0)), TyKind::Ref(vars[0], vars[2], crate::term::Mutbl::Not));
        assert_eq!(tys.list_get(args, 1), vars[3]);
        let wc = crate::assembly::import_pred(&mut tys, &mut scratch, h.portable, h.where_clauses[0], vars)?;
        assert_eq!(wc, Pred::RegionOutlives { a: vars[0], b: vars[1] });
        for _ in 0..2 {
            let fresh = fresh_for_impl(&mut tys, &mut scratch, Def(2), &h, alloc)?;
            let fresh = fresh.as_slice();
            assert_eq!(fresh.len(), vars.len());
            for (i, expected) in [VarKind::Region, VarKind::Region, VarKind::Ty, VarKind::Const].into_iter().enumerate() {
                assert_ne!(fresh[i], vars[i]);
                assert!(matches!(tys.kind(fresh[i]), TyKind::Infer(v) if v.kind == expected));
            }
        }
        let short = ImplHeader { generics: 3, ..h };
        assert!(matches!(fresh_for(&mut tys, &mut scratch, &short, alloc), Err(SolveError::Malformed(Malformed::Param { .. }))));
        Ok(())
    }

    #[test]
    fn associated_const_parameters_are_scoped_to_the_item() -> Result<(), crate::error::SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = Scratch::new_in(alloc);
        let item = crate::facts::ImplAssoc { trait_item: Def(2), value: Ty(1), own_generics: 1, is_default: false };
        let h = ImplHeader {
            generics: 1,
            polarity: ImplPolarity::Positive,
            flags: ImplFlags::default(),
            trait_: Def(1),
            args: List { start: 0, len: 1 },
            where_clauses: &[],
            where_clause_bounds: &[],
            assoc: &[item],
            portable: Portable { nodes: &[TyKind::Param(0), TyKind::ConstParam(1)], lists: &[Ty(0)] },
            digest: 0,
        };
        assert_eq!(impl_params(&mut scratch, &h, alloc)?.1.0.as_slice(), &[false]);
        let bad = ImplHeader { assoc: &[crate::facts::ImplAssoc { own_generics: 0, ..item }], ..h };
        assert!(matches!(impl_params(&mut scratch, &bad, alloc), Err(SolveError::Malformed(Malformed::Param { .. }))));
        Ok(())
    }

    #[test]
    fn malformed_impl_cannot_drop_self_or_a_binder() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = Scratch::new_in(alloc);
        let mut h = ImplHeader {
            generics: 0,
            polarity: ImplPolarity::Positive,
            flags: ImplFlags::default(),
            trait_: Def(1),
            args: List::EMPTY,
            where_clauses: &[Pred::DynCompatible(Def(2)), Pred::DynCompatible(Def(3))],
            where_clause_bounds: &[],
            assoc: &[],
            portable: Portable { nodes: &[TyKind::Bool], lists: &[Ty(0)] },
            digest: 0,
        };
        assert!(matches!(impl_params(&mut scratch, &h, alloc), Err(SolveError::Malformed(Malformed::Pred { .. }))));
        h.args = List { start: 0, len: 1 };
        assert!(impl_params(&mut scratch, &h, alloc).is_ok());
        h.where_clause_bounds = &[1];
        assert!(matches!(impl_params(&mut scratch, &h, alloc), Err(SolveError::Malformed(Malformed::Pred { .. }))));
        h.where_clause_bounds = &[];
        h.generics = u32::MAX;
        assert!(matches!(impl_params(&mut scratch, &h, alloc), Err(SolveError::Limit(Limit::Arena))));
        h.generics = 0;
        h.args.len = u32::MAX;
        assert!(matches!(impl_params(&mut scratch, &h, alloc), Err(SolveError::Limit(Limit::Walk))));
        h.args = List { start: u32::MAX, len: 2 };
        assert!(matches!(impl_params(&mut scratch, &h, alloc), Err(SolveError::Malformed(Malformed::PortableIndex { .. }))));
    }

    #[test]
    fn foreign_auto_traits_need_a_nominal_owner_and_cannot_be_scoped() -> Parsed<()> {
        let mut report = Report::default();
        let prelude = parse_file(PRELUDE)?;
        let text = "case auto_orphan = coherence.rs orphan_check
extern auto trait ForeignAuto
struct Local
impl@nominal ForeignAuto for Local
impl@reference ForeignAuto for &Local
impl@boxed ForeignAuto for Box<Local>
scoped_impl impl@scoped ForeignAuto for u8
orphan @nominal => ok
orphan @reference => not_local
orphan @boxed => not_local
orphan @scoped => coherent_not_scopable";
        run_text("coherence", &prelude, text, &|_| true, &mut report)?;
        assert_eq!(report.passed, 4, "{:?}", report.failures);
        Ok(())
    }

    #[test]
    fn negative_bounds_do_not_require_positive_supertraits() -> Parsed<()> {
        let mut report = Report::default();
        let prelude = parse_file(PRELUDE)?;
        let text = "case negative_super = coherence.rs step
mode coherence
extern fundamental trait Absent
extern trait Sub: Absent
extern trait Other: !Sub
goal u8: Sub => no
goal u8: !Sub => maybe
goal u8: Other => maybe";
        run_text("coherence", &prelude, text, &|_| true, &mut report)?;
        assert_eq!(report.passed, 3, "{:?}", report.failures);
        Ok(())
    }

    #[test]
    fn orphan_alias_only_counts_free_type_slots() -> Result<(), crate::error::SolveError> {
        use crate::term::{CONST_SLOT, FnPtrHeader};
        use crate::tys::FnBinder;
        let mut tys = crate::testing::tys::TestTys::new();
        let alloc = blaze_own::testing::heap().alloc();
        let mut work = guard(cap::Vec::new(), alloc);
        let mut fuel = fold::WalkFuel(fold::MAX_WALK);
        for (depth, expected) in [(0, false), (1, true)] {
            let slot = tys.mk(TyKind::Bound(depth, 0))?;
            let io = tys.mk_list(&[slot])?;
            let ptr = tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: None })?;
            let found = with alloc = alloc { has_ty_var(&tys, &mut work.0, ptr, &mut fuel) }?;
            assert_eq!(found, expected);
        }
        for k in [TyKind::Placeholder(0, CONST_SLOT), TyKind::Bound(0, CONST_SLOT)] {
            let slot = tys.mk(k)?;
            let found = with alloc = alloc { has_ty_var(&tys, &mut work.0, slot, &mut fuel) }?;
            assert!(!found);
        }
        Ok(())
    }
}
