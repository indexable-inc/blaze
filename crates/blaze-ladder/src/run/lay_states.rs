//! Coroutine states laid out from TYPES before any LIR, then each coroutine built into its laid
//! state (ASYNC.md P8, option (b), main's rulings of 2026-11-16). Replaces the build-again path
//! (a build that met a state not made, the state built, the asker built again).
//!
//! 1. ROOTS ([`roots_of_instance`]): the coroutines an instance's own types hold by value
//!    (front2 coroutine_needs.rs `held_coroutines`); for one of a coroutine's three functions,
//!    the coroutine itself.
//! 2. ORDER ([`lay_and_build`]): `layout_order` over each coroutine's own STATE RECIPE (the
//!    owner's check made it: front2 coroutine_recipes.rs, through `FrontEnd::coroutine_recipe`):
//!    its upvars and saved locals, grounded at the owner's arguments. A state holding itself by
//!    value is E0733, refused naming every coroutine of the cycle by its owner's path. Then, by
//!    rounds, the coroutines those bodies USE by value without holding them (their slots are
//!    laid by the build): ordered too, never as held.
//! 3. LAY: per coroutine in order, its upvars' and saved locals' layouts (each held coroutine
//!    already laid), one `u8` drop flag per saved local whose ground type needs drop (main's
//!    ruling (ii)), `lay_state`; the state recorded (`States::record`) BEFORE the build.
//! 4. BUILD: `build_coroutine` into the laid state (blaze-lir `split_in`): what the LIR keeps
//!    must fit the region the flow's saved locals made, or the split refuses it by name
//!    (`PastRegion`, `ValueAcrossSuspend`: a builder bug, never a layout input).
//!
//! The order walk reads each owner's CHECKED body (its upvars' facts, its view): an owner not
//! checked yet ends the walk with [`Lay::Unchecked`]; the maker checks it and the walk starts
//! again (types only: no LIR was built; bounded by the owners of one program, MOST_OWNERS).
//!
//! A root type the grounding refuses is not a root: the builder grounds the same type where it
//! meets it and refuses it there by name, with the expression's range; a coroutine state it then
//! asks that was not laid is refused by name ("a coroutine state not laid before the build"),
//! never built late.

use core::cell::{Cell, RefCell};

use blaze_build::coroutine_state::{LaidState, StateName, StateNames, StatePlan, StatePlant, lay_state_with_conflicts, may_partial_move_bindings, may_partial_move_temps};
use blaze_build::layout::{LayoutCx, Layouts};
use blaze_build::{CoroutineOf, coroutines_in};
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::BodyView;

use super::make_one::{CachedFront, QueryCache};
use super::{
    Adts, Alloc, BackLangs, Bodies, BuildError, BuiltParts, CheckedExecBody, ContentId,
    DataRecord, FrontAdts, FrontEnd, Global, ItemKey, LayoutFacts, List, Mutbl, Named, PNode,
    PTy, PTys, PortableTys, RunError, Set, Subst, missing_row, published_exec, with_name,
};
use crate::code_records::reads::{ReadLog, ReadPlant, Recorded, laid_answer};
use crate::front2::coroutine_needs::{HOLDS_ITSELF, OrderError, held_coroutines, layout_order, referenced_coroutines};
use crate::guarded::{Covariant, dedup_sorted};

/// How a lay ended.
pub(super) enum Lay<'a> {
    /// Every state laid and every coroutine built (its three functions in the stash).
    Done,
    /// The walk met a coroutine whose owner fn is not checked yet: check it, lay again.
    Unchecked(ItemKey),
    /// One or more coroutines to build need their owner's constants pulled at `owner_args`
    /// (`const_at::needs_of`, plus `plain_needs_of` when `pull_plain`) before `build_laid`
    /// walks their bodies. States laid in this pass have already been forgotten.
    PullConstants(Covariant<'a, CapVec<(ItemKey, List)>>),
}

/// Returns the unchecked defining/owner fn when a coroutine lay or build hits an unchecked
/// opaque definer, closure owner, or coroutine owner so the caller can `core.ensure` it and retry.
fn unchecked_owner_in(error: &BuildError) -> Option<ItemKey> {
    if let BuildError::OpaqueOwnerUnchecked { owner, .. }
        | BuildError::ClosureOwnerUnchecked { owner, .. }
        | BuildError::CoroutineOwnerUnchecked { owner, .. } = *error
    {
        Some(owner)
    } else {
        None
    }
}

/// A coroutine the front end gave no upvars' facts or no state recipe for.
fn not_answered() -> BuildError {
    BuildError::UnsupportedSig { what: "a coroutine whose upvars or state recipe the front end did not answer" }
}

/// build_from's answer to [`Lay::Unchecked`]: it checks every body before the build, so an
/// owner still unchecked did not check (or is not in the program), refused naming it.
pub(super) fn unchecked_owner<P: FrontEnd>(program: &P, asking: usize, owner: ItemKey) -> RunError {
    let error = BuildError::UnsupportedSig { what: "an async block whose owner fn has no checked body" };
    with_name(program, asking, |function| RunError::ItemRefused { function, error, item: owner, path: program.item_named(owner) })
}

/// A build error met ordering, laying or building a state, as the run's refusal: a projection
/// the seam did not normalize names its why (the seam's `last_projection`: the trait, `Self`'s
/// form, the solver's error; rule 19), as make_one.rs `build_refusal` names it.
fn build_error<P: FrontEnd>(program: &P, function: Named, error: BuildError, range: Option<blaze_typeck::Range>) -> RunError {
    if let BuildError::Projection { .. } = error {
        if let Some(why) = program.last_projection() {
            return RunError::Projection { function, why };
        }
    }
    if let BuildError::CoroutineRecipe { owner, .. } = error {
        return RunError::ItemRefused { function, error, item: owner, path: program.item_named(owner) };
    }
    RunError::Build { function, error, range }
}

fn refuse(function: Named, what: &'static str) -> RunError {
    RunError::Build { function, error: BuildError::UnsupportedSig { what }, range: None }
}

/// Record type `t` of `owner`'s body `view` (table `record`) at the owner's ground arguments:
/// an `async` block of that body still named by its expression is its identity (as blaze-build
/// `Walk::ground_ty` makes it); `wrap` makes the reference the flow holds (a saved local's
/// `SavedLocal::wrap`; `None` for a type of the record itself).
#[expect(clippy::too_many_arguments, reason = "the type, its wrap and the grounding's tables")]
fn ground_saved(
    view: &BodyView<'_>,
    record: PTys<'_>,
    ty: PTy,
    wrap: Option<Mutbl>,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
) -> Result<PTy, BuildError> {
    let full = |_| BuildError::Malformed { what: "the ground table is full" };
    // In its own body's record a block (at top level OR nested inside an ADT/combinator/tuple)
    // is named by its expression (`PNode::Future`); `ground_own` maps every one to its identity
    // (`PNode::Coroutine`, blaze-build coroutine.rs).
    let g = blaze_build::ground_own(record, ty, args, view, ground, scratch, facts)?;
    match wrap {
        None => Ok(g),
        Some(m) => ground.intern(PNode::Ref(m, g)).map_err(full),
    }
}

/// The coroutines instance `(i, args)`'s arguments and (when `include_body`) body types hold by
/// value or reference through pointers/refs/type args (the module doc says why a refused body type
/// is not a root). Always inspects `args` and `extra_args` even when the instance has no body
/// (e.g. `drop_in_place::<Wrapper<C>>`, `vtable_shim`, `fn_shim`, builtin `Clone`/`From`).
/// Forward front2's `referenced_coroutines` owner through `body_uses` without copying its buffer.
#[expect(clippy::too_many_arguments, reason = "instance grounding tables and optional body walk flag")]
pub(super) fn roots_of_instance<'a, P: FrontEnd>(
    program: &P,
    bodies: &Bodies<'_>,
    adts: &dyn Adts,
    i: usize,
    args: &[PTy],
    extra_args: Option<List>,
    include_body: bool,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'a>,
) -> Result<crate::guarded::OwnedVec<'a, CoroutineOf>, RunError> {
    let row = program.function(i).ok_or_else(|| missing_row(i))?;
    let name = || row.named();
    let mut roots = with alloc = alloc { Covariant::new(CapVec::from_slice(args), alloc) };
    if let Some(list) = extra_args {
        if let Ok(slice) = ground.view().list(list) {
            with alloc = alloc { roots.extend_from_slice(slice); }
        }
    }
    if let Some(done) = bodies.checked.get(i).and_then(Option::as_ref).filter(|_| include_body) {
        let exec = published_exec(program, i, done)?;
        let view = exec.body();
        let done = exec.checked();
        let record = done.types.view();
        let mut tys = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            tys.extend_from_slice(&done.expr_ty);
            tys.extend_from_slice(&done.local_ty);
        }
        tys.sort_unstable();
        dedup_sorted(&mut tys);
        for &t in tys.iter() {
            if matches!(
                record.node(t),
                Ok(
                    PNode::Bool
                        | PNode::Char
                        | PNode::Int(_)
                        | PNode::Uint(_)
                        | PNode::Float(_)
                        | PNode::Str
                        | PNode::Never
                        | PNode::ConstValue { .. }
                )
            ) {
                continue;
            }
            if let Ok(g) = ground_saved(&view, record, t, None, args, ground, adts.facts(), alloc) {
                with alloc = alloc { roots.push(g); }
            }
        }
    }
    if roots.is_empty() {
        return Ok(crate::guarded::OwnedVec::new_in(alloc));
    }
    roots.sort_unstable();
    dedup_sorted(&mut roots);
    referenced_coroutines(ground, &roots, adts.facts(), alloc).map_err(|error| build_error(program, name(), error, None))
}

/// The ground arguments of coroutine `c`'s owner, copied out of the ground table.
fn args_of<'a>(ground: &PortableTys<'_>, c: CoroutineOf, alloc: Alloc<'a>) -> Result<Covariant<'a, CapVec<PTy>>, BuildError> {
    let list = ground.view().list(c.owner_args).map_err(|_| BuildError::Malformed { what: "a coroutine's arguments past the ground table" })?;
    with alloc = alloc { Ok(Covariant::new(CapVec::from_slice(list), alloc)) }
}

type Consts<'a> = &'a [(ItemKey, DataRecord<Global>)];

enum BuildScope<'a> {
    All(&'a [CoroutineOf]),
    One(CoroutineOf),
}

fn checked_owner<P: FrontEnd>(program: &P, bodies: &Bodies<'_>, c: CoroutineOf) -> Option<usize> {
    let ci = program.fn_index(c.owner)?;
    bodies.checked.get(ci)?.as_ref()?;
    Some(ci)
}

fn body_uses<'a, P: FrontEnd>(
    program: &P,
    bodies: &Bodies<'_>,
    adts: &dyn Adts,
    ci: usize,
    c: CoroutineOf,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'a>,
) -> Result<crate::guarded::OwnedVec<'a, CoroutineOf>, RunError> {
    let row = program.function(ci).ok_or_else(|| missing_row(ci))?;
    let args = args_of(ground, c, alloc).map_err(|error| build_error(program, row.named(), error, None))?;
    roots_of_instance(program, bodies, adts, ci, &args, None, true, ground, alloc)
}

/// Every state `roots` need that is not laid, laid out, and each of those coroutines built into
/// its state; its three functions go to `stash`. `asking` is the fn whose instance asked (what a
/// refusal names besides the cycle).
///
/// Three phases, so nothing is recorded before every owner is known checked:
/// 1. ORDER, by rounds, types only: round 1 orders `roots` and what each state holds by value
///    (`layout_order`); round k+1 orders the coroutines the bodies of round k's coroutines USE by
///    value without holding them across a suspension (a future made and dropped before an
///    `.await`, the temporary moved into `Box::pin`): their states are not part of the user's
///    state, but its build lays their slots, so they are laid before it is built. A coroutine
///    held by a state is never a use only (it is in that state's own held list), so the
///    concatenated order lays every state after each one it holds.
/// 2. LAY each in that order, the state recorded (`States::record`).
/// 3. BUILD each into its laid state.
#[expect(clippy::too_many_arguments, reason = "run.rs's own per-instance tables, borrowed apart")]
pub(super) fn lay_and_build<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    stash: &mut Vec<BuiltParts, Global>,
    asking: usize,
    roots: &[CoroutineOf],
    pull_plain: bool,
    kept: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Lay<'a>, RunError> {
    build_states(program, consts, langs, bodies, query_cache, ground, layouts, stash, asking, BuildScope::All(roots), pull_plain, kept, alloc)
}

/// On-demand single-coroutine lay & build for `make_one`: lays the `StateShape` of `of`, any
/// unlaid coroutines held by value inside `of`, and any unlaid coroutines used by `of`'s own
/// body (types only, never building child coroutines' LIR), then pulls constants and builds LIR
/// for **only `of`** into `stash`. Child coroutines are built lazily on their own first call.
#[expect(clippy::too_many_arguments, reason = "run/make_one's per-instance tables, borrowed apart")]
pub(super) fn lay_and_build_one<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    stash: &mut Vec<BuiltParts, Global>,
    asking: usize,
    of: CoroutineOf,
    pull_plain: bool,
    kept: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Lay<'a>, RunError> {
    build_states(program, consts, langs, bodies, query_cache, ground, layouts, stash, asking, BuildScope::One(of), pull_plain, kept, alloc)
}

#[expect(clippy::too_many_arguments, reason = "the lay's tables, borrowed apart")]
fn build_states<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    stash: &mut Vec<BuiltParts, Global>,
    asking: usize,
    scope: BuildScope<'_>,
    pull_plain: bool,
    kept: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Lay<'a>, RunError> {
    let row = program.function(asking).ok_or_else(|| missing_row(asking))?;
    let (roots, include_uses) = match &scope {
        BuildScope::All(roots) => (*roots, true),
        BuildScope::One(of) => (core::slice::from_ref(of), false),
    };
    let (all, laid) = match order_and_lay(program, consts, langs, bodies, query_cache, ground, layouts, asking, roots, include_uses, alloc)? {
        Ordered::Laid { all, laid } => (all, laid),
        Ordered::Unchecked(owner) => return Ok(Lay::Unchecked(owner)),
    };
    // Only the selected range is built or rolled back. In on-demand mode the held
    // children and the states used by the root's body retain their layouts.
    let selected = match scope {
        BuildScope::All(_) => 0..all.len(),
        BuildScope::One(of) => {
            let Some(pos) = all.iter().position(|&c| c == of) else {
                return Err(refuse(row.named(), "a coroutine whose own lay produced no state entry"));
            };
            let Some(ci) = checked_owner(program, bodies, of) else {
                forget_laid(bodies, &[of], ground.view());
                return Ok(Lay::Unchecked(of.owner));
            };
            let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
            let uses = match body_uses(program, bodies, &adts, ci, of, ground, alloc) {
                Ok(uses) => uses,
                Err(err) => {
                    forget_laid(bodies, &[of], ground.view());
                    return Err(err);
                }
            };
            if !uses.is_empty() {
                match order_and_lay(program, consts, langs, bodies, query_cache, ground, layouts, asking, &uses, false, alloc) {
                    Ok(Ordered::Laid { .. }) => {}
                    Ok(Ordered::Unchecked(owner)) => {
                        forget_laid(bodies, &[of], ground.view());
                        return Ok(Lay::Unchecked(owner));
                    }
                    Err(err) => {
                        forget_laid(bodies, &[of], ground.view());
                        return Err(err);
                    }
                }
            }
            pos..pos + 1
        }
    };
    let targets = all.as_slice().get(selected.clone())
        .ok_or_else(|| refuse(row.named(), "coroutine selection outside the ordered states"))?;
    let selected_laid = laid.as_slice().get(selected)
        .ok_or_else(|| refuse(row.named(), "coroutine selection outside the laid states"))?;
    let before = stash.len();
    let out = build_laid(program, consts, langs, bodies, query_cache, ground, stash, targets, selected_laid, pull_plain, kept, alloc);
    if !matches!(out, Ok(Lay::Done)) {
        // The stashed prefix still needs its recorded shapes, even on an unchecked owner.
        let remaining = stash.len().checked_sub(before).and_then(|built| targets.get(built..))
            .ok_or_else(|| refuse(row.named(), "coroutine stash growth outside the selected states"))?;
        forget_laid(bodies, remaining, ground.view());
    }
    out
}

/// What a verification's lay did ([`relay`]).
pub(super) enum Relaid<'a> {
    /// `recorded`: the states this lay recorded, none built, which the caller forgets once it
    /// has asked ([`forget_laid`]: a later make lays and builds them); `laid`: each root's full
    /// lay, digested as the build digested it (code_reads.rs `laid_answer`).
    Done { recorded: Covariant<'a, CapVec<CoroutineOf>>, laid: Covariant<'a, CapVec<(CoroutineOf, ContentId)>> },
    /// As [`Lay::Unchecked`]: check that owner, lay again.
    Unchecked(ItemKey),
}

/// The verifier's lay (run/make_one.rs `verify_instance`): phases 1 and 2 of
/// [`lay_and_build`] over `roots` (the coroutines a read list's `Laid`, `CoroutineState` and
/// `CoroutineNiche` rows name), so the states are recorded as the build's lay recorded them and
/// a row is asked of the same facts; then each root laid once more in full ([`lay_one`], what
/// a part was built into) and digested. Nothing is built: the build's lay is the one that
/// builds. Cost: one lay per state the rows name and per state those hold, types only.
#[expect(clippy::too_many_arguments, reason = "the lay's tables, borrowed apart")]
pub(super) fn relay<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    asking: usize,
    roots: &[CoroutineOf],
    alloc: Alloc<'a>,
) -> Result<Relaid<'a>, RunError> {
    let recorded = match order_and_lay(program, &[], langs, bodies, query_cache, ground, layouts, asking, roots, false, alloc)? {
        Ordered::Laid { all, .. } => all,
        Ordered::Unchecked(owner) => return Ok(Relaid::Unchecked(owner)),
    };
    let mut laid = with alloc = alloc { Covariant::new(CapVec::with_capacity(roots.len().min(MOST_HELD)), alloc) };
    for &c in roots {
        let digest = match checked_owner(program, bodies, c) {
            Some(ci) => {
                let adts = CachedFront { front: FrontAdts(program, ci, &[], langs, bodies), cache: query_cache };
                lay_one(program, bodies, &adts, ci, c, &mut *ground, layouts, alloc).map(|(state, names)| laid_answer(&state, &names))
            }
            None => Err(not_answered()),
        };
        match digest {
            Ok(d) => with alloc = alloc { laid.push((c, d)); },
            Err(error) => {
                forget_laid(bodies, &recorded, ground.view());
                if let Some(owner) = unchecked_owner_in(&error) {
                    return Ok(Relaid::Unchecked(owner));
                }
                return Err(build_error(program, program.function(asking).ok_or_else(|| missing_row(asking))?.named(), error, None));
            }
        }
    }
    Ok(Relaid::Done { recorded, laid })
}

/// How a types-only lay ended ([`lay_only`]: for constant evaluation before the build).
pub(super) enum LaidOnly<'a> {
    /// Every state laid and recorded in `bodies.coroutines.states`; the caller must forget these
    /// states with [`forget_laid_in`] once constant evaluation finishes so the subsequent build
    /// still lays and builds their functions into `stash`.
    Done(Covariant<'a, CapVec<CoroutineOf>>),
    /// The walk met a coroutine whose owner fn is not checked yet: check it, lay again.
    Unchecked(ItemKey),
}

/// Phases 1 (ORDER) and 2 (LAY) without Phase 3 (BUILD): lays out the coroutine states needed by
/// constant evaluation (`const_at::pull`: `<{coroutine} as SizedTypeProperties>::LAYOUT` under
/// `Box::new` / `Box::pin`) using the exact same `order_and_lay` / `lay_one` as the build.
#[expect(clippy::too_many_arguments, reason = "the lay's tables, borrowed apart")]
pub(super) fn lay_only<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    asking: usize,
    roots: &[CoroutineOf],
    alloc: Alloc<'a>,
) -> Result<LaidOnly<'a>, RunError> {
    match order_and_lay(program, consts, langs, bodies, query_cache, ground, layouts, asking, roots, false, alloc)? {
        Ordered::Laid { all, .. } => Ok(LaidOnly::Done(all)),
        Ordered::Unchecked(owner) => Ok(LaidOnly::Unchecked(owner)),
    }
}

/// Forgets the states of `laid` (`States::forget`): recorded by a lay that built none of them.
pub(super) fn forget_laid(bodies: &Bodies<'_>, laid: &[CoroutineOf], ground: PTys<'_>) {
    forget_laid_in(&bodies.coroutines, laid, ground);
}

/// Like [`forget_laid`], taking `&Coroutines` directly.
pub(super) fn forget_laid_in(coroutines: &crate::front2::coroutines::Coroutines, laid: &[CoroutineOf], ground: PTys<'_>) {
    for &c in laid {
        if let Ok(args) = ground.list(c.owner_args) {
            coroutines.states.forget(c.owner, c.ordinal, args);
        }
    }
}

type LaidRows<'a> = (LaidState, Covariant<'a, CapVec<StateName>>);

/// Phases 1 and 2 of [`lay_and_build`]'s answer.
enum Ordered<'a> {
    /// Every state laid, in order, each recorded.
    Laid { all: Covariant<'a, CapVec<CoroutineOf>>, laid: Covariant<'a, CapVec<LaidRows<'a>>> },
    Unchecked(ItemKey),
}

use crate::front2::coroutine_needs::MOST_HELD;

/// Phases 1 (ORDER) and 2 (LAY) of [`lay_and_build`]. A lay that stops forgets the states it
/// recorded: one left recorded would be taken as made by the next lay, never built.
#[expect(clippy::too_many_arguments, reason = "lay_and_build's tables, borrowed apart")]
fn order_and_lay<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    asking: usize,
    roots: &[CoroutineOf],
    include_uses: bool,
    alloc: Alloc<'a>,
) -> Result<Ordered<'a>, RunError> {
    let states = &bodies.coroutines.states;
    let unchecked: Cell<Option<ItemKey>> = Cell::new(None);
    // The owner's index and checked body of coroutine `c`, or `None` (and `unchecked` set).
    let owner_of = |c: CoroutineOf| -> Option<usize> {
        let ci = checked_owner(program, bodies, c);
        if ci.is_none() {
            unchecked.set(Some(c.owner));
        }
        ci
    };
    let row = program.function(asking).ok_or_else(|| missing_row(asking))?;
    let asking_name = || row.named();
    // 1. ORDER.
    let mut all = Covariant::new(CapVec::new(), alloc);
    // Keep first-seen order in the vectors, with constant-time membership across rounds.
    let key = |c: CoroutineOf| (c.owner, c.owner_args, c.ordinal);
    let mut ordered = Covariant::new(Set::new(), alloc);
    let mut queued = Covariant::new(Set::new(), alloc);
    let mut pending = with alloc = alloc { Covariant::new(CapVec::from_slice(roots), alloc) };
    let mut rounds = 0usize;
    while !pending.is_empty() {
        rounds += 1;
        if rounds > MOST_HELD {
            return Err(refuse(asking_name(), "more than 4096 rounds of coroutine states used by one another's bodies"));
        }
        let order = {
            // front2's layout_order consumes the exact owner returned by held_coroutines.
            let mut held_by = |c: CoroutineOf| {
                if ordered.contains(&key(c)) || ground.view().list(c.owner_args).is_ok_and(|a| states.made(c.owner, c.ordinal, a)) {
                    return Ok(None);
                }
                let Some(ci) = owner_of(c) else { return Err(not_answered()) };
                let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
                let types = held_types(program, bodies, &adts, ci, c, &mut *ground, alloc)?;
                held_coroutines(&mut *ground, &types, adts.facts(), alloc).map(Some)
            };
            layout_order(&pending, &mut held_by, alloc)
        };
        if order.is_err() {
            if let Some(owner) = unchecked.get() {
                return Ok(Ordered::Unchecked(owner));
            }
        }
        let order = match order {
            Ok(o) => o,
            Err(OrderError::HoldsItself(cycle)) => {
                let mut path = std::string::String::new();
                for (n, c) in cycle.iter().enumerate() {
                    if n > 0 {
                        path.push_str(" -> ");
                    }
                    match program.item_named(c.owner) {
                        Some(p) => path.push_str(&p),
                        None => path.push_str(&std::format!("{:#x}", c.owner.0)),
                    }
                }
                let item = cycle.first().map_or(row.key, |c| c.owner);
                let error = BuildError::UnsupportedSig { what: HOLDS_ITSELF };
                return Err(RunError::ItemRefused { function: asking_name(), error, item, path: Some(path.into_boxed_str()) });
            }
            Err(OrderError::Build(error)) => {
                if let Some(owner) = unchecked_owner_in(&error) {
                    return Ok(Ordered::Unchecked(owner));
                }
                return Err(build_error(program, asking_name(), error, None));
            }
        };
        pending.clear();
        if include_uses {
            with alloc = alloc {
                for &c in order.iter() {
                    ordered.insert(key(c));
                }
            }
            for &c in order.iter() {
                let Some(ci) = owner_of(c) else {
                    return Ok(Ordered::Unchecked(unchecked.get().unwrap_or(c.owner)));
                };
                let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
                let uses = body_uses(program, bodies, &adts, ci, c, ground, alloc)?;
                for &u in uses.iter() {
                    if !ordered.contains(&key(u)) && (with alloc = alloc { queued.insert(key(u)) }) {
                        with alloc = alloc { pending.push(u); }
                    }
                }
            }
        }
        with alloc = alloc { all.extend_from_slice(&order); }
        if all.len() > MOST_HELD {
            return Err(refuse(asking_name(), "more than 4096 coroutine states laid for one instance"));
        }
    }
    // 2. LAY.
    let mut laid_all = with alloc = alloc { Covariant::new(CapVec::with_capacity(all.len()), alloc) };
    for (n, &c) in all.iter().enumerate() {
        let recorded = all.as_slice().get(..n)
            .ok_or_else(|| refuse(asking_name(), "coroutine prefix outside the ordered states"))?;
        let Some(ci) = owner_of(c) else {
            forget_laid(bodies, recorded, ground.view());
            return Ok(Ordered::Unchecked(unchecked.get().unwrap_or(c.owner)));
        };
        let Some(function) = program.function(ci) else {
            forget_laid(bodies, recorded, ground.view());
            return Err(missing_row(ci));
        };
        let at_owner = |error| build_error(program, function.named(), error, None);
        let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
        let laid = match lay_one(program, bodies, &adts, ci, c, &mut *ground, layouts, alloc).and_then(|laid| Ok((args_of(ground, c, alloc)?, laid))) {
            Ok((args, laid)) => {
                states.record(c.owner, c.ordinal, &args, laid.0.shape);
                laid
            }
            Err(error) => {
                forget_laid(bodies, recorded, ground.view());
                if let Some(owner) = unchecked_owner_in(&error) {
                    return Ok(Ordered::Unchecked(owner));
                }
                return Err(at_owner(error));
            }
        };
        with alloc = alloc { laid_all.push(laid); }
    }
    Ok(Ordered::Laid { all, laid: laid_all })
}

/// Phase 3 of [`lay_and_build`]: each of `all` built into its laid state, in order, its three
/// functions pushed to `stash`. `kept` holds each coroutine's read log, stashed with its parts
/// past this instance; `alloc` is the instance's scratch.
#[expect(clippy::too_many_arguments, reason = "lay_and_build's tables, borrowed apart")]
fn build_laid<'a, P: FrontEnd>(
    program: &P,
    consts: Consts<'_>,
    langs: &BackLangs,
    bodies: &Bodies<'_>,
    query_cache: &RefCell<QueryCache>,
    ground: &mut PortableTys<'_>,
    stash: &mut Vec<BuiltParts, Global>,
    all: &[CoroutineOf],
    laid_all: &[LaidRows<'a>],
    pull_plain: bool,
    kept: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Lay<'a>, RunError> {
    // Ensure every coroutine owner's constants (promoted borrows, const blocks, generic consts,
    // and plain constants when `pull_plain`) are in `bodies.const_at` before `build_laid` walks
    // its body: a callee coroutine laid and built ahead of its own owner fn has not been pulled
    // by the caller's own `pull_constants`.
    if program.evaluates_at_args() {
        let mut seen = Covariant::new(Set::new(), alloc);
        let mut missing = Covariant::new(CapVec::new(), alloc);
        let mut needs = crate::front2::const_at::Needs::new_in(alloc);
        for &c in all.iter() {
            let key = (c.owner, c.owner_args);
            if all.len() > 1 && !(with alloc = alloc { seen.insert(key) }) {
                continue;
            }
            let Some(ci) = checked_owner(program, bodies, c) else {
                return Ok(Lay::Unchecked(c.owner));
            };
            let function = program.function(ci).ok_or_else(|| missing_row(ci))?;
            let (Some((body, _)), Some(done)) = (function.body, bodies.checked.get(ci).and_then(Option::as_ref)) else {
                continue;
            };
            let has_plain = pull_plain
                && (done.expr_defs.column::<1>().iter().any(|d| matches!(d, blaze_typeck::Def::Const(_)))
                    || done.pat_defs.column::<1>().iter().any(|d| matches!(d, blaze_typeck::Def::Const(_))));
            let has_any = !done.const_args.is_empty()
                || !done.pat_const_args.is_empty()
                || !done.default_fields.is_empty()
                || !done.promoted.is_empty()
                || body.exprs.iter().any(|x| matches!(x, blaze_typeck::Expr::ConstBlock { .. }))
                || has_plain;
            if !has_any {
                continue;
            }
            let view = body.view(program.body_types(ci));
            let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
            let at_owner = |error| build_error(program, function.named(), error, None);
            let args = args_of(ground, c, alloc).map_err(at_owner)?;
            crate::front2::const_at::needs_of(&view, done, &args, ground, adts.facts(), alloc, &mut needs).map_err(at_owner)?;
            if pull_plain {
                crate::front2::const_at::plain_needs_of(done, &mut needs).map_err(at_owner)?;
            }
            if needs.iter().any(|(need, a)| bodies.const_at.get(need, a).is_none()) {
                with alloc = alloc { missing.push(key); }
            }
        }
        if !missing.is_empty() {
            return Ok(Lay::PullConstants(missing));
        }
    }
    for (&c, (laid, rows)) in all.iter().zip(laid_all.iter()) {
        let Some(ci) = checked_owner(program, bodies, c) else {
            return Ok(Lay::Unchecked(c.owner));
        };
        let function = program.function(ci).ok_or_else(|| missing_row(ci))?;
        let at_owner = |error| build_error(program, function.named(), error, None);
        let adts = CachedFront { front: FrontAdts(program, ci, consts, langs, bodies), cache: query_cache };
        let args = args_of(ground, c, alloc).map_err(at_owner)?;
        let (Some((body, _)), Some(done)) = (function.body, bodies.checked.get(ci).and_then(Option::as_ref)) else {
            return Err(refuse(function.named(), "an async block whose owner fn has no checked body"));
        };
        let exec = published_exec(program, ci, done)?;
        // The flow's saved locals by identity (async-P8-4): what the build names its slots by.
        let names = StateNames::new(rows, laid.region).map_err(at_owner)?;
        let plan = StatePlan { laid: *laid, names, plant: StatePlant::None };
        // Every question of the coroutine's build logged (F20), apart: its three parts' makes
        // each take these rows (BuiltParts::reads).
        let reads = ReadLog::new(ReadPlant::None, kept);
        let built = {
            let recorded = Recorded::new(&adts, &reads);
            let mut subst = Subst { args: &args, ground: &mut *ground, scratch: alloc };
            blaze_build::build_coroutine(&exec.body(), exec.checked(), c.ordinal, &mut subst, &recorded, Some(plan), Global)
        };
        let built = match built {
            Ok(built) => built,
            Err(error) => {
                if let Some(owner) = unchecked_owner_in(&error) {
                    return Ok(Lay::Unchecked(owner));
                }
                let range = if let BuildError::Unsupported { expr, .. } | BuildError::UnsupportedType { expr, .. }
                    | BuildError::Become { expr, .. } = error
                {
                    body.expr_ranges.get(expr.ix()).copied()
                } else if let BuildError::UnsupportedPat { pat, .. } = error {
                    body.pat_ranges.get(pat.ix()).copied()
                } else {
                    None
                };
                return Err(build_error(program, function.named(), error, range));
            }
        };
        let mut kept = Vec::with_capacity_in(args.len(), Global);
        kept.extend_from_slice(&args);
        let laid = laid_answer(laid, rows);
        stash.push(BuiltParts { owner: c.owner, ordinal: c.ordinal, args: kept, parts: [Some(built.poll), Some(built.resume), Some(built.drop)], laid, reads });
    }
    Ok(Lay::Done)
}

/// The ground types coroutine `c`'s state holds past its tag: its upvars' tuple, then each
/// saved local of its recipe, at the owner's arguments.
fn held_types<'a, P: FrontEnd>(
    program: &P,
    bodies: &Bodies<'_>,
    adts: &dyn Adts,
    ci: usize,
    c: CoroutineOf,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<PTy>>, BuildError> {
    let function = program.function(ci).ok_or_else(not_answered)?;
    let (Some((body, _)), Some(done)) = (function.body, bodies.checked.get(ci).and_then(Option::as_ref)) else {
        return Err(not_answered());
    };
    let view = body.view(program.body_types(ci));
    let facts = bodies.coroutines.table.get(c.owner, c.ordinal).ok_or_else(not_answered)?;
    let recipe = match program.coroutine_recipe(c.owner, c.ordinal) {
        Some(Ok(r)) => r,
        Some(Err(refusal)) => return Err(BuildError::CoroutineRecipe { owner: c.owner, ordinal: c.ordinal, refusal }),
        None => return Err(not_answered()),
    };
    let args = args_of(ground, c, alloc)?;
    let mut out = with alloc = alloc { Covariant::new(CapVec::with_capacity(recipe.saved.len() + 1), alloc) };
    let env = blaze_build::ground(facts.types, facts.env, &args, ground, alloc, adts.facts())?;
    with alloc = alloc { out.push(env); }
    let record = done.types.view();
    for &s in recipe.saved.iter() {
        let ty = ground_saved(&view, record, s.ty, s.wrap, &args, ground, adts.facts(), alloc)?;
        with alloc = alloc { out.push(ty); }
    }
    Ok(out)
}

/// Coroutine `c`'s state laid out from its held types' layouts (every coroutine among them
/// already laid: the order says so) and its drop flags, with its saved locals' table by
/// identity (blaze-typeck `borrow_air::identity`: what the build names its slots by), sorted.
#[expect(clippy::too_many_arguments, reason = "the lay's tables, borrowed apart")]
fn lay_one<'a, P: FrontEnd, L: core::alloc::Allocator + Clone>(
    program: &P,
    bodies: &Bodies<'_>,
    adts: &dyn Adts,
    ci: usize,
    c: CoroutineOf,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<L>,
    alloc: Alloc<'a>,
) -> Result<LaidRows<'a>, BuildError> {
    let types = held_types(program, bodies, adts, ci, c, &mut *ground, alloc)?;
    let recipe = match program.coroutine_recipe(c.owner, c.ordinal) {
        Some(Ok(r)) => r,
        Some(Err(refusal)) => return Err(BuildError::CoroutineRecipe { owner: c.owner, ordinal: c.ordinal, refusal }),
        None => return Err(not_answered()),
    };
    let points = recipe.points;
    // Needs the lazy program fills (`NoAdt`, `Select(Missing(_))`, `OpaqueOwnerUnchecked`) and
    // named refusals (`Projection`, `Malformed`) pass through verbatim so the instance loop makes
    // what was asked and tries again (or names the real refusal, rule 19).
    let refused = |e: blaze_build::layout::LayoutError| match e.why {
        blaze_build::layout::Refusal::NoAdt(adt) => BuildError::NoAdt { adt },
        blaze_build::layout::Refusal::NoClosure { owner, ordinal } => BuildError::ClosureOwnerUnchecked { owner, ordinal },
        blaze_build::layout::Refusal::NoCoroutine { owner, ordinal } => BuildError::CoroutineOwnerUnchecked { owner, ordinal },
        blaze_build::layout::Refusal::Ground(error) | blaze_build::layout::Refusal::FieldGround { error, .. } => error,
        blaze_build::layout::Refusal::Missing(m) => BuildError::MissingRecord { item: m.item },
        blaze_build::layout::Refusal::Unsupported(_)
        | blaze_build::layout::Refusal::Malformed(_)
        | blaze_build::layout::Refusal::Recursive
        | blaze_build::layout::Refusal::TooLarge
        | blaze_build::layout::Refusal::UnsizeTailsPast { .. }
        | blaze_build::layout::Refusal::NoSize(_) => BuildError::UnsupportedSig {
            what: "the layout of an upvar or saved local of a coroutine state was refused",
        },
    };
    let mut sizes = with alloc = alloc { Covariant::new(CapVec::with_capacity(types.len()), alloc) };
    for &t in types.iter() {
        let mut cx = LayoutCx { ground: &mut *ground, facts: adts.facts(), scratch: alloc };
        let id = layouts.of(t, &mut cx).map_err(refused)?;
        let row = layouts.get(id);
        with alloc = alloc { sizes.push((row.size, row.align)); }
    }
    // One drop flag per saved local whose ground type needs drop (main's ruling (ii)), plus
    // one drop flag per by-value whole-binding upvar whose ground type needs drop (the
    // unresumed path drops upvars if never polled; once polled, the body owns them and may
    // move one conditionally before a suspension).
    let manually_drop = program.lang_named("manually_drop");
    let mut flags = with alloc = alloc { Covariant::new(CapVec::with_capacity(types.len()), alloc) };
    for &t in types.iter().skip(1) {
        let mut drop_impl = |ty: PTy, g: &mut PortableTys<'_>| adts.drop_impl(ty, g);
        let needs = blaze_build::drop_facts::needs_drop(t, &mut *ground, adts.facts(), manually_drop, &mut drop_impl, alloc)
            .map_err(|e| match e {
                blaze_build::drop_facts::NeedsDropError::NoAdt { adt } => BuildError::NoAdt { adt },
                blaze_build::drop_facts::NeedsDropError::NoClosure { owner, ordinal } => BuildError::ClosureOwnerUnchecked { owner, ordinal },
                blaze_build::drop_facts::NeedsDropError::Ask(error) | blaze_build::drop_facts::NeedsDropError::Ground(error) => error,
                blaze_build::drop_facts::NeedsDropError::Malformed { what } => BuildError::Malformed { what },
                blaze_build::drop_facts::NeedsDropError::NotGround { .. }
                | blaze_build::drop_facts::NeedsDropError::ArrayLength { .. }
                | blaze_build::drop_facts::NeedsDropError::TooManyTypes { .. } => BuildError::UnsupportedSig {
                    what: "whether a saved local of a coroutine state needs drop was not answered",
                },
            })?;
        with alloc = alloc { flags.push(needs); }
    }
    let mut upvar_ids = Covariant::new(CapVec::new(), alloc);
    let mut upvar_has_flag = Covariant::new(CapVec::new(), alloc);
    let mut upvar_has_rest = Covariant::new(CapVec::new(), alloc);
    // Both bit buffers come from blaze-build's may_partial_move_* and own their allocators.
    let mut partial = None;
    let mut temp_partial = None;
    if let (Some((body, _)), Some(done)) = (program.function(ci).ok_or_else(not_answered)?.body, bodies.checked.get(ci).and_then(Option::as_ref)) {
        let exec = CheckedExecBody::from_published(&body.view(program.body_types(ci)), done)
            .ok_or(BuildError::Malformed { what: "an unprojected coroutine owner" })?;
        let view = exec.body();
        let done = exec.checked();
        let p_bits = may_partial_move_bindings(&view, done, alloc);
        let t_bits = may_partial_move_temps(&view, alloc);
        let (_, block) = coroutines_in(&exec).find(|x| x.0 == c.ordinal)
            .ok_or(BuildError::Malformed { what: "a coroutine ordinal outside its projected owner" })?;
        let &env_ty = types.first().ok_or(BuildError::Malformed { what: "a coroutine state with no environment type" })?;
        let Ok(PNode::Tuple(env_list)) = ground.view().node(env_ty) else {
            return Err(BuildError::Malformed { what: "a coroutine environment without its upvar tuple" });
        };
        let env_slice = ground.view().list(env_list)
            .map_err(|_| BuildError::Malformed { what: "a coroutine environment past the ground table" })?;
        {
            let env_tys = with alloc = alloc { Covariant::new(CapVec::from_slice(env_slice), alloc) };
            let mut named = Covariant::new(Set::new(), alloc);
            for (f, &ty) in done.env_fields_by::<blaze_build::layout::BuildEnv>(block).zip(env_tys.iter()) {
                if !f.is_whole() || f.how != blaze_typeck::CaptureKind::ByValue {
                    continue;
                }
                let mut drop_impl = |ty: PTy, g: &mut PortableTys<'_>| adts.drop_impl(ty, g);
                let needs = blaze_build::drop_facts::needs_drop(ty, &mut *ground, adts.facts(), manually_drop, &mut drop_impl, alloc)
                    .map_err(|e| match e {
                        blaze_build::drop_facts::NeedsDropError::NoAdt { adt } => BuildError::NoAdt { adt },
                        blaze_build::drop_facts::NeedsDropError::NoClosure { owner, ordinal } => BuildError::ClosureOwnerUnchecked { owner, ordinal },
                        blaze_build::drop_facts::NeedsDropError::Ask(error) | blaze_build::drop_facts::NeedsDropError::Ground(error) => error,
                        blaze_build::drop_facts::NeedsDropError::Malformed { what } => BuildError::Malformed { what },
                        blaze_build::drop_facts::NeedsDropError::NotGround { .. }
                        | blaze_build::drop_facts::NeedsDropError::ArrayLength { .. }
                        | blaze_build::drop_facts::NeedsDropError::TooManyTypes { .. } => BuildError::UnsupportedSig {
                            what: "whether an upvar of a coroutine state needs drop was not answered",
                        },
                    })?;
                let needs_rest = p_bits.get(f.base.ix()).copied().unwrap_or(false);
                if needs || needs_rest {
                    let id = blaze_typeck::borrow_air::identity::Identity::Binding(f.base);
                    with alloc = alloc {
                        // Seed once, only when the first upvar needs a separate flag.
                        if named.is_empty() {
                            for saved in recipe.saved.iter() {
                                named.insert(saved.identity);
                            }
                        }
                        if named.insert(id) {
                            upvar_ids.push(id);
                            upvar_has_flag.push(needs);
                            upvar_has_rest.push(needs_rest);
                        }
                    }
                }
            }
        }
        partial = Some(p_bits);
        temp_partial = Some(t_bits);
    }
    let (env, saved) = match sizes.split_first() {
        Some((env, saved)) => (*env, saved),
        None => return Err(BuildError::Malformed { what: "a coroutine state with no upvars' row" }),
    };
    if saved.len() != recipe.saved.len() {
        return Err(BuildError::Malformed { what: "a coroutine state's held types not one per saved local of its recipe" });
    }
    let mut needs_rest = with alloc = alloc { Covariant::new(CapVec::with_capacity(recipe.saved.len()), alloc) };
    for (s, &needs_flag) in recipe.saved.iter().zip(flags.iter()) {
        let want = match s.identity {
            blaze_typeck::borrow_air::identity::Identity::Binding(p) => partial.as_deref().and_then(|bits| bits.get(p.ix()).copied()).unwrap_or(false),
            blaze_typeck::borrow_air::identity::Identity::Temp(e, _) => needs_flag && temp_partial.as_deref().and_then(|bits| bits.get(e.ix()).copied()).unwrap_or(false),
            blaze_typeck::borrow_air::identity::Identity::Return | blaze_typeck::borrow_air::identity::Identity::Arg(_) => false,
        };
        with alloc = alloc { needs_rest.push(want); }
    }
    let conflicts = (!recipe.conflicts.is_empty()).then_some(recipe.conflicts.as_slice());
    let laid = lay_state_with_conflicts(env, saved, conflicts, &flags, &needs_rest, &upvar_has_flag, &upvar_has_rest, points, alloc, alloc)?;
    // Every size fits a u32: the state does (`lay_state` refused past 4 GiB).
    let mut rows = with alloc = alloc { Covariant::new(CapVec::with_capacity(saved.len() + upvar_ids.len()), alloc) };
    for (s, (&offset, (&(size, _), (&flag, &rest)))) in recipe
        .saved
        .iter()
        .zip(laid.field.iter().zip(saved.iter().zip(laid.flag.iter().zip(laid.rest.iter()))))
    {
        with alloc = alloc {
            rows.push(StateName { identity: s.identity, offset, size: u32::try_from(size).unwrap_or(u32::MAX), flag, rest });
        }
    }
    for (&id, (&has_flag, (&uflag, &rest))) in upvar_ids
        .iter()
        .zip(upvar_has_flag.iter().zip(laid.upvar_flag.iter().zip(laid.upvar_rest.iter())))
    {
        let flag = has_flag.then_some(uflag);
        let offset = flag.or(rest).unwrap_or(laid.state.region.start);
        with alloc = alloc { rows.push(StateName { identity: id, offset, size: 0, flag, rest }); }
    }
    // Unique keys (state_recipe.rs refused a saved identity twice): an unstable sort is
    // deterministic.
    rows.sort_unstable_by_key(|r| r.identity);
    Ok((laid.state, rows))
}
