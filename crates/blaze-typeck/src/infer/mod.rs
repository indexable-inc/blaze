//! The real type context: [`InferCtx`] implements [`TypeCtx`] over blaze-ty's arena and
//! inference tables, with blaze-solve's solver behind it (typeck.md, "`TypeCtx`").
//!
//! - `terms`: blaze-solve's `Tys` over blaze-ty (one term store; see its module).
//! - `facts`: blaze-solve's `Facts` as a cache filled through the body's `Reads`, the one read
//!   seam: every fact a goal reads enters the body's read list.
//!
//! Handles: typeck's `Ty` and `TyList` are blaze-ty node bits. A view list with a lifetime or
//! binder uses its owner's node bits, keeping equal lists with different headers distinct.
//! An associated-type alias is blaze-ty's `Alias(Projection,
//! assoc_def(trait, name), args)`; a closure is `Closure(def, [kind, sig, ()])` with its
//! expression kept in a side table, so `view` gives typeck's form back.
//!
//! Obligations live in this context's own columns (goal, state, an undo log of state changes),
//! so a snapshot covers them and `rollback_to` undoes registrations and proofs alike. Each
//! `select` hands the pending ones to a fresh `Fulfill` (wake lists within the call); the
//! solver's task cache carries proofs across calls.
//!
//! A solver question the cache lacks is pulled (`Pull`, blaze-solve `Source`): the cache reads
//! it through `Reads` at the step that asked, and the step goes on, `ConstHolds` too (its
//! arguments exported through an `Exporter`, the parts of the context the solver does not
//! hold). No evaluation is asked again from its root for a fact: [`InferCtx::need_rounds`] is 0
//! but under the test strategy that fills nothing (`stop_for_facts`). A question the world
//! lacks stops the body with typeck's `Need`, as every read does.

mod facts;
mod scratch;
mod terms;

pub use facts::{FactCache, assoc_def, fingerprint_portable_impl};
pub use scratch::InferScratch;
pub(crate) use scratch::with_worker;
pub use terms::{Terms, def_of, item_key, var_index, var_of_index};
pub use crate::ty::TyFlags;

use blaze_hash::{FixedState, HashMap, HashSet, Map, MapOpts};
use blaze_own::{Alloc, Vec};
use blaze_solve::eval::Answer;
use blaze_solve::fulfill::{Fulfill, State, Wake};
use blaze_solve::term::{Certainty, Def as SDef, List as SList, Polarity, Pred, Ty as STy, TypingMode};
use blaze_solve::{Clause, EnvId, Goal as SGoal, Solver, Tys as _};
use blaze_ty::{AliasKind, ConstKind, Node, Region, TyKind};

use crate::error::{CheckError, Stop};
use crate::ids::{ExprId, ItemKey, Name, RecordSchema};
use crate::ty::{FulfillError, FulfillErrorKind, Goal, Normalized, Obligation, Ty, TyList, TyView, TypeCtx, Var, VarKind};
use crate::world::{Reads, World};

/// The most fact-fill rounds one solver call may take (rule 18): each round fills one question
/// no earlier round filled, so a world never comes near it. Only the test strategy that fills
/// nothing mid-step (`stop_for_facts`) takes a round; the pull answers every question in place.
const MAX_FILLS: u32 = 1 << 16;

/// Cap on [`InferCtxIn::norm_memo`] entries (rule 18).
const MAX_NORM_MEMO: usize = 1 << 16;

/// Limit eager reservations even when an item supplies a large arity.
const INITIAL_ARGS: usize = 1024;

/// Per-trait stack-maintained index of 2-arg `Goal::Trait`/`Goal::Projection` obligation indices,
/// enabling O(1) amortized `closure_hint` lookups.
struct TraitObs<'a> {
    indices: Vec<u32, Alloc<'a>>,
    /// Prefix cursor: entries in `indices[..first_active]` were either no longer `State::Pending`
    /// or had a non-`Infer` self type under `epoch`.
    first_active: usize,
    epoch: u64,
}

/// Incremental cache of obligations whose resolved self type is a local `TyView::Closure(e, _)`,
/// enabling O(1) per-closure `closure_used_only_once` lookups during `analyze_closures`.
struct ClosureObsCache<'a> {
    valid: bool,
    scanned: usize,
    by_closure: HashSet<(ExprId, ItemKey), Alloc<'a>>,
    unresolved: Vec<usize, Alloc<'a>>,
}

impl<'a> ClosureObsCache<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        ClosureObsCache {
            valid: false,
            scanned: 0,
            by_closure: HashSet::new_in(alloc),
            unresolved: Vec::new_in(alloc),
        }
    }
}

/// The real type context of one body's check, with an independent lifetime `'f` for its
/// [`FactCache<'f>`] so a stretch-reused fact cache can outlive a per-round scratch frame `'a`.
pub struct InferCtxIn<'a, 'f> {
    alloc: Alloc<'a>,
    pub terms: Terms<'a>,
    pub facts: FactCache<'f>,
    pub(crate) obligations: crate::obligation_cache::ObligationCache<'a>,
    pub(crate) shared_obligations: Option<&'a crate::SharedObligationCache<'a>>,
    solver: Solver<'a>,
    observe_roots: bool,
    env_clauses: Vec<Clause, Alloc<'a>>,
    env: Option<EnvId>,
    buffers: scratch::BodyBuffers<'f>,
    /// Writeback probes fulfill only the obligations they register.
    obs_floor: usize,
    /// Lowest index in `state` that may still be `State::Pending` (rollback-safe watermark
    /// so `pending_goals` / `pending_obligations` skip already-settled prefix obligations).
    first_pending_ob: usize,
    /// Like `first_pending_ob`, but overflow still needs an ambiguity diagnostic.
    first_active_ob: usize,
    /// Stack-maintained index of 2-arg `Trait`/`Projection` obligations by trait, for `closure_hint`.
    obs_2arg_by_trait: Map<ItemKey, TraitObs<'a>, FixedState, Alloc<'a>>,
    /// Incremented on rollbacks that undo state changes or unification bindings, invalidating
    /// `TraitObs::first_active` cursors in O(1).
    obs_rollback_epoch: u64,
    /// Incremental cache of closure self-type trait obligations, for `closure_used_only_once`.
    closure_obs: ClosureObsCache<'a>,
    /// The next error `next_error` hands out.
    error_at: usize,
    /// What `view` reads besides the terms and the facts: the body terms' own rows.
    rows: BodyRows<'a>,
    /// Solver reads (the solver's own log; the body's read list is `Reads`): emptied after each
    /// call, as nothing here reads it (it grew for the whole body before).
    solver_reads: Vec<blaze_solve::Read, Alloc<'a>>,
    /// Persistent `Fulfill<Wake>` carrying wake lists, binding cursor, and retained buffer
    /// capacities across `select()` calls so repeated `select()` calls cost O(delta) with zero
    /// per-call bump-frame allocations. Cleared in place whenever `env` changes or `rollback_to`
    /// undoes obligations/bindings already seen by `fulfill`.
    fulfill: Option<Fulfill<'a, Wake>>,
    fulfill_env: Option<EnvId>,
    fulfill_registered: usize,
    fulfill_undo: usize,
    fulfill_bindings: u32,
    fulfill_dirty: bool,
    /// Solver calls repeated after a fact was filled: the Need rounds inside the context.
    pub need_rounds: u64,
    /// How many `Specializes` questions this context is answering for the contexts above it
    /// (each is answered in a context of its own, one deeper): bounded by `MAX_SPEC_DEPTH`.
    spec_depth: u8,
    /// The typing mode every solver call of this context runs in, fixed by its constructor
    /// ([`InferCtx::analysis_in`], [`InferCtx::post_analysis_in`]): what an opaque type is to
    /// normalization (blaze-solve alias.rs `normalize_opaque_type`).
    mode: TypingMode,
    /// Per-context memo of ground-alias normalizations (`args` free of inference variables and
    /// bound variables; result free of inference variables), keyed by `(EnvId, trait_, name, args)`
    /// so repeated normalizations of ground aliases like `<I as Iterator>::Item` return in O(1)
    /// without allocating a fresh `TyVar` or invoking the solver (capped at [`MAX_NORM_MEMO`]).
    norm_memo: Map<(EnvId, ItemKey, Name, TyList), Option<Normalized>, FixedState, Alloc<'a>>,
    /// A planted bug of the body suite; `InferPlant::None` in every other test.
    #[cfg(test)]
    pub(crate) plant: InferPlant,
    /// The other strategy (rule 78): the source fills nothing, so every fact the cache lacks
    /// stops the solve and is filled by the caller's loop, the root asked again
    /// (tests.rs `pull_and_stop_check_alike`).
    #[cfg(test)]
    pub(crate) stop_for_facts: bool,
}

/// The real type context of one body's check when its scratch arena and fact cache share one
/// lifetime `'a`.
pub type InferCtx<'a> = InferCtxIn<'a, 'a>;

/// The deepest chain of `Specializes` questions asked while one is answered (an impl's
/// where-clause whose own selection weighs two impls that specialize). Past it the check stops
/// with `Limit::Specialization` rather than recursing.
const MAX_SPEC_DEPTH: u8 = 8;

/// The context's planted bugs (`suite`'s controls).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InferPlant {
    None,
    /// Impl buckets keep only their first impl (`FactCache::first_impl_only`).
    FirstImpl,
    /// A trait obligation still ambiguous at `select_all` is settled by the first impl of its
    /// bucket whose header unifies.
    AmbiguityByOrder,
    /// An impl's `where const` clauses are passed over (`FactCache::drop_const_clauses`).
    DropConstClauses,
    /// Two arrays unify when their elements do, whatever their lengths (`unify`).
    AnyLength,
    /// A pattern type unifies as its base when the other side is not a pattern type (`unify`).
    PatIsBase,
}

/// A closure this body made, by its def: its expression, its signature as typeck made it
/// (`fn(inputs.., output)`), its kind variable and its capture-tuple variable.
#[derive(Clone, Copy, Debug)]
struct ClosureRow {
    expr: ExprId,
    sig: Ty,
    kind: blaze_ty::Const,
    upvars: blaze_ty::Ty,
}

/// A closure of another body as typeck sees it (`TyView::ClosureOf`), by the solver type `mk`
/// made for it: `view` gives it back.
#[derive(Clone, Copy, Debug)]
struct ForeignClosure {
    /// The solver's term `mk` made for it.
    made: blaze_ty::Ty,
    owner: ItemKey,
    ordinal: u32,
    args: TyList,
    sig: Ty,
    kind: crate::ty::ClosureKind,
}

/// An async block's future of another body as typeck sees it (`TyView::CoroutineOf`), by the
/// solver type `mk` made for it: `view` gives it back. Its solver list is the output,
/// the interior, then every argument of the owner, including parameters absent from both.
#[derive(Clone, Copy, Debug)]
struct ForeignCoroutine {
    /// The solver's term `mk` made for it.
    made: blaze_ty::Ty,
    owner: ItemKey,
    ordinal: u32,
    args: TyList,
    output: Ty,
    interior: Ty,
}

/// The body terms' own rows: what typeck's `view` of a solver term reads besides the term
/// arena (`Terms`) and the facts (`FactCache`: alias names, hidden bodies). One home, apart from
/// the solver, so a fact the solver asks for mid-step can be read through [`Exporter`] while
/// the solver holds the rest of the context borrowed (`Pull::fill`, a `where const` condition).
pub(crate) struct BodyRows<'a> {
    closures: HashMap<u128, ClosureRow, Alloc<'a>>,
    /// Each closure of another body this context made, in the order made (a body names few).
    foreign: Vec<ForeignClosure, Alloc<'a>>,
    /// Each async block's future this body made, by its def: its expression.
    futures: HashMap<u128, ExprId, Alloc<'a>>,
    /// Each future of another body this context made (`TyView::CoroutineOf`).
    foreign_coroutines: Vec<ForeignCoroutine, Alloc<'a>>,
    /// The first handle a read could not read (`Malformed::Unreadable`): the `TypeCtx` reads
    /// return no error, so they give the error type and leave this, and the check of the body
    /// fails with it when it ends (lib.rs `run`, `TypeCtx::take_malformed`; rule 20).
    malformed: core::cell::Cell<Option<crate::error::Malformed>>,
}

impl<'a> BodyRows<'a> {
    fn new_in(alloc: Alloc<'a>) -> BodyRows<'a> {
        BodyRows {
            closures: HashMap::new_in(alloc),
            foreign: Vec::new_in(alloc),
            futures: HashMap::new_in(alloc),
            foreign_coroutines: Vec::new_in(alloc),
            malformed: core::cell::Cell::new(None),
        }
    }
}

/// A shared view of a body's terms: the reads `TypeCtx::view` makes, written once, for the
/// context ([`InferCtx`]) and for [`Exporter`] alike (rule 30).
#[derive(Clone, Copy)]
pub(crate) struct Seen<'x, 'a, 'f> {
    terms: &'x Terms<'a>,
    facts: &'x FactCache<'f>,
    rows: &'x BodyRows<'a>,
}

/// The reads and the one write (`adopt`) a ground export of a term makes (instance.rs
/// `export`), over the parts of the context it needs and nothing else: the terms, the facts
/// read only, the body rows. Built by `InferCtx::exporter`, or in `Pull::fill` from the terms
/// the solver hands it and the pull's own borrows, so a `where const` condition is answered
/// where the solver meets it (no evaluation asked again from its root, D161 loop 3).
pub(crate) struct Exporter<'x, 'a, 'f> {
    terms: &'x mut Terms<'a>,
    facts: &'x FactCache<'f>,
    rows: &'x mut BodyRows<'a>,
    alloc: Alloc<'a>,
}

/// A snapshot of the context: the arena's tables and the obligation columns.
#[derive(Clone, Copy, Debug)]
pub struct InferSnapshot {
    cx: blaze_ty::Snapshot,
    obs: usize,
    undo: usize,
    errors: usize,
    error_at: usize,
    env_clauses: usize,
    env: Option<EnvId>,
}

fn solve_err(e: blaze_solve::Stop) -> Result<(), CheckError> {
    match e {
        blaze_solve::Stop::Error(e) => Err(CheckError::Solve(e)),
        blaze_solve::Stop::Need(_) => Ok(()),
    }
}

/// The solver's fact source over this context's cache (blaze-solve `Source`, the pull): a
/// question the cache lacks is read through `Reads` (`FactCache::fill`, the same read the stop
/// made, so the body's read list is the same set) the moment a solver step meets it, and the
/// step goes on; no evaluation is asked again from its root for a fact.
///
/// Every question is pulled, `ConstHolds` too (D161 loop 3): its arguments are terms of this
/// context, exported to a ground table through an [`Exporter`] over the terms the solver hands
/// `fill` and this pull's borrows of the facts and the body rows ([`fill_const_holds`]). So the
/// caller's fill loops (`InferCtx::env`, `evaluate`, `select`) meet `Stop::Need` only under
/// the test strategy that fills nothing (`stop_for_facts`); `Solve::refills` is 0 otherwise.
struct Pull<'x, 'a, 'f, 'w, 'r, W: World> {
    facts: &'x mut FactCache<'f>,
    rows: &'x mut BodyRows<'a>,
    reads: &'x mut Reads<'w, 'r, W>,
    alloc: Alloc<'a>,
    spec_depth: u8,
    /// The need rounds of the `Specializes` contexts this source opened.
    need_rounds: u64,
    /// The time spent in fills, taken out of the solver's own time.
    fill_ns: u64,
    /// Why a fill failed (typeck's `Need` of the world, a malformed record): the solver then
    /// stops with `Need(q)`, and the caller returns this.
    err: Option<Stop>,
    /// `InferCtx::stop_for_facts`: fill nothing.
    #[cfg(test)]
    stop: bool,
}

/// One solver invocation borrows the source and scratch columns together.
struct SolveRound<'x, 'a, 'f, 'w, 'r, W: World> {
    at: u64,
    src: Pull<'x, 'a, 'f, 'w, 'r, W>,
    solver: &'x mut Solver<'a>,
    terms: &'x mut Terms<'a>,
    sr: &'x mut Vec<blaze_solve::Read, Alloc<'a>>,
    rounds: &'x mut u64,
}

type WhyRow = (blaze_solve::why_no::Reached, Option<(SDef, SList)>);

impl<W: World> SolveRound<'_, '_, '_, '_, '_, W> {
    fn why_rows(
        &mut self,
        steps: &[blaze_solve::why_no::WhyStep],
        rows: &mut blaze_own::cap::Vec<WhyRow>,
        alloc: Alloc<'_>,
    ) -> Result<(), blaze_solve::Stop> {
        with alloc = alloc {
            rows.reserve_exact(steps.len().min(INITIAL_ARGS));
            for st in steps {
                let goal = if let Some((_, SGoal { pred: Pred::Trait { trait_, args, polarity: Polarity::Positive }, .. }))
                    = self.solver.why_goal(&mut *self.terms, st.input)?
                {
                    Some((trait_, args))
                } else {
                    None
                };
                rows.push((st.reached, goal));
            }
        }
        Ok(())
    }

    /// Exclude fill time and prefer the fill's failure over the solver's stop.
    fn finish<R>(self, result: Result<R, blaze_solve::Stop>) -> Result<Result<R, blaze_solve::Stop>, Stop> {
        self.src.reads.count_solve(self.at.saturating_add(self.src.fill_ns));
        self.sr.clear();
        *self.rounds += self.src.need_rounds;
        match self.src.err {
            Some(e) => Err(e),
            None => Ok(result),
        }
    }
}

impl<'x, 'a, 'f, 'w, 'r, W: World> Pull<'x, 'a, 'f, 'w, 'r, W> {
    fn new(facts: &'x mut FactCache<'f>, rows: &'x mut BodyRows<'a>, reads: &'x mut Reads<'w, 'r, W>, alloc: Alloc<'a>, spec_depth: u8) -> Self {
        facts.bind_scope(reads);
        Pull {
            facts,
            rows,
            reads,
            alloc,
            spec_depth,
            need_rounds: 0,
            fill_ns: 0,
            err: None,
            #[cfg(test)]
            stop: false,
        }
    }
}

impl<'a, 'f, W: World> blaze_solve::Source<Terms<'a>> for Pull<'_, 'a, 'f, '_, '_, W> {
    type Facts = FactCache<'f>;
    const PULLS: bool = true;

    fn facts(&self) -> &FactCache<'f> {
        &*self.facts
    }

    fn goals(&self) -> Option<&dyn blaze_solve::share::GoalShare> {
        self.reads.goal_share()
    }

    fn fill(&mut self, tys: &mut Terms<'a>, q: blaze_solve::facts::Question) -> bool {
        if self.err.is_some() {
            return false;
        }
        #[cfg(test)]
        if self.stop {
            return false;
        }
        let at = self.reads.stamp();
        use blaze_solve::facts::Question as Q;
        let r = match q {
            Q::ConstHolds(cond, list) => {
                fill_const_holds(tys, self.facts, self.rows, self.reads, self.alloc, cond, list)
            }
            Q::Specializes(a, b) => {
                fill_specializes(self.facts, self.reads, self.alloc, self.spec_depth, &mut self.need_rounds, a, b)
            }
            Q::TraitDef(_) | Q::Impls(..) | Q::ImplHeader(_) | Q::Adt(_) | Q::FnSig(_)
            | Q::Assoc(_) | Q::Opaque(_) | Q::Lang(_) | Q::IsLocal(_) | Q::OpaqueHidden(_)
            | Q::AdtAlwaysSized(_) => self.facts.fill(q, self.reads),
        };
        self.fill_ns += self.reads.stamp().saturating_sub(at);
        match r {
            Ok(()) => true,
            Err(e) => {
                self.err = Some(e);
                false
            }
        }
    }
}

/// Answers the solver's `Specializes(a, b)` (specialize.rs `specializes`, RFC 1210) in a
/// context of its own: impl `a`'s parameters are rigid `Param(i)` there and its
/// where-clauses the only assumptions, which in the asking context would name the body's own
/// parameters and stand beside the body's where-clauses. The answer is a fact of the two
/// impls, kept in `facts` for the rest of the asking context.
fn fill_specializes<W: World>(
    facts: &mut FactCache<'_>,
    reads: &mut Reads<'_, '_, W>,
    alloc: Alloc<'_>,
    spec_depth: u8,
    need_rounds: &mut u64,
    a: SDef,
    b: SDef,
) -> Result<(), Stop> {
    if facts.has(blaze_solve::facts::Question::Specializes(a, b)) {
        return Ok(());
    }
    if spec_depth >= MAX_SPEC_DEPTH {
        return Err(CheckError::Limit(crate::error::Limit::Specialization).into());
    }
    let (ka, kb) = (ItemKey(a.0), ItemKey(b.0));
    let Some(ha) = reads.impl_header(ka)? else {
        return Err(CheckError::Malformed(crate::error::Malformed::NoRecord(crate::world::Question::ImplHeader(ka))).into());
    };
    let Some(trait_) = ha.trait_ else {
        return Err(CheckError::Malformed(crate::error::Malformed::NoRecord(crate::world::Question::ImplHeader(ka))).into());
    };
    if reads.impl_header(kb)?.is_some_and(|hb| hb.trait_ == Some(trait_) && !may_specialize_headers(&ha, &hb)) {
        facts.keep_specializes(a, b, false);
        return Ok(());
    }
    // A fact of two impls, asked of their headers alone (no body's opaque in it).
    let got = with_worker(alloc, |inner| {
        inner.spec_depth = spec_depth + 1;
        let result = crate::specialize::specializes(inner, reads, ka, kb, trait_);
        *need_rounds += inner.need_rounds;
        result
    });
    let v = match got {
        Ok(v) => v,
        Err(crate::instance::ResolveError::Missing(q)) => return Err(Stop::Need(q)),
        Err(crate::instance::ResolveError::Check(e)) => return Err(e.into()),
        // Two impls of different traits: the solver asks only of two impl candidates of
        // one goal, so this is a malformed question.
        Err(crate::instance::ResolveError::NoImpl { item, .. }) => {
            return Err(CheckError::Malformed(crate::error::Malformed::NoRecord(crate::world::Question::ImplHeader(item))).into());
        }
        Err(crate::instance::ResolveError::Overlap { first, .. } | crate::instance::ResolveError::NotGround { item: first }) => {
            return Err(CheckError::Malformed(crate::error::Malformed::NoRecord(crate::world::Question::ImplHeader(first))).into());
        }
    };
    facts.keep_specializes(a, b, v);
    Ok(())
}

/// Fast sound pre-filter for `specializes(a, b)`: returns `false` only when rigid top-level
/// constructors in `hb` (general) and `ha` (specific, with `Param` rigid) definitely cannot unify,
/// skipping full `InferCtx` allocation for disjoint impl pairs (e.g. `impl Add<u8> for u8` vs
/// `impl Add<i32> for i32`). Returns `true` conservatively on any alias, opaque, error, or param
/// in `hb`.
fn may_specialize_headers(ha: &crate::world::ImplHeader<'_>, hb: &crate::world::ImplHeader<'_>) -> bool {
    if !may_specialize_ty(ha.types, ha.self_ty, hb.types, hb.self_ty) {
        return false;
    }
    let Ok(a_rest) = ha.types.list(ha.trait_args.list()) else { return true };
    let Ok(b_rest) = hb.types.list(hb.trait_args.list()) else { return true };
    if a_rest.len() != b_rest.len() {
        return false;
    }
    for (&at, &bt) in a_rest.iter().zip(b_rest.iter()) {
        if !may_specialize_ty(ha.types, at, hb.types, bt) {
            return false;
        }
    }
    true
}

fn may_specialize_ty(
    a_tys: crate::portable::PTys<'_>,
    at: crate::portable::PTy,
    b_tys: crate::portable::PTys<'_>,
    bt: crate::portable::PTy,
) -> bool {
    use crate::portable::PNode as N;
    let (Ok(na), Ok(nb)) = (a_tys.node(at), b_tys.node(bt)) else { return true };
    match nb {
        // `b`'s parameters become fresh inference vars, and aliases/opaques/errors may normalize.
        N::Param(_) | N::ConstParam(_) | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error => return true,
        N::Bool
        | N::Char
        | N::Int(_)
        | N::Uint(_)
        | N::Float(_)
        | N::Str
        | N::Never
        | N::Tuple(_)
        | N::Record(_, _)
        | N::Union(_)
        | N::Ref(_, _)
        | N::OutRef(_)
        | N::Ptr(_, _)
        | N::Array(_, _)
        | N::Slice(_)
        | N::Pat(_, _)
        | N::Adt(_, _)
        | N::FnDef(_, _)
        | N::FnPtr(_, _)
        | N::Closure { .. }
        | N::Future(_, _, _)
        | N::Coroutine { .. }
        | N::ConstValue { .. }
        | N::Dynamic(_)
        | N::ExTrait(_, _)
        | N::ExProj { .. }
        | N::ExAuto(_)
        | N::Foreign(_) => {}
    }
    match na {
        // `a`'s aliases/opaques/errors may normalize to `b`'s head.
        N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error => true,
        // `a`'s rigid `Param`/`ConstParam` cannot unify with a non-param rigid constructor in `b`.
        N::Param(_) | N::ConstParam(_) => false,
        N::Bool => matches!(nb, N::Bool),
        N::Char => matches!(nb, N::Char),
        N::Str => matches!(nb, N::Str),
        N::Never => matches!(nb, N::Never),
        N::Int(x) => matches!(nb, N::Int(y) if x == y),
        N::Uint(x) => matches!(nb, N::Uint(y) if x == y),
        N::Float(x) => matches!(nb, N::Float(y) if x == y),
        N::Adt(x, _) => matches!(nb, N::Adt(y, _) if x == y),
        N::FnDef(x, _) => matches!(nb, N::FnDef(y, _) if x == y),
        N::Foreign(x) => matches!(nb, N::Foreign(y) if x == y),
        N::Ref(x, _) => matches!(nb, N::Ref(y, _) if x == y),
        N::OutRef(_) => matches!(nb, N::OutRef(_)),
        N::Ptr(x, _) => matches!(nb, N::Ptr(y, _) if x == y),
        N::Tuple(x) => matches!(nb, N::Tuple(y) if x.len == y.len),
        N::Record(sx, lx) => matches!(nb, N::Record(sy, ly) if sx == sy && lx.len == ly.len),
        N::Union(x) => matches!(nb, N::Union(y) if x.len == y.len),
        N::Array(_, _) => matches!(nb, N::Array(_, _)),
        N::Slice(_) => matches!(nb, N::Slice(_)),
        N::Pat(_, _) => matches!(nb, N::Pat(_, _)),
        N::FnPtr(_, _) => matches!(nb, N::FnPtr(_, _)),
        N::Closure { .. } => matches!(nb, N::Closure { .. }),
        N::Future(_, _, _) => matches!(nb, N::Future(_, _, _)),
        N::Coroutine { .. } => matches!(nb, N::Coroutine { .. }),
        N::ConstValue { .. } => matches!(nb, N::ConstValue { .. }),
        N::Dynamic(_) => matches!(nb, N::Dynamic(_)),
        N::ExTrait(_, _) => matches!(nb, N::ExTrait(_, _)),
        N::ExProj { .. } => matches!(nb, N::ExProj { .. }),
        N::ExAuto(_) => matches!(nb, N::ExAuto(_)),
    }
}

/// Answers the solver's `ConstHolds(cond, list)` (a `where const` condition, blaze's
/// extension): the arguments, terms of this context, exported as a ground table through an
/// [`Exporter`] over `terms`, `facts` and `rows`, which names the condition's record; the answer
/// kept in `facts`. The one body of the answer, for the pull (`Pull::fill`, mid-step) and the
/// test strategy's stop (`InferCtx::fill`).
fn fill_const_holds<'a, 'f, W: World>(
    terms: &mut Terms<'a>,
    facts: &mut FactCache<'f>,
    rows: &mut BodyRows<'a>,
    reads: &mut Reads<'_, '_, W>,
    alloc: Alloc<'a>,
    cond: SDef,
    list: SList,
) -> Result<(), Stop> {
    if crate::u32_to_usize(list.len) > blaze_solve::fold::MAX_WALK {
        return Err(CheckError::Limit(crate::error::Limit::Solver).into());
    }
    let mut args = crate::scratch_vec(alloc);
    with alloc = alloc {
        args.reserve_exact(crate::u32_to_usize(list.len).min(INITIAL_ARGS));
        for i in 0..list.len {
            args.push(terms.list_get(list, i));
        }
    }
    if facts.const_holds_known(cond, &args) {
        return Ok(());
    }
    if let Some(field) = crate::world::row_field(ItemKey(cond.0)) {
        let [row] = args.as_slice() else {
            return Err(CheckError::Malformed(crate::error::Malformed::NotGround { cond: ItemKey(cond.0) }).into());
        };
        let seen = Seen { terms, facts, rows };
        let answer = seen.row_lacks(Ty(row.0), field)?;
        return facts.keep_const_holds(cond, &args, answer);
    }
    let mut ground = crate::portable::PortableTys::new_in(alloc);
    let mut out = crate::scratch_vec(alloc);
    with alloc = alloc {
        out.reserve_exact(args.len().min(INITIAL_ARGS));
        let mut ex = Exporter { terms, facts: &*facts, rows, alloc };
        for &s in args.iter() {
            match crate::instance::export(&mut ex, Ty(s.0), &mut ground, 0)? {
                Some(p) => out.push(p),
                None => return Err(CheckError::Malformed(crate::error::Malformed::NotGround { cond: ItemKey(cond.0) }).into()),
            }
        }
    }
    let got = reads.const_holds(ItemKey(cond.0), &out, ground.view())?;
    facts.keep_const_holds(cond, &args, got)?;
    Ok(())
}

/// Owner-qualified closure and coroutine nodes in dependency order, including nodes
/// reached through another body's checked signature, output, or stored state. A caller
/// converts each appended node before converting its parent and retains its read digest.
pub(super) fn hidden_body_nodes<'w, W: World>(
    question: crate::world::Question, hidden: crate::world::Hidden<'w>, reads: &mut Reads<'w, '_, W>,
    ordered: &mut blaze_own::cap::Vec<(crate::world::Question, crate::world::Hidden<'w>)>,
) -> Result<(), Stop> using alloc: Alloc<'_> {
    use crate::error::{Limit, Malformed, table_alloc};
    use crate::portable::{PNode, PTy};
    use crate::world::{Hidden, Question};

    const MAX_NODES: usize = 65_536;
    // Retain at most one child past the limit to prove exhaustion without
    // reserving a buffer the size of an untrusted portable list.
    struct Children<'v, 'a> {
        values: &'v mut blaze_own::cap::Vec<PTy>,
        alloc: Alloc<'a>,
        result: Result<(), CheckError>,
    }
    impl Extend<PTy> for Children<'_, '_> {
        fn extend<I: IntoIterator<Item = PTy>>(&mut self, iter: I) {
            if self.result.is_ok() {
                let remaining = (MAX_NODES + 1).saturating_sub(self.values.len());
                self.result = with alloc = self.alloc {
                    self.values.try_extend_from_iter(iter.into_iter().take(remaining)).map_err(table_alloc)
                };
            }
        }
    }
    let mut work = crate::scratch_vec(alloc);
    let mut finished = crate::zir::Guarded::new(blaze_hash::cap::Map::new(), alloc);
    let mut children = crate::scratch_vec::<PTy>(alloc);
    work.try_push((question, hidden, false)).map_err(|r| table_alloc(r.why))?;
    while let Some((q, h, leave)) = work.pop() {
        let key = (q, h.ty);
        let node = h.types.node(h.ty)?;
        if leave {
            let _previous = finished.value_mut().try_insert(key, true).map_err(|r| table_alloc(r.why))?;
            if matches!(node, PNode::Closure { .. } | PNode::Coroutine { .. }) {
                ordered.try_push((q, h)).map_err(|r| table_alloc(r.why))?;
            }
            continue;
        }
        match finished.get(&key) {
            Some(true) => continue,
            Some(false) => return Err(CheckError::Malformed(Malformed::BodyRecordCycle { record: q, node: h.ty.0 }).into()),
            None => {}
        }
        if finished.len() >= MAX_NODES || work.len() >= MAX_NODES {
            return Err(CheckError::Limit(Limit::HiddenBodyNodes { record: q, node: h.ty, limit: MAX_NODES }).into());
        }
        let _previous = finished.value_mut().try_insert(key, false).map_err(|r| table_alloc(r.why))?;
        work.try_push((q, h, true)).map_err(|r| table_alloc(r.why))?;
        children.clear();
        if !matches!(node, PNode::Future(..)) {
            let mut sink = Children { values: &mut children, alloc, result: Ok(()) };
            h.types.children_of(node, &mut sink)?;
            sink.result?;
        }
        if children.len() > MAX_NODES.saturating_sub(work.len()) {
            return Err(CheckError::Limit(Limit::HiddenBodyNodes { record: q, node: h.ty, limit: MAX_NODES }).into());
        }
        for &child in children.iter() {
            if child.0 >= h.ty.0 {
                return Err(CheckError::Malformed(Malformed::TypeOrder { node: h.ty.0, child: child.0 }).into());
            }
            work.try_push((q, Hidden { ty: child, types: h.types }, false)).map_err(|r| table_alloc(r.why))?;
        }
        match node {
            PNode::Coroutine { owner, ordinal, .. } => {
                let key = Question::Coroutine(owner, ordinal);
                let facts = reads.coroutine(owner, ordinal)?.ok_or(CheckError::Malformed(Malformed::NoRecord(key)))?;
                if work.len() > MAX_NODES - 2 {
                    return Err(CheckError::Limit(Limit::HiddenBodyNodes { record: q, node: h.ty, limit: MAX_NODES }).into());
                }
                for ty in [facts.output, facts.interior] {
                    work.try_push((key, Hidden { ty, types: facts.types }, false)).map_err(|r| table_alloc(r.why))?;
                }
            }
            PNode::Closure { owner, ordinal, .. } => {
                let key = Question::Closure(owner, ordinal);
                let (facts, env) = reads.closure(owner, ordinal)?.ok_or(CheckError::Malformed(Malformed::NoRecord(key)))?;
                if work.len() > MAX_NODES - 1 - usize::from(env.is_some()) {
                    return Err(CheckError::Limit(Limit::HiddenBodyNodes { record: q, node: h.ty, limit: MAX_NODES }).into());
                }
                work.try_push((key, Hidden { ty: facts.sig, types: facts.types }, false)).map_err(|r| table_alloc(r.why))?;
                if let Some(ty) = env {
                    work.try_push((key, Hidden { ty, types: facts.types }, false)).map_err(|r| table_alloc(r.why))?;
                }
            }
            PNode::Future(block, ..) => {
                let why = if let Question::Coroutine(owner, ordinal) = q {
                    Malformed::NestedFutureIdentity { owner, ordinal, block, reader: None }
                } else {
                    Malformed::FutureOutsideOwner { block, reader: None }
                };
                return Err(CheckError::Malformed(why).into());
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
            | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Param(_) | PNode::Alias { .. }
            | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
    Ok(())
}

impl<W: World> crate::instance::Asked<'_, '_, '_, W> {
    /// A nominal coroutine carries the defining item's arguments. Its output and
    /// stored types come from the same read used to lower that type in a body.
    pub(crate) fn import_coroutine(
        &mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: TyList, depth: u32,
    ) -> Result<Ty, Stop> {
        let q = crate::world::Question::Coroutine(owner, ordinal);
        // Instance selection can use a coroutine's nominal identity and output
        // before flow has determined the saved locals. Leave its witness open:
        // a structural auto-trait obligation must then remain ambiguous. Body
        // analysis still requires an exact witness for this import.
        let facts = match cx.mode {
            TypingMode::PostAnalysis => self.reads.coroutine_record(owner, ordinal)?,
            TypingMode::Analysis | TypingMode::Coherence => self.reads.coroutine(owner, ordinal)?,
        }
            .ok_or(CheckError::Malformed(crate::error::Malformed::NoRecord(q)))?;
        let mut subst = crate::scratch_vec(cx.alloc());
        with alloc = cx.alloc() {
            subst.reserve_exact(crate::u32_to_usize(cx.list_len(args)).min(INITIAL_ARGS));
            for i in 0..cx.list_len(args) {
                subst.push(cx.list_get(args, i));
            }
        }
        let mut import_field = |p| {
            crate::instance::import(cx, self, facts.types, p, &subst, depth).map_err(|e| match e {
                Stop::Error(CheckError::Malformed(crate::error::Malformed::FutureOutsideOwner { block, reader })) => {
                    CheckError::Malformed(crate::error::Malformed::NestedFutureIdentity { owner, ordinal, block, reader }).into()
                }
                other @ (Stop::Need(_) | Stop::Error(_)) => other,
            })
        };
        let output = import_field(facts.output)?;
        let interior = match facts.is {
            crate::InteriorIs::Exact => import_field(facts.interior)?,
            crate::InteriorIs::Superset => cx.fresh(VarKind::Ty)?,
        };
        Ok(cx.imported_coroutine(owner, ordinal, args, output, interior)?)
    }
}

impl<'a, 'f> InferCtxIn<'a, 'f> {
    /// The allocator the check's caller handed in (D102): what this check's scratch lives in.
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// A block imported at the root of writeback uses the owner's identity arguments.
    /// Inside a signature the enclosing import supplies its substitution.
    pub(crate) fn instance_owner_args(
        &mut self, owner: ItemKey, count: u32, consts: &[(u32, crate::portable::PTy)], subst: &[Ty],
    ) -> Result<TyList, CheckError> {
        if subst.len() == crate::u32_to_usize(count) {
            return self.mk_list(subst);
        }
        if !subst.is_empty() {
            return Err(CheckError::Malformed(crate::error::Malformed::CoroutineSubstitution {
                owner, expected: count, given: subst.len(),
            }));
        }
        if crate::u32_to_usize(count) > blaze_solve::fold::MAX_WALK {
            return Err(CheckError::Limit(crate::error::Limit::Interner));
        }
        let mut args = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            args.reserve_exact(crate::u32_to_usize(count).min(INITIAL_ARGS));
            for i in 0..count {
                let is_const = consts.binary_search_by_key(&i, |&(index, _)| index).is_ok();
                args.push(self.mk(if is_const { TyView::ConstParam(i) } else { TyView::Param(i) })?);
            }
        }
        self.mk_list(&args)
    }

    /// The solver term for a portable coroutine instance. Its bounds use the first
    /// two elements. Unification includes every owner argument, even when absent
    /// from the stored state and output. (`pub(crate)`: stalled.rs imports another fn's
    /// coroutine record through it.)
    pub(crate) fn imported_coroutine(&mut self, owner: ItemKey, ordinal: u32, args: TyList, output: Ty, interior: Ty) -> Result<Ty, CheckError> {
        let def = self.terms.bdef(SDef(crate::coroutine_id::coroutine_def(owner, ordinal)));
        let list = self.blist(args);
        let n = self.terms.cx.tys.list_len(list);
        let mut all = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            all.reserve_exact(crate::u32_to_usize(n).min(INITIAL_ARGS) + 2);
            all.push(self.bty(output).arg());
            all.push(self.bty(interior).arg());
            for i in 0..n {
                let arg = self.terms.cx.tys.list_get(list, i).ok_or(CheckError::Malformed(
                    crate::error::Malformed::Unreadable { node: args.0, what: crate::error::Unreadable::PastEnd { index: i } },
                ))?;
                all.push(arg);
            }
        }
        let all = self.terms.cx.tys.mk_list(&all);
        let made = self.terms.cx.tys.coroutine(def, all);
        self.rows.foreign_coroutines.push(ForeignCoroutine { made, owner, ordinal, args, output, interior });
        Ok(Ty(made.node().bits()))
    }

    /// Imports a future from the body currently being written back. Use its nominal
    /// identity here so exporting the selected impl's arguments never exports a local
    /// expression id. The output and interior are types of this same body.
    pub(crate) fn import_instance_future<S: crate::instance::ClosureSource>(
        &mut self, source: &mut S,
        body: &crate::body::BodyView<'_>, block: ExprId, owner_args: TyList,
        types: crate::portable::PTys<'_>, output: crate::portable::PTy, interior: crate::portable::PTy,
        subst: &[Ty], depth: u32,
    ) -> Result<Ty, S::Error> {
        let Some(ordinal) = crate::coroutine_id::coroutine_ordinal(body, block) else {
            let at = if block.ix() < body.exprs.len() { block } else { body.root };
            return Err(CheckError::Malformed(crate::error::Malformed::FutureIdentity {
                owner: body.owner, block, at: body.expr_range(at),
            }).into());
        };
        let output = crate::instance::import(self, source, types, output, subst, depth)?;
        let interior = crate::instance::import(self, source, types, interior, subst, depth)?;
        Ok(self.imported_coroutine(body.owner, ordinal, owner_args, output, interior)?)
    }
}

impl<'a> InferCtxIn<'a, 'a> {
    /// A context that checks a body, or answers a question asked while bodies are checked
    /// (`TypingMode::Analysis`): an opaque type outside its defining body is rigid, only its
    /// item bounds usable (the Reference, "Impl trait", "Abstract return types"); an auto
    /// trait still sees its hidden type (blaze-solve structural.rs).
    pub fn analysis_in(alloc: Alloc<'a>) -> InferCtx<'a> {
        InferCtxIn::in_mode(alloc, FactCache::new_in(alloc), TypingMode::Analysis)
    }

    /// A context that answers a question AFTER type checking, at an instance's ground
    /// arguments (instance.rs `resolve_instance`, `select_impl`, `normalize_projection`,
    /// `holds`: instance resolution, layout, drop glue, a constant's evaluation):
    /// `TypingMode::PostAnalysis`, every opaque type with a hidden type normalizes to it, one
    /// layer per normalization (blaze-solve alias.rs `normalize_opaque_type`). A where-clause
    /// `<F as FnOnce<()>>::Output == U` with `F` a fn returning `impl Trait` and `U` that
    /// opaque's hidden type holds only so (suite/opaque_hidden_closure.rs).
    pub fn post_analysis_in(alloc: Alloc<'a>) -> InferCtx<'a> {
        InferCtxIn::in_mode(alloc, FactCache::new_in(alloc), TypingMode::PostAnalysis)
    }

    /// [`InferCtx::analysis_in`] under its old name, for the callers outside this crate's
    /// writer's files until the one rewrite of every site (`InferCtx::new_in($A)` to
    /// `InferCtx::analysis_in($A)`) removes it: a new caller names its mode.
    pub fn new_in(alloc: Alloc<'a>) -> InferCtx<'a> {
        InferCtxIn::in_mode(alloc, FactCache::new_in(alloc), TypingMode::Analysis)
    }
}

impl<'a, 'f> InferCtxIn<'a, 'f> {
    /// A context for checking a body using a caller-owned [`FactCache<'f>`] whose lifetime `'f`
    /// is independent of this round's scratch allocator `alloc` (`'a`), so the caller can reclaim
    /// the round's entire scratch frame between check rounds while keeping a stretch-reused
    /// fact cache alive.
    pub fn analysis_with_facts_in(alloc: Alloc<'a>, facts: FactCache<'f>) -> InferCtxIn<'a, 'f> {
        InferCtxIn::in_mode(alloc, facts, TypingMode::Analysis)
    }

    /// Return facts and empty columns. No round allocation escapes with them.
    pub fn into_facts(mut self) -> FactCache<'f> {
        if !self.buffers.oversized() && self.buffers.obs.allocator().same(self.facts.alloc()) {
            self.buffers.clear();
            self.facts.idle_buffers = Some(self.buffers);
        }
        self.facts
    }

    /// Attach a request table to this checker when the world does not own
    /// one. Scope identity still comes from World::impl_scope_fingerprint.
    /// Without it, proofs stay local to the checker or its recorder.
    pub fn with_obligation_cache(mut self, cache: &'a crate::SharedObligationCache<'a>) -> Self {
        self.shared_obligations = Some(cache);
        self
    }

    /// A cached impl must not skip pending work that try_impl's select_all
    /// would otherwise have performed, or consume another probe's errors.
    pub(crate) fn isolated_selection(&self) -> bool {
        self.env_clauses.is_empty() && self.obs_floor == self.buffers.obs.len()
            && self.error_at == self.buffers.errors.len() && self.rows.malformed.get().is_none() && !self.observe_roots
    }

    fn in_mode(alloc: Alloc<'a>, mut facts: FactCache<'f>, mode: TypingMode) -> InferCtxIn<'a, 'f> {
        let buffers = facts.idle_buffers.take().unwrap_or_else(|| scratch::BodyBuffers::new_in(facts.alloc()));
        InferCtxIn {
            mode,
            norm_memo: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            alloc,
            terms: Terms::new_in(alloc),
            obligations: crate::obligation_cache::ObligationCache::new_in(alloc),
            shared_obligations: None,
            facts,
            solver: Solver::new_in(alloc),
            observe_roots: false,
            env_clauses: Vec::new_in(alloc),
            env: None,
            buffers,
            obs_floor: 0,
            first_pending_ob: 0,
            first_active_ob: 0,
            obs_2arg_by_trait: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            obs_rollback_epoch: 0,
            closure_obs: ClosureObsCache::new_in(alloc),
            error_at: 0,
            rows: BodyRows::new_in(alloc),
            solver_reads: Vec::new_in(alloc),
            fulfill: Some(Fulfill::new_in(alloc)),
            fulfill_env: None,
            fulfill_registered: 0,
            fulfill_undo: 0,
            fulfill_bindings: 0,
            fulfill_dirty: true,
            need_rounds: 0,
            spec_depth: 0,
            #[cfg(test)]
            plant: InferPlant::None,
            #[cfg(test)]
            stop_for_facts: false,
        }
    }

    /// Notes that handle `node` could not be read (`what`), keeping the first such note, and
    /// gives `stand_in` (the error type, an empty list) for the read to go on with: the body's
    /// check fails with the note when it ends (`TypeCtx::take_malformed`).
    fn unreadable<T>(&self, node: u32, what: crate::error::Unreadable, stand_in: T) -> T {
        self.seen().unreadable(node, what, stand_in)
    }

    /// The shared view of this context's terms ([`Seen`]).
    fn seen(&self) -> Seen<'_, 'a, 'f> {
        Seen { terms: &self.terms, facts: &self.facts, rows: &self.rows }
    }

    /// The parts of this context a ground export reads and adopts into ([`Exporter`]).
    pub(crate) fn exporter(&mut self) -> Exporter<'_, 'a, 'f> {
        Exporter { terms: &mut self.terms, facts: &self.facts, rows: &mut self.rows, alloc: self.alloc }
    }

    /// The `AmbiguityByOrder` plant: each pending trait obligation whose self type has a shape
    /// takes the first impl of its bucket whose header unifies.
    #[cfg(test)]
    fn settle_by_order<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        for i in self.obs_floor.max(self.first_pending_ob)..self.buffers.obs.len() {
            if self.buffers.state[i] != State::Pending {
                continue;
            }
            let Goal::Trait { trait_, args } = self.buffers.obs[i].goal else { continue };
            let self_ty = self.list_get(args, 0);
            let self_ty = self.shallow_resolve(self_ty);
            let Some(shape) = crate::impl_tree::shape_of(self.view(self_ty), self) else { continue };
            for &imp in reads.impls_of(trait_, shape)? {
                let Some(h) = reads.impl_header(imp)? else { continue };
                if h.trait_ != Some(trait_) || h.polarity != crate::world::ImplPolarity::Positive {
                                    continue;
                                }
                let s = self.snapshot();
                if crate::instance::unify_header(self, &h, args)?.is_some() {
                    self.commit(s);
                    break;
                }
                self.rollback_to(s);
            }
        }
        Ok(())
    }

    /// Obligations registered and not yet rolled back (the tests' undo check).
    pub fn pending_len(&self) -> usize {
        self.buffers.obs.len()
    }

    /// Adds what this context's solver did into `s` (a measurement: asks.rs `Solve`).
    pub fn add_solver_counts(&self, s: &mut crate::asks::Solve) {
        s.refills += self.need_rounds;
        s.stats.add(&self.solver.stats());
    }

    /// Keeps a digest of each ground root goal the solver searches from now on (blaze-solve
    /// `Solver::keep_root_keys`: a measurement of goals shared across bodies).
    pub fn keep_root_keys(&mut self) {
        self.observe_roots = true;
        self.solver.keep_root_keys();
    }

    /// The shared goals this context's solver took (blaze-solve share.rs `GoalHit`): the one
    /// read each hit names, for the body's result.
    pub fn goal_hits(&self) -> &[blaze_solve::share::GoalHit] {
        self.solver.goal_hits()
    }

    /// The digests kept since [`InferCtx::keep_root_keys`].
    pub fn root_keys(&self) -> &[u64] {
        self.solver.root_keys()
    }

    /// Traces the trait goals `ask` names from now on (blaze-solve witness.rs, "the trait-goal
    /// trace"): a measurement for tests, off by default.
    pub fn trace_trait_goals(&mut self, ask: blaze_solve::witness::TraceAsk) {
        self.observe_roots = true;
        self.solver.trace_on(ask);
    }

    /// The trace kept since [`InferCtx::trace_trait_goals`], ending it.
    pub fn take_trace(&mut self) -> Option<blaze_solve::witness::Trace<'a>> {
        self.solver.take_trace()
    }

    /// Interns a canonical finite const value-set pattern type (`base is in CONST_SLICE`) in this
    /// inference context, mirroring [`crate::portable::PortableTys::pattern_const_set`].
    pub fn mk_pattern_const_set(&mut self, base: Ty, member_digests: &[u128]) -> Result<Ty, CheckError> {
        let (digests, n) = crate::portable::canonical_const_set(member_digests)?;
        let tag = self.mk(TyView::Never)?;
        let u128_ty = self.mk(TyView::Uint(crate::ids::UintTy::U128))?;
        let mut terms = [tag; 1 + crate::portable::MAX_PATTERN_SET_MEMBERS];
        let terms = terms.get_mut(..=n).ok_or(CheckError::Limit(crate::error::Limit::PatternSetMembers))?;
        for (slot, digest) in terms.iter_mut().skip(1).zip(digests) {
            *slot = self.mk(TyView::ConstValue { ty: u128_ty, bits: digest })?;
        }
        let list = self.mk_list(terms)?;
        self.mk(TyView::Pat(base, list))
    }

    fn const_set_parts(
        &mut self,
        pat: Ty,
    ) -> Option<(Ty, [u128; crate::portable::MAX_PATTERN_SET_MEMBERS], usize)> {
        let pat = self.shallow_resolve(pat);
        let TyView::Pat(base, list) = self.view(pat) else { return None };
        let len = crate::u32_to_usize(self.list_len(list));
        if len < 2 || len - 1 > crate::portable::MAX_PATTERN_SET_MEMBERS {
            return None;
        }
        if !matches!(self.view(self.list_get(list, 0)), TyView::Never) {
            return None;
        }
        let mut out = [0u128; crate::portable::MAX_PATTERN_SET_MEMBERS];
        let n = len - 1;
        for (index, slot) in (1..self.list_len(list)).zip(out.iter_mut()) {
            let elem = self.list_get(list, index);
            let TyView::ConstValue { ty, bits } = self.view(elem) else { return None };
            if !matches!(self.view(ty), TyView::Uint(crate::ids::UintTy::U128)) {
                return None;
            }
            *slot = bits;
        }
        Some((base, out, n))
    }

    /// Whether `sub` and `sup` are canonical finite const value-set pattern types over the same
    /// base type with `members(sub) ⊆ members(sup)` (`(SemVer is in OLD) <: (SemVer is in ALL)`).
    pub fn const_set_is_subset(&mut self, sub: Ty, sup: Ty) -> bool {
        let Some((sub_base, sub_digests, sub_n)) = self.const_set_parts(sub) else { return false };
        let Some((sup_base, sup_digests, sup_n)) = self.const_set_parts(sup) else { return false };
        let (sb, pb) = (self.shallow_resolve(sub_base), self.shallow_resolve(sup_base));
        let same_base = sb == pb || matches!((self.resolve(sb), self.resolve(pb)), (Ok(x), Ok(y)) if x == y);
        same_base && sub_digests.get(..sub_n).zip(sup_digests.get(..sup_n))
            .is_some_and(|(sub, sup)| crate::portable::sorted_digests_is_subset(sub, sup))
    }

    pub(crate) fn imported_closure(
        &mut self, owner: ItemKey, ordinal: u32, args: TyList, sig: Ty, kind: crate::ty::ClosureKind, upvars: Option<Ty>,
    ) -> Result<Ty, CheckError> {
        use blaze_solve::term::{CLOSURE_FN, CLOSURE_FN_MUT, CLOSURE_FN_ONCE};
        let def = self.terms.bdef(SDef(crate::coroutine_id::closure_of_def(owner, ordinal)));
        let k = match kind {
            crate::ty::ClosureKind::Fn => CLOSURE_FN,
            crate::ty::ClosureKind::FnMut => CLOSURE_FN_MUT,
            crate::ty::ClosureKind::FnOnce => CLOSURE_FN_ONCE,
        };
        let k = self.terms.cx.tys.const_value(blaze_ty::Ty::uint(blaze_ty::UintTy::Usize), u128::from(k));
        let solver_sig = self.rust_call_sig(sig)?;
        let env = match upvars {
            Some(t) => self.bty(t),
            None => self.terms.cx.tys.foreign(def),
        };
        let bl = self.blist(args);
        let n = self.terms.cx.tys.list_len(bl);
        let mut all = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            all.reserve_exact(crate::u32_to_usize(n).min(INITIAL_ARGS) + 3);
            for i in 0..n {
                let a = self.terms.cx.tys.list_get(bl, i).ok_or(CheckError::Malformed(crate::error::Malformed::Unreadable {
                    node: args.0, what: crate::error::Unreadable::PastEnd { index: i },
                }))?;
                all.push(a);
            }
            all.extend_from_iter([k.arg(), solver_sig.arg(), env.arg()]);
        }
        let l = self.terms.cx.tys.mk_list(&all);
        let made = self.terms.cx.tys.closure(def, l);
        self.rows.foreign.push(ForeignClosure { made, owner, ordinal, args, sig, kind });
        Ok(Ty(made.node().bits()))
    }

    fn node(&self, bits: u32) -> Node {
        self.seen().node(bits)
    }

    fn list_arg(&self, t: Ty) -> Result<blaze_ty::Arg, CheckError> {
        self.node(t.0).arg().ok_or(CheckError::Malformed(crate::error::Malformed::Sort { node: t.0 }))
    }

    fn bty(&self, t: Ty) -> blaze_ty::Ty {
        self.seen().bty(t)
    }

    /// Files `t` when it is a closure or async block term the SOLVER made ([`Exporter::adopt`]).
    pub(crate) fn adopt(&mut self, t: Ty) -> Result<(), CheckError> {
        self.exporter().adopt(t)
    }
}

impl<'x, 'a, 'f> Seen<'x, 'a, 'f> {
    /// Notes that handle `node` could not be read (`what`), keeping the first such note, and
    /// gives `stand_in` (`InferCtx::unreadable`).
    fn unreadable<T>(self, node: u32, what: crate::error::Unreadable, stand_in: T) -> T {
        let first = self.rows.malformed.take();
        self.rows.malformed.set(Some(first.unwrap_or(crate::error::Malformed::Unreadable { node, what })));
        stand_in
    }

    fn node(self, bits: u32) -> Node {
        match self.terms.cx.tys.node_at(bits) {
            Some(n) => n,
            None => self.unreadable(bits, crate::error::Unreadable::NotInArena, blaze_ty::Ty::ERROR.node()),
        }
    }

    fn live_node(self, bits: u32) -> Node {
        match self.terms.live_node(STy(bits)) {
            Ok(n) => n,
            Err(e) => self.unreadable(bits, crate::error::Unreadable::Resolve(e), blaze_ty::Ty::ERROR.node()),
        }
    }

    fn bty(self, t: Ty) -> blaze_ty::Ty {
        match self.node(t.0).as_ty() {
            Some(t) => t,
            None => self.unreadable(t.0, crate::error::Unreadable::NotAType, blaze_ty::Ty::ERROR),
        }
    }

    fn existential_list(self, owner: blaze_ty::Ty) -> Option<blaze_ty::List> {
        let tys = &self.terms.cx.tys;
        let pred = tys.as_pred(owner)?;
        if let blaze_ty::PredKind::ExTrait(_, l) | blaze_ty::PredKind::ExProjection(_, l) = tys.pred_kind(pred) {
            return Some(l);
        }
        None
    }

    /// Only existential argument lists carry a region prefix. The public
    /// type view indexes the remaining types, consts and projection term.
    fn list_parts(self, l: TyList) -> (blaze_ty::List, usize) {
        let node = self.node(l.0);
        if let Some(list) = node.as_list() {
            return (list, 0);
        }
        if let Some(owner) = node.as_ty() {
            if let TyKind::Dynamic(list, _) | TyKind::FnPtr(list, _) = self.terms.cx.tys.ty_kind(owner) {
                return (list, 0);
            }
            if let Some(list) = self.existential_list(owner) {
                let n = self.terms.cx.tys.list(list).partition_point(|arg| arg.region().is_some());
                return (list, n);
            }
        }
        self.unreadable(l.0, crate::error::Unreadable::NotAList, (blaze_ty::List::EMPTY, 0))
    }

    fn blist(self, l: TyList) -> blaze_ty::List {
        self.list_parts(l).0
    }

    fn existential_regions(self, t: Ty) -> &'x [blaze_ty::Arg] {
        let Some(ty) = self.node(t.0).as_ty() else { return &[] };
        let Some(l) = self.existential_list(ty) else { return &[] };
        let args = self.terms.cx.tys.list(l);
        let prefix = args.partition_point(|arg| arg.region().is_some());
        match args.get(..prefix) {
            Some(regions) => regions,
            None => self.unreadable(t.0, crate::error::Unreadable::NotAList, &[]),
        }
    }

    /// Only called after deep resolution by the solver. Walk the tail alone,
    /// including schemas introduced by substitution from another table.
    fn row_lacks(self, mut row: Ty, field: Name) -> Result<blaze_solve::facts::ConstHolds, CheckError> {
        use blaze_solve::facts::ConstHolds;
        use crate::error::{Limit, Malformed};
        for _ in 0..blaze_solve::fold::MAX_WALK {
            let TyView::Record(schema, fields) = self.view(row) else {
                return Ok(ConstHolds::False);
            };
            let malformed = || CheckError::Malformed(Malformed::Sort { node: row.0 });
            let names: &[Name] = if schema == RecordSchema::EMPTY || schema == RecordSchema::OPEN_EMPTY {
                &[]
            } else {
                self.facts.schema_names(schema).ok_or_else(malformed)?
            };
            let len = self.list_len(fields);
            let open = RecordSchema::is_open_arity(names.len(), len);
            let expected = if open {
                RecordSchema::of_open_sorted_names(names)
            } else {
                RecordSchema::of_sorted_names(names)
            };
            if schema != expected || (!open && names.len() != crate::u32_to_usize(len)) {
                return Err(malformed());
            }
            if names.contains(&field) {
                return Ok(ConstHolds::False);
            }
            if !open {
                return Ok(ConstHolds::True);
            }
            row = self.list_get(fields, len.checked_sub(1).ok_or_else(malformed)?);
        }
        Err(CheckError::Limit(Limit::Steps))
    }

    fn list_len(self, l: TyList) -> u32 {
        let (list, prefix) = self.list_parts(l);
        match u32::try_from(prefix) {
            Ok(n) if n <= self.terms.cx.tys.list_len(list) => self.terms.cx.tys.list_len(list) - n,
            Ok(_) | Err(_) => self.unreadable(l.0, crate::error::Unreadable::NotAList, 0),
        }
    }

    fn list_get(self, l: TyList, i: u32) -> Ty {
        let (list, prefix) = self.list_parts(l);
        let Ok(prefix) = u32::try_from(prefix) else {
            return self.unreadable(l.0, crate::error::Unreadable::NotAList, Ty(blaze_ty::Ty::ERROR.node().bits()));
        };
        match i.checked_add(prefix).and_then(|index| self.terms.cx.tys.list_get(list, index)) {
            Some(a) => Ty(a.bits()),
            None => self.unreadable(l.0, crate::error::Unreadable::PastEnd { index: i }, Ty(blaze_ty::Ty::ERROR.node().bits())),
        }
    }

    /// The closure of another body this context made whose owner's arguments, with the
    /// variables bound since resolved, are `l`'s: the solver rebuilds `{closure#0 of gen<?T>}`
    /// as `{closure#0 of gen<u8>}` once `?T = u8`, a new term of the same closure. Each
    /// argument is compared after a shallow probe: a variable nested inside an argument
    /// (`gen::<Vec<?T>>`) is not seen through, and its closure stays unviewable (a panic).
    fn foreign_resolved(self, d: blaze_ty::Def, l: blaze_ty::List) -> Option<&'x ForeignClosure> {
        let tys = &self.terms.cx.tys;
        let n = tys.list_len(l);
        let same = |a: blaze_ty::Arg, b: blaze_ty::Arg| match (a.ty(), b.ty()) {
            (Some(x), Some(y)) => {
                self.terms.live_node(STy(a.bits())).is_ok()
                    && self.terms.live_node(STy(b.bits())).is_ok()
                    && self.terms.cx.probe(x) == self.terms.cx.probe(y)
            }
            (None, _) | (Some(_), None) => a == b,
        };
        self.rows.foreign.iter().find(|f| {
            let TyKind::Closure(d2, l2) = tys.ty_kind(f.made) else { return false };
            d2 == d
                && tys.list_len(l2) == n
                && (0..n.saturating_sub(3)).all(|i| match (tys.list_get(l, i), tys.list_get(l2, i)) {
                    (Some(a), Some(b)) => same(a, b),
                    (None, _) | (Some(_), None) => false,
                })
        })
    }

    /// One level of `t`. A handle it cannot view is noted (`unreadable`) and viewed as the error
    /// type: the body's check then fails with it by name (rule 20), never the process.
    fn view(self, t: Ty) -> TyView {
        use crate::error::Unreadable as U;
        let tys = &self.terms.cx.tys;
        let ty = |x: blaze_ty::Ty| Ty(x.node().bits());
        let list = |l: blaze_ty::List| TyList(l.node().bits());
        let key = |d: blaze_ty::Def| ItemKey(def_of(tys.item_key(d)));
        let bad = |what: U| self.unreadable(t.0, what, TyView::Error);
        if let Some(c) = self.node(t.0).as_const() {
            return match tys.const_kind(c) {
                ConstKind::Value(vt, bits) => TyView::ConstValue { ty: ty(vt), bits },
                ConstKind::Param(i) => TyView::ConstParam(i),
                ConstKind::Var(v) => TyView::ConstInfer(Var { kind: VarKind::Const, index: v }),
                ConstKind::Error => TyView::Error,
                ConstKind::Bound(..) | ConstKind::Placeholder(..) | ConstKind::Unevaluated(..) | ConstKind::Canonical(_) => bad(U::NoView),
            };
        }
        match tys.ty_kind(self.bty(t)) {
            TyKind::Bool => TyView::Bool,
            TyKind::Char => TyView::Char,
            TyKind::Int(i) => TyView::Int(typeck_int(i)),
            TyKind::Uint(u) => TyView::Uint(typeck_uint(u)),
            TyKind::Float(f) => TyView::Float(typeck_float(f)),
            TyKind::SubByteInt(sb) => {
                if sb.is_signed() {
                    match crate::ids::IntTy::bits(sb.bit_width()) {
                        Some(i) => TyView::Int(i),
                        None => bad(U::NoView),
                    }
                } else {
                    match crate::ids::UintTy::bits(sb.bit_width()) {
                        Some(u) => TyView::Uint(u),
                        None => bad(U::NoView),
                    }
                }
            }
            TyKind::SmallFloat(_) => TyView::Float(crate::ids::FloatTy::F16),
            TyKind::Str => TyView::Str,
            TyKind::Never => TyView::Never,
            TyKind::Tuple(l) => TyView::Tuple(list(l)),
            TyKind::Record(s, l) => TyView::Record(RecordSchema(s), list(l)),
            TyKind::Union(l) => TyView::Union(list(l)),
            TyKind::Ref(_, p, m) => TyView::Ref(mutbl(m), ty(p)),
            TyKind::OutRef(_, p) => TyView::OutRef(ty(p)),
            TyKind::RawPtr(p, m) => TyView::Ptr(mutbl(m), ty(p)),
            TyKind::Array(e, n) => TyView::Array(ty(e), Ty(n.node().bits())),
            TyKind::Slice(e) => TyView::Slice(ty(e)),
            TyKind::Pat(b, l) => TyView::Pat(ty(b), list(l)),
            TyKind::Adt(d, l) => TyView::Adt(key(d), list(l)),
            TyKind::FnDef(d, l) => TyView::FnDef(key(d), list(l)),
            TyKind::FnPtr(l, h) => {
                let io = if h.bound_vars() == 0 && h.declared_effects().is_none() { list(l) } else { TyList(t.0) };
                match terms::s_header(h) {
                    Some(header) => TyView::FnPtr(io, header),
                    None => bad(U::NoView),
                }
            }
            TyKind::Closure(d, l) => {
                let k = def_of(tys.item_key(d));
                // Typeck's view keeps the signature untupled, as the closure was made; the
                // solver's tupled form (`mk`) shares its variables.
                if tys.list_len(l) < 3 {
                    return bad(U::ClosureArgs);
                }
                if let Some(r) = self.rows.closures.get(&k) {
                    return TyView::Closure(r.expr, r.sig);
                }
                let made = self.bty(t);
                let exact = self.rows.foreign.iter().find(|f| f.made == made);
                let Some(f) = exact.or_else(|| self.foreign_resolved(d, l)) else {
                    return bad(U::ClosureUnmade);
                };
                let Some(env) = tys.list_get(l, tys.list_len(l) - 1).and_then(blaze_ty::Arg::ty) else {
                    return bad(U::ClosureArgs);
                };
                let upvars = (tys.ty_kind(env) != TyKind::Foreign(d)).then(|| ty(env));
                TyView::ClosureOf { owner: f.owner, ordinal: f.ordinal, args: f.args, sig: f.sig, kind: f.kind, upvars }
            }
            TyKind::Coroutine(d, l) => {
                let k = def_of(tys.item_key(d));
                let made = self.bty(t);
                if let Some(f) = self.rows.foreign_coroutines.iter().find(|f| f.made == made) {
                    return TyView::CoroutineOf { owner: f.owner, ordinal: f.ordinal, args: f.args, output: f.output, interior: f.interior };
                }
                let Some(&e) = self.rows.futures.get(&k) else { return bad(U::FutureUnmade) };
                let at = |i: u32| tys.list_get(l, i).and_then(blaze_ty::Arg::ty).map(ty);
                let (2, Some(o), Some(i)) = (tys.list_len(l), at(0), at(1)) else { return bad(U::FutureArgs) };
                TyView::Future(e, o, i)
            }
            TyKind::Param(i) => TyView::Param(i),
            TyKind::Alias { kind: AliasKind::Opaque, def, args, .. } => TyView::Opaque(key(def), list(args)),
            TyKind::Alias { def, args, .. } => {
                let d = def_of(tys.item_key(def));
                match self.facts.names.get(&d) {
                    Some(&(trait_, name)) => TyView::Alias { trait_, name, args: list(args) },
                    None => bad(U::AliasUnnamed),
                }
            }
            TyKind::TyVar(v) => TyView::Infer(Var { kind: VarKind::Ty, index: v }),
            TyKind::IntVar(v) => TyView::Infer(Var { kind: VarKind::Int, index: v }),
            TyKind::FloatVar(v) => TyView::Infer(Var { kind: VarKind::Float, index: v }),
            TyKind::Error => TyView::Error,
            TyKind::Dynamic(preds, r) => {
                TyView::Dynamic(if r == Region::ERASED { list(preds) } else { TyList(t.0) })
            }
            TyKind::Foreign(d) => TyView::Foreign(key(d)),
            TyKind::NotAType => {
                let Some(p) = tys.as_pred(self.bty(t)) else { return bad(U::NeitherTypeNorPred) };
                let args = |l| {
                    if tys.list_get(l, 0).and_then(blaze_ty::Arg::region).is_some() { TyList(t.0) } else { list(l) }
                };
                match tys.pred_kind(p) {
                    blaze_ty::PredKind::ExTrait(d, l) => TyView::ExTrait(key(d), args(l)),
                    blaze_ty::PredKind::ExAuto(d) => TyView::ExAuto(key(d)),
                    blaze_ty::PredKind::ExProjection(d, l) => {
                        let Some(&(trait_, name)) = self.facts.names.get(&def_of(tys.item_key(d))) else {
                            return bad(U::AliasUnnamed);
                        };
                        TyView::ExProj { trait_, name, args_term: args(l) }
                    }
                    blaze_ty::PredKind::Trait(..) | blaze_ty::PredKind::NotTrait(..) | blaze_ty::PredKind::Projection(..)
                    | blaze_ty::PredKind::RegionOutlives(..) | blaze_ty::PredKind::TypeOutlives(..)
                    | blaze_ty::PredKind::WellFormed(_) | blaze_ty::PredKind::ConstHasType(..)
                    | blaze_ty::PredKind::ConstEvaluatable(_) | blaze_ty::PredKind::Subtype(..)
                    | blaze_ty::PredKind::Coerce(..) | blaze_ty::PredKind::AliasEq(..) | blaze_ty::PredKind::AliasSub(..)
                    | blaze_ty::PredKind::DynCompatible(_) | blaze_ty::PredKind::NormalizesTo(..)
                    | blaze_ty::PredKind::ConstEquate(..) | blaze_ty::PredKind::Ambiguous | blaze_ty::PredKind::NotAPred => bad(U::NoView),
                }
            }
            TyKind::CoroutineClosure(..) | TyKind::CoroutineWitness(..) | TyKind::Bound(..)
            | TyKind::Canonical(_) | TyKind::Placeholder(..) => bad(U::NoView),
        }
    }
}

impl<'x, 'a, 'f> Exporter<'x, 'a, 'f> {
    pub(crate) fn record_names(&self, schema: RecordSchema) -> Option<&[Name]> {
        self.facts.schema_names(schema)
    }

    fn seen(&self) -> Seen<'_, 'a, 'f> {
        Seen { terms: &*self.terms, facts: self.facts, rows: &*self.rows }
    }

    /// The allocator the check's caller handed in (D102).
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// One level of `t` (`TypeCtx::view`, the same body: [`Seen::view`]).
    pub(crate) fn view(&self, t: Ty) -> TyView {
        self.seen().view(t)
    }

    /// Owner-scoped defaults tag of a `TyView::Record` (`0` for untagged records or other types).
    pub(crate) fn record_defaults_tag(&self, t: Ty) -> u64 {
        let Some(b) = self.seen().live_node(t.0).as_ty() else { return 0 };
        let b = self.terms.cx.probe(b);
        self.terms.cx.tys.record_defaults_tag(b)
    }

    pub(crate) fn list_len(&self, l: TyList) -> u32 {
        self.seen().list_len(l)
    }

    pub(crate) fn list_get(&self, l: TyList, i: u32) -> Ty {
        self.seen().list_get(l, i)
    }

    /// `t` with every bound variable replaced (`TypeCtx::resolve`, the same body).
    pub(crate) fn resolve(&mut self, t: Ty) -> Result<Ty, CheckError> {
        let n = self.terms.live_node(STy(t.0))?;
        let n = self.terms.cx.resolve(n);
        if !self.terms.cx.tys.node_flags(n).has(blaze_ty::Flags::RE_INFER) {
            return Ok(Ty(n.bits()));
        }
        // The arena cannot see the region union table. The solver's DAG
        // resolver also retains explicit binder counts and declared effects.
        let mut scratch = blaze_solve::fold::Scratch::new_in(self.alloc);
        let resolved = blaze_solve::fold::resolve(self.terms, &mut scratch, STy(n.bits()))?;
        Ok(Ty(resolved.0))
    }

    /// Files `t` when it is a closure or async block term the SOLVER made: an opaque's hidden
    /// type holds it (facts.rs `body_terms`), and revealing the opaque (blaze-solve alias.rs
    /// `normalize_opaque_type`, a ground resolution's post-analysis mode) instantiates its term
    /// at the opaque's arguments without passing `mk`, so `view` had no row for it ("a closure
    /// this context did not make", census g083729). Its row is read off the term by its def:
    /// owner arguments, then `[kind, rust-call sig, upvars]` for a closure (`closure_term`),
    /// `[output, interior, owner arguments..]` for an async block (`coroutine_term`). Any other term is left as it
    /// is. A walk of a resolved type it did not build calls this before `view` (instance.rs
    /// `export`); a closure or async block term it can name by nothing is refused by its handle.
    pub(crate) fn adopt(&mut self, t: Ty) -> Result<(), CheckError> {
        use crate::error::Malformed;
        let unseen = || CheckError::Malformed(Malformed::UnseenBodyType { node: t.0 });
        // A const (an array's length, a const argument) is no body type.
        let Some(made) = self.seen().node(t.0).as_ty() else { return Ok(()) };
        match self.terms.cx.tys.ty_kind(made) {
            TyKind::Closure(d, l) => {
                let k = def_of(self.terms.cx.tys.item_key(d));
                if self.rows.closures.contains_key(&k) || self.rows.foreign.iter().any(|f| f.made == made) {
                    return Ok(());
                }
                // A newly resolved instance of a term we imported has the same
                // definition even when one of its arguments has since been bound
                // or an opaque inside it revealed.
                let seen = self.seen();
                let identity = self.facts.hidden_bodies.get(&k).map(|f| (f.owner, f.ordinal, f.args))
                    .or_else(|| seen.rows.foreign.iter().find_map(|f| {
                        matches!(seen.terms.cx.tys.ty_kind(f.made), TyKind::Closure(original, _) if original == d)
                            .then(|| (f.owner, f.ordinal, seen.list_len(f.args)))
                    }));
                let (owner, ordinal, n) = identity.ok_or_else(unseen)?;
                let tys = &mut self.terms.cx.tys;
                if tys.list_len(l).checked_sub(3) != Some(n) {
                    return Err(unseen());
                }
                let mut owner_args = crate::scratch_vec(self.alloc);
                with alloc = self.alloc {
                    owner_args.reserve_exact(crate::u32_to_usize(n).min(INITIAL_ARGS));
                    for i in 0..n {
                        owner_args.push(tys.list_get(l, i).ok_or_else(unseen)?);
                    }
                }
                let args = TyList(tys.mk_list(&owner_args).node().bits());
                use blaze_solve::term::{CLOSURE_FN, CLOSURE_FN_MUT, CLOSURE_FN_ONCE};
                let kind = match tys.list_get(l, n).and_then(blaze_ty::Arg::konst).map(|c| tys.const_kind(c)) {
                    Some(ConstKind::Value(_, v)) if v == u128::from(CLOSURE_FN) => crate::ty::ClosureKind::Fn,
                    Some(ConstKind::Value(_, v)) if v == u128::from(CLOSURE_FN_MUT) => crate::ty::ClosureKind::FnMut,
                    Some(ConstKind::Value(_, v)) if v == u128::from(CLOSURE_FN_ONCE) => crate::ty::ClosureKind::FnOnce,
                    Some(ConstKind::Value(..) | ConstKind::Param(_) | ConstKind::Var(_) | ConstKind::Bound(..)
                        | ConstKind::Placeholder(..) | ConstKind::Unevaluated(..) | ConstKind::Error | ConstKind::Canonical(_))
                    | None => return Err(unseen()),
                };
                // The signature as typeck makes it, `fn(inputs.., output)`, from the solver's
                // rust-call `fn((inputs..,)) -> output` (`rust_call_sig` inverted).
                let Some(TyKind::FnPtr(io, h)) = tys.list_get(l, n + 1).and_then(blaze_ty::Arg::ty).map(|s| tys.ty_kind(s)) else {
                    return Err(unseen());
                };
                let (2, Some(tupled), Some(out)) = (tys.list_len(io), tys.list_get(io, 0).and_then(blaze_ty::Arg::ty), tys.list_get(io, 1).and_then(blaze_ty::Arg::ty)) else {
                    return Err(unseen());
                };
                let TyKind::Tuple(ins) = tys.ty_kind(tupled) else { return Err(unseen()) };
                let m = tys.list_len(ins);
                let mut flat = crate::scratch_vec(self.alloc);
                with alloc = self.alloc {
                    flat.reserve_exact(crate::u32_to_usize(m).min(INITIAL_ARGS) + 1);
                    for i in 0..m {
                        flat.push(tys.list_get(ins, i).and_then(blaze_ty::Arg::ty).ok_or_else(unseen)?.arg());
                    }
                    flat.push(out.arg());
                }
                let io = tys.mk_list(&flat);
                let sig = Ty(tys.fn_ptr(io, h).node().bits());
                self.rows.foreign.push(ForeignClosure { made, owner, ordinal, args, sig, kind });
            }
            TyKind::Coroutine(d, l) => {
                let k = def_of(self.terms.cx.tys.item_key(d));
                if self.rows.futures.contains_key(&k) || self.rows.foreign_coroutines.iter().any(|f| f.made == made) {
                    return Ok(());
                }
                // A newly resolved instance of a term we imported has the same
                // definition even when one of its arguments has since been bound.
                let seen = self.seen();
                let identity = self.facts.hidden_bodies.get(&k).map(|f| (f.owner, f.ordinal, f.args))
                    .or_else(|| seen.rows.foreign_coroutines.iter().find_map(|f| {
                        matches!(seen.terms.cx.tys.ty_kind(f.made), TyKind::Coroutine(original, _) if original == d)
                            .then(|| (f.owner, f.ordinal, seen.list_len(f.args)))
                    }));
                let (owner, ordinal, n) = identity.ok_or_else(unseen)?;
                let tys = &mut self.terms.cx.tys;
                if tys.list_len(l).checked_sub(2) != Some(n) {
                    let given = tys.list_len(l).checked_sub(2).ok_or_else(unseen)?;
                    return Err(CheckError::Malformed(Malformed::CoroutineSubstitution { owner, expected: n, given: crate::u32_to_usize(given) }));
                }
                let (Some(o), Some(i)) = (tys.list_get(l, 0).and_then(blaze_ty::Arg::ty), tys.list_get(l, 1).and_then(blaze_ty::Arg::ty)) else {
                    return Err(unseen());
                };
                let mut owner_args = crate::scratch_vec(self.alloc);
                with alloc = self.alloc {
                    owner_args.reserve_exact(crate::u32_to_usize(n).min(INITIAL_ARGS));
                    for index in 2..tys.list_len(l) {
                        owner_args.push(tys.list_get(l, index).ok_or_else(unseen)?);
                    }
                }
                let args = TyList(tys.mk_list(&owner_args).node().bits());
                let (output, interior) = (Ty(o.node().bits()), Ty(i.node().bits()));
                self.rows.foreign_coroutines.push(ForeignCoroutine { made, owner, ordinal, args, output, interior });
            }
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::SubByteInt(_) | TyKind::SmallFloat(_) | TyKind::Str | TyKind::Never
            | TyKind::Adt(..) | TyKind::Foreign(_) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Pat(..)
            | TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::FnDef(..) | TyKind::FnPtr(..)
            | TyKind::Dynamic(..) | TyKind::CoroutineClosure(..) | TyKind::CoroutineWitness(..)
            | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_) | TyKind::Alias { .. }
            | TyKind::Param(_) | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Placeholder(..)
            | TyKind::TyVar(_) | TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::Error | TyKind::NotAType => {}
        }
        Ok(())
    }
}

impl<'a, 'f> InferCtxIn<'a, 'f> {
    /// A closure's signature (a `FnPtr`, inputs then output) in the solver's "rust-call" form:
    /// its one input the tuple of the closure's inputs (blaze-solve builtin.rs `callable`).
    fn rust_call_sig(&mut self, sig: Ty) -> Result<blaze_ty::Ty, CheckError> {
        let sig = self.shallow_resolve(sig);
        let TyView::FnPtr(io, _) = self.view(sig) else {
            return Err(CheckError::Malformed(crate::error::Malformed::Unreadable { node: sig.0, what: crate::error::Unreadable::ClosureSig }));
        };
        let Some(output) = self.list_len(io).checked_sub(1) else {
            return Err(CheckError::Malformed(crate::error::Malformed::Unreadable { node: sig.0, what: crate::error::Unreadable::ClosureSig }));
        };
        let mut ins = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            ins.reserve_exact(crate::u32_to_usize(output).min(INITIAL_ARGS));
            for i in 0..output {
                let t = self.list_get(io, i);
                ins.push(self.bty(t));
            }
        }
        let tupled = self.terms.cx.tys.tuple_of(&ins);
        let out = self.bty(self.list_get(io, output));
        let io = self.terms.cx.tys.mk_list(&[tupled.arg(), out.arg()]);
        let tupled = self.rebuild_view(sig, TyView::FnPtr(TyList(io.node().bits()), crate::ids::FnPtrHeader::RUST))?;
        Ok(self.bty(tupled))
    }

    fn blist(&self, l: TyList) -> blaze_ty::List {
        self.seen().blist(l)
    }

    fn rebuild_existential_list(&mut self, original: Ty, children: TyList) -> TyList {
        let regions = self.seen().existential_regions(original);
        let (list, prefix) = self.seen().list_parts(children);
        let args = self.terms.cx.tys.list(list);
        let Some((old, rest)) = args.get(..prefix).zip(args.get(prefix..)) else {
            return self.unreadable(children.0, crate::error::Unreadable::NotAList, children);
        };
        if regions == old {
            return children;
        }
        let mut all = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            all.reserve_exact(regions.len().saturating_add(rest.len()).min(INITIAL_ARGS));
            all.extend_from_slice(regions);
            all.extend_from_slice(rest);
        }
        TyList(self.terms.cx.tys.mk_list(&all).node().bits())
    }

    fn slist(&self, l: TyList) -> SList {
        self.terms.slist(self.blist(l))
    }

    /// The solver's predicate of a typeck goal.
    fn pred(&mut self, g: Goal) -> Pred {
        match g {
            Goal::Trait { trait_, args } => {
                Pred::Trait { trait_: SDef(trait_.0), args: self.slist(args), polarity: Polarity::Positive }
            }
            Goal::Projection { trait_, args, name, term } => {
                let alias = self.alias(trait_, name, args);
                Pred::Projection { alias: STy(alias.node().bits()), term: STy(self.bty(term).node().bits()) }
            }
            Goal::WellFormed(t) => Pred::WellFormed(STy(self.bty(t).node().bits())),
            Goal::ConstHolds { cond, args } => Pred::ConstHolds { cond: SDef(cond.0), args: self.slist(args) },
            Goal::ForFields { container, trait_, args } => Pred::ForFields {
                container: STy(self.bty(container).node().bits()),
                trait_: SDef(trait_.0),
                args_after_self: self.slist(args),
            },
        }
    }

    fn alias(&mut self, trait_: ItemKey, name: Name, args: TyList) -> blaze_ty::Ty {
        let d = assoc_def(trait_, name);
        self.facts.names.insert(d, (trait_, name));
        let def = self.terms.bdef(SDef(d));
        let args = self.blist(args);
        self.terms.cx.tys.alias(AliasKind::Projection, def, args)
    }

    /// Answers the solver's question `q` through `reads`. A `where const` condition's arguments
    /// are terms of this context: exported as a ground table, which names the condition's
    /// record; every other question is the fact cache's.
    fn fill<W: World>(&mut self, q: blaze_solve::facts::Question, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        if let blaze_solve::facts::Question::Specializes(a, b) = q {
            return self.fill_specializes(a, b, reads);
        }
        let blaze_solve::facts::Question::ConstHolds(cond, list) = q else { return self.facts.fill(q, reads) };
        fill_const_holds(&mut self.terms, &mut self.facts, &mut self.rows, reads, self.alloc, cond, list)
    }

    /// Answers the solver's `Specializes(a, b)` (the free [`fill_specializes`]).
    fn fill_specializes<W: World>(&mut self, a: SDef, b: SDef, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        fill_specializes(&mut self.facts, reads, self.alloc, self.spec_depth, &mut self.need_rounds, a, b)
    }

    fn pull<'x, 'w, 'r, W: World>(&'x mut self, reads: &'x mut Reads<'w, 'r, W>) -> SolveRound<'x, 'a, 'f, 'w, 'r, W> {
        let at = reads.stamp();
        let mut src = Pull::new(&mut self.facts, &mut self.rows, reads, self.alloc, self.spec_depth);
        #[cfg(test)]
        {
            src.stop = self.stop_for_facts;
        }
        SolveRound {
            at, src, solver: &mut self.solver, terms: &mut self.terms,
            sr: &mut self.solver_reads, rounds: &mut self.need_rounds,
        }
    }

    /// The reason an unmet `self: trait_<..>` bound failed, when an impl of `trait_` has a
    /// `where const` condition that was false, failed, or is over a generic parameter here.
    /// The first such condition in the order the impls were read (deterministic, rule 25).
    fn because(&mut self, trait_: ItemKey, args: TyList) -> Option<crate::diag::Because> {
        let generic = self.has_param(args);
        let mut i = 0;
        while let Some((cond, t)) = self.facts.const_condition(i) {
            i += 1;
            if t == trait_.0 {
                if let Some(b) = self.facts.reason(cond, generic) {
                    return Some(b);
                }
            }
        }
        None
    }

    /// The reason a `where const` obligation of an item's own clauses failed.
    fn because_of(&mut self, cond: ItemKey, args: TyList) -> Option<crate::diag::Because> {
        let generic = self.has_param(args);
        self.facts.reason(SDef(cond.0), generic)
    }

    /// Whether a type of `args`, resolved, holds a generic parameter.
    fn has_param(&mut self, args: TyList) -> bool {
        // A variable can resolve to a parameter even if its interned node has none.
        self.list_flags(args).has(TyFlags::HAS_PARAM | TyFlags::HAS_INFER)
            && self.resolved_list_has(args, blaze_solve::term::Flags::HAS_PARAM, false)
    }

    /// Keep const arguments as solver terms. On a failed resolution, record the body
    /// error and use the query's conservative answer until `take_malformed`.
    fn resolved_list_has(&mut self, args: TyList, solver_flag: u16, on_error: bool) -> bool {
        let l = self.slist(args);
        let mut scratch = blaze_solve::fold::Scratch::new_in(self.alloc);
        for i in 0..l.len {
            let t = self.terms.list_get(l, i);
            let has = match blaze_solve::fold::resolve(&mut self.terms, &mut scratch, t) {
                Ok(t) => self.terms.flags(t).has(solver_flag),
                Err(e) => self.unreadable(args.0, crate::error::Unreadable::Resolve(e), on_error),
            };
            if has {
                return true;
            }
        }
        false
    }

    fn missing_ob(i: usize) -> crate::error::Malformed {
        crate::error::Malformed::List {
            column: "fulfill.obligations", start: u32::try_from(i).unwrap_or(u32::MAX), len: 1,
        }
    }

    fn record_missing_ob(&self, i: usize) {
        if self.rows.malformed.get().is_none() {
            self.rows.malformed.set(Some(Self::missing_ob(i)));
        }
    }

    fn set_state(&mut self, i: usize, s: State) {
        let (Some(&old), Ok(index)) = (self.buffers.state.get(i), u32::try_from(i)) else {
            return self.record_missing_ob(i);
        };
        if old != s {
            self.buffers.undo.push((index, old));
            self.write_state(i, s);
        }
    }

    /// Maintain both frontiers on forward transitions and undo alike.
    fn write_state(&mut self, i: usize, s: State) {
        let Some(slot) = self.buffers.state.get_mut(i) else { return self.record_missing_ob(i) };
        *slot = s;
        if s == State::Pending {
            self.first_pending_ob = self.first_pending_ob.min(i);
        } else if i == self.first_pending_ob {
            while self.buffers.state.get(self.first_pending_ob).is_some_and(|&state| state != State::Pending) {
                self.first_pending_ob += 1;
            }
        }
        if matches!(s, State::Pending | State::Overflow) {
            self.first_active_ob = self.first_active_ob.min(i);
        } else if i == self.first_active_ob {
            while self.buffers.state.get(self.first_active_ob)
                .is_some_and(|&state| !matches!(state, State::Pending | State::Overflow))
            {
                self.first_active_ob += 1;
            }
        }
    }

    /// The param env, interned (filling its facts first).
    fn env<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<EnvId, Stop> {
        if let Some(e) = self.env {
            return Ok(e);
        }
        for _ in 0..MAX_FILLS {
            let clauses = core::mem::replace(&mut self.env_clauses, Vec::new_in(self.alloc));
            let mut round = self.pull(reads);
            let result = round.solver.env_from(round.terms, &mut round.src, &clauses, round.sr);
            let r = round.finish(result);
            self.env_clauses = clauses;
            match r? {
                Ok(e) => {
                    self.env = Some(e);
                    return Ok(e);
                }
                Err(blaze_solve::Stop::Need(q)) => {
                    self.fill(q, reads)?;
                    self.need_rounds += 1;
                }
                Err(e) => solve_err(e)?,
            }
        }
        Err(CheckError::Limit(crate::error::Limit::Solver).into())
    }

    /// Evaluates one goal now, filling facts until it answers.
    fn evaluate<W: World>(&mut self, pred: Pred, reads: &mut Reads<'_, '_, W>) -> Result<Answer, Stop> {
        let env = self.env(reads)?;
        let mode = self.mode;
        for _ in 0..MAX_FILLS {
            let g = SGoal { env, pred, bound: 0 };
            let mut round = self.pull(reads);
            let result = round.solver.evaluate_from_quiet(round.terms, &mut round.src, mode, g);
            let r = round.finish(result);
            match r? {
                Ok(a) => return Ok(a),
                Err(blaze_solve::Stop::Need(q)) => {
                    self.fill(q, reads)?;
                    self.need_rounds += 1;
                }
                Err(e) => solve_err(e)?,
            }
        }
        Err(CheckError::Limit(crate::error::Limit::Solver).into())
    }

    /// [`TypeCtx::why_chain`]: `Solver::why_no` on `goal`, filling facts until it answers, and
    /// each step's goal decoded (`Solver::why_goal`) in the same probe; every binding and
    /// variable the walk made is rolled back after its terms are read.
    fn why_walk<W: World>(
        &mut self,
        goal: Goal,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        let env = self.env(reads)?;
        let pred = self.pred(goal);
        let s = self.snapshot();
        let r = self.why_walk_in(env, pred, steps, reads, steps_alloc);
        self.rollback_to(s);
        r
    }

    /// [`InferCtx::why_walk`] inside its probe: a step's goal naming a variable made since the
    /// probe began (an erased region or type the canonical input gave back fresh) is not kept,
    /// as it cannot outlive the rollback (the same guard as `list_has_infer_since`'s callers).
    fn why_walk_in<W: World>(
        &mut self,
        env: EnvId,
        pred: Pred,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        use blaze_solve::why_no::Leaf;
        use crate::diag::WhyLeaf;
        let mark = self.var_mark();
        let alloc = self.alloc;
        let mode = self.mode;
        for _ in 0..MAX_FILLS {
            let g = SGoal { env, pred, bound: 0 };
            let mut round = self.pull(reads);
            let result = (|| {
                let why = round.solver.why_no(&mut *round.terms, &mut round.src, mode, g, round.sr)?;
                let mut rows = crate::scratch_vec(alloc);
                round.why_rows(&why.steps, &mut rows, alloc)?;
                Ok((why.leaf, rows))
            })();
            let r = round.finish(result);
            match r? {
                Ok((leaf, rows)) => {
                    let leaf = match leaf {
                        Leaf::NotNo => return Ok(None),
                        Leaf::NoImpl => WhyLeaf::NoImpl,
                        Leaf::NegativeImpl { impl_ } => WhyLeaf::NegativeImpl { impl_: ItemKey(impl_.0) },
                        Leaf::Refused { first, count, .. } => WhyLeaf::Refused {
                            first_impl: match first.source {
                                blaze_solve::assembly::Source::Impl(d) => Some(ItemKey(d.0)),
                                blaze_solve::assembly::Source::Builtin(_) | blaze_solve::assembly::Source::ParamEnv { .. }
                                | blaze_solve::assembly::Source::AliasBound { .. }
                                | blaze_solve::assembly::Source::CoherenceUnknowable => None,
                            },
                            count,
                        },
                        Leaf::BuiltinNo { .. } => WhyLeaf::BuiltinNo,
                        Leaf::Cycle => WhyLeaf::Cycle,
                        Leaf::NotKept => WhyLeaf::NotKept,
                    };
                    let whole = self.why_rows_into(&rows, Some(mark), steps, steps_alloc)?;
                    return Ok(Some(if whole { leaf } else { WhyLeaf::NotKept }));
                }
                Err(blaze_solve::Stop::Need(q)) => {
                    self.fill(q, reads)?;
                    self.need_rounds += 1;
                }
                Err(e) => solve_err(e)?,
            }
        }
        Err(CheckError::Limit(crate::error::Limit::Solver).into())
    }

    /// The solver's chain `rows` as the record's steps, appended to `steps`. A step's goal is
    /// kept only where its arguments name no variable made since `since` (`None`: no variable
    /// at all, for an undecided goal's chain, whose open variables are the body's own and are
    /// never written to a record). `false` when a step names a closure or async block this
    /// context did not make (`WhyDefUnmade`), or whose kept goal holds a closure or async block
    /// term no row names (`why_adopt`): the chain stops before that step, and its leaf is
    /// `NotKept`; a chain that cannot be built never turns the finding into a refusal.
    fn why_rows_into(
        &mut self,
        rows: &[WhyRow],
        since: Option<crate::ty::VarMark>,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<bool, Stop> {
        for &(reached, goal) in rows {
            let reached = match self.why_reached(reached) {
                Ok(r) => r,
                Err(CheckError::Malformed(crate::error::Malformed::WhyDefUnmade { .. })) => return Ok(false),
                Err(e) => return Err(e.into()),
            };
            let goal = match goal {
                Some((trait_, args)) => {
                    let args = TyList(self.terms.blist(args).map_err(CheckError::Solve)?.node().bits());
                    let open = match since {
                        Some(mark) => self.list_has_infer_since(args, mark),
                        None => self.list_has_infer(args),
                    };
                    if open {
                        None
                    } else {
                        // The step's goal is written to the record through `view`: a closure or
                        // async block in it that the solver made revealing an opaque (another
                        // fn's future, reached by its hidden type) is filed first, as an
                        // instance export files it (instance.rs `export_as`). One no row can
                        // name ends the chain here; noting it unreadable would refuse the
                        // whole body (`Malformed::Unreadable { what: FutureUnmade }`).
                        if !self.why_adopt(args) {
                            return Ok(false);
                        }
                        Some((ItemKey(trait_.0), args))
                    }
                }
                None => None,
            };
            with alloc = steps_alloc {
                steps.try_push(crate::diag::PendingWhyStep { goal, reached }).map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        Ok(true)
    }

    /// Files every closure and async block term under `args` ([`Exporter::adopt`]), so each
    /// reads through `view`; `false` when one is named by nothing (`UnseenBodyType`), or the
    /// walk passes its limit.
    fn why_adopt(&mut self, args: TyList) -> bool {
        let l = self.slist(args);
        let mut made = crate::scratch_vec(self.alloc);
        for i in 0..l.len {
            let t = self.terms.list_get(l, i);
            let walked = blaze_solve::fold::visit(&self.terms, &mut self.buffers.visit_work, t, |t, k| {
                if matches!(k, blaze_solve::term::TyKind::Closure(..) | blaze_solve::term::TyKind::Coroutine(..)) {
                    with alloc = self.alloc { made.push(t); }
                }
                true
            });
            self.buffers.visit_work.clear();
            if walked.is_err() {
                return false;
            }
        }
        // Outermost first: an async block's interior holds the futures it awaits.
        made.iter().all(|&t| self.adopt(Ty(t.0)).is_ok())
    }

    /// [`TypeCtx::probe_answer`]: one ordinary evaluation of `goal` in a probe (its answer
    /// from the global cache when it was asked before), and, when undecided, the opaque its
    /// read list met with no hidden type (blaze-solve `Ask::first_hidden_unknown`).
    fn probe_answer<W: World>(
        &mut self,
        goal: Goal,
        skip: &dyn Fn(ItemKey) -> bool,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<(Answer, Option<ItemKey>), Stop> {
        let env = self.env(reads)?;
        let pred = self.pred(goal);
        let s = self.snapshot();
        let mut r = Err(CheckError::Limit(crate::error::Limit::Solver).into());
        let mode = self.mode;
        for _ in 0..MAX_FILLS {
            let g = SGoal { env, pred, bound: 0 };
            let mut round = self.pull(reads);
            let result = (|| {
                let answer = round.solver.evaluate_from_with_stall_reads(&mut *round.terms, &mut round.src, mode, g, round.sr)?;
                if !matches!(answer, Answer::Maybe(_)) {
                    return Ok((answer, None));
                }
                let facts = blaze_solve::Source::facts(&round.src);
                let opaque = blaze_solve::facts::Ask::new(facts).first_hidden_unknown(round.sr, |d| skip(ItemKey(d.0)));
                Ok((answer, opaque.map(|d| ItemKey(d.0))))
            })();
            let got = round.finish(result);
            match got {
                Err(e) => {
                    r = Err(e);
                    break;
                }
                Ok(Ok(found)) => {
                    r = Ok(found);
                    break;
                }
                Ok(Err(blaze_solve::Stop::Need(q))) => {
                    if let Err(e) = self.fill(q, reads) {
                        r = Err(e);
                        break;
                    }
                    self.need_rounds += 1;
                }
                Ok(Err(e)) => {
                    r = solve_err(e).map(|()| (Answer::No, None)).map_err(Stop::from);
                    break;
                }
            }
        }
        self.rollback_to(s);
        r
    }

    /// [`TypeCtx::why_maybe_chain`]: `Solver::why_maybe` on `goal` in a probe, as
    /// [`InferCtx::why_walk`] is `why_no`'s.
    fn why_maybe_walk<W: World>(
        &mut self,
        goal: Goal,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        let env = self.env(reads)?;
        let pred = self.pred(goal);
        let s = self.snapshot();
        let r = self.why_maybe_in(env, pred, steps, reads, steps_alloc);
        self.rollback_to(s);
        r
    }

    fn why_maybe_in<W: World>(
        &mut self,
        env: EnvId,
        pred: Pred,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        use blaze_solve::why_maybe::{Leaf, LimitHit, Unopened};
        use crate::diag::{WhyLeaf, WhyLimit};
        let alloc = self.alloc;
        let mode = self.mode;
        for _ in 0..MAX_FILLS {
            let g = SGoal { env, pred, bound: 0 };
            let mut round = self.pull(reads);
            let result = (|| {
                let why = round.solver.why_maybe(&mut *round.terms, &mut round.src, mode, g, round.sr)?;
                let mut rows = crate::scratch_vec(alloc);
                round.why_rows(&why.steps, &mut rows, alloc)?;
                Ok((why.leaf, rows))
            })();
            let r = round.finish(result);
            match r? {
                Ok((leaf, rows)) => {
                    let leaf = match leaf {
                        Leaf::NotMaybe => return Ok(None),
                        Leaf::Unresolved { term, .. } => Some(WhyLeaf::Unresolved { term }),
                        Leaf::Candidates { first, second, count } => Some(WhyLeaf::Ambiguous { first: why_cand(first), second: why_cand(second), count }),
                        Leaf::Limit(hit) => Some(WhyLeaf::Limit {
                            hit: match hit {
                                LimitHit::Depth { depth, limit } => WhyLimit::Depth { depth, limit },
                                LimitHit::Fixpoint { reruns } => WhyLimit::Fixpoint { reruns },
                                LimitHit::Rounds { rounds } => WhyLimit::Rounds { rounds },
                            },
                        }),
                        Leaf::Unopened(Unopened::Hidden { opaque }) => Some(WhyLeaf::HiddenUnknown { opaque: ItemKey(opaque.0) }),
                        Leaf::Unopened(Unopened::Interior { coroutine }) => self.why_coroutine(coroutine).ok().map(|coroutine| WhyLeaf::InteriorUnknown { coroutine }),
                        Leaf::Unopened(Unopened::Captures { closure }) => self.why_closure(closure).ok().map(|closure| WhyLeaf::CapturesUnknown { closure }),
                        Leaf::Normalize { alias, .. } => Some(WhyLeaf::Unnormalized { alias: ItemKey(alias.0) }),
                        Leaf::Rule { cand } => Some(WhyLeaf::RuleUndecided { cand: why_cand(cand) }),
                        Leaf::Cycle => Some(WhyLeaf::Cycle),
                        Leaf::NotKept => Some(WhyLeaf::NotKept),
                    };
                    // A closure or async block this context did not make: the chain says so
                    // (`why_rows_into`), never a refusal.
                    let whole = self.why_rows_into(&rows, None, steps, steps_alloc)?;
                    return Ok(Some(match leaf {
                        Some(leaf) if whole => leaf,
                        Some(_) | None => WhyLeaf::NotKept,
                    }));
                }
                Err(blaze_solve::Stop::Need(q)) => {
                    self.fill(q, reads)?;
                    self.need_rounds += 1;
                }
                Err(e) => solve_err(e)?,
            }
        }
        Err(CheckError::Limit(crate::error::Limit::Solver).into())
    }

    /// A solver step's [`blaze_solve::why_no::Reached`] in the record's terms: an item's def is
    /// its key; a closure's or async block's is this body's expression, or another body's
    /// ordinal, as this context made it.
    fn why_reached(&self, r: blaze_solve::why_no::Reached) -> Result<crate::diag::WhyReached, CheckError> {
        use blaze_solve::why_no::Reached as R;
        use crate::diag::WhyReached as W;
        let item = |d: SDef| ItemKey(d.0);
        Ok(match r {
            R::Root => W::Root,
            R::ImplClause { impl_, clause } => W::ImplClause { impl_: item(impl_), clause },
            R::Field { adt, field } => W::Field { adt: item(adt), field },
            R::AdtArg { adt, arg } => W::AdtArg { adt: item(adt), arg },
            R::RefTarget => W::RefTarget,
            R::PtrTarget => W::PtrTarget,
            R::Element => W::Element,
            R::TupleElement { index } => W::TupleElement { index },
            R::Capture { closure, capture } => W::Capture { closure: self.why_closure(closure)?, capture },
            R::CoroutineSlot { coroutine, slot } => W::CoroutineSlot { coroutine: self.why_coroutine(coroutine)?, slot },
            R::Captures { closure } => W::Captures { closure: self.why_closure(closure)? },
            R::Interior { coroutine } => W::Interior { coroutine: self.why_coroutine(coroutine)? },
            R::Phantom => W::Phantom,
            R::Hidden { opaque } => W::Hidden { opaque: item(opaque) },
            R::Other { nth, .. } => W::Other { nth },
        })
    }

    /// The closure the solver's def `d` is: this body's (`TyView::Closure`) or another's
    /// (`TyView::ClosureOf`, src/coroutine_id.rs `closure_of_def`).
    fn why_closure(&self, d: SDef) -> Result<crate::diag::WhyDef, CheckError> {
        if let Some(r) = self.rows.closures.get(&d.0) {
            return Ok(crate::diag::WhyDef::Expr(r.expr));
        }
        match self.rows.foreign.iter().find(|f| crate::coroutine_id::closure_of_def(f.owner, f.ordinal) == d.0) {
            Some(f) => Ok(crate::diag::WhyDef::Of { owner: f.owner, ordinal: f.ordinal }),
            None => Err(CheckError::Malformed(crate::error::Malformed::WhyDefUnmade { def: d.0 })),
        }
    }

    /// The async block's future the solver's def `d` is: this body's (`TyView::Future`) or
    /// another's (`TyView::CoroutineOf`, src/coroutine_id.rs `coroutine_def`).
    fn why_coroutine(&self, d: SDef) -> Result<crate::diag::WhyDef, CheckError> {
        if let Some(&e) = self.rows.futures.get(&d.0) {
            return Ok(crate::diag::WhyDef::Expr(e));
        }
        match self.rows.foreign_coroutines.iter().find(|f| crate::coroutine_id::coroutine_def(f.owner, f.ordinal) == d.0) {
            Some(f) => Ok(crate::diag::WhyDef::Of { owner: f.owner, ordinal: f.ordinal }),
            None => Err(CheckError::Malformed(crate::error::Malformed::WhyDefUnmade { def: d.0 })),
        }
    }

    fn invalidate_fulfill(&mut self) {
        if let Some(f) = self.fulfill.as_mut() {
            f.clear();
        }
        self.fulfill_env = None;
        self.buffers.fulfill_obs.clear();
        self.fulfill_registered = 0;
        self.fulfill_undo = 0;
        self.fulfill_bindings = 0;
        self.fulfill_dirty = true;
    }

    /// One newly registered structural root. A batch, a woken goal or a
    /// solver with another source of reads must retain its normal wake
    /// order and trace. Inspect raw terms, never a variable's current binding.
    fn structural_root<W: World>(&self, i: usize, reads: &Reads<'_, '_, W>) -> Option<crate::obligation_cache::Structural> {
        use crate::portable::PNode;
        // Older roots can still have wake entries even after an ambiguity
        // diagnostic. Only bypass fulfillment for the sole obligation.
        if i != 0 || self.buffers.obs.len() != 1 || *self.buffers.state.get(i)? != State::Pending || i < self.fulfill_registered
            || self.observe_roots || self.obs_floor != 0
            || !self.env_clauses.is_empty() || self.spec_depth != 0 || !matches!(self.mode, TypingMode::Analysis)
            || self.rows.malformed.get().is_some() || reads.holed() || reads.structural_reads.is_some()
            || reads.goal_share().is_some()
        {
            return None;
        }
        #[cfg(test)]
        if self.plant != InferPlant::None || self.stop_for_facts {
            return None;
        }
        let Goal::Trait { trait_, args } = self.buffers.obs.get(i)?.goal else { return None };
        if self.list_len(args) != 1 {
            return None;
        }
        let ty = self.node(self.list_get(args, 0).0).as_ty()?;
        let kind = self.terms.cx.tys.ty_kind(ty);
        let node = if let TyKind::Int(k) = kind {
            PNode::Int(typeck_int(k))
        } else if let TyKind::Uint(k) = kind {
            PNode::Uint(typeck_uint(k))
        } else if let TyKind::Float(k) = kind {
            PNode::Float(typeck_float(k))
        } else if matches!(kind, TyKind::Bool) {
            PNode::Bool
        } else if matches!(kind, TyKind::Char) {
            PNode::Char
        } else if matches!(kind, TyKind::Tuple(l) if self.terms.cx.tys.list_len(l) == 0) {
            PNode::Tuple(crate::List::EMPTY)
        } else {
            return None;
        };
        crate::obligation_cache::Structural::new(reads, trait_, args, node)
    }

    fn select<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let i = self.first_pending_ob.max(self.obs_floor);
        let Some(root) = self.structural_root(i, reads) else { return self.fulfill_pending(reads) };
        let cold = self.facts.cold_structural_facts();
        let shared = self.shared_obligations.or_else(|| reads.obligation_cache());
        if let Some(state) = root.lookup(reads, cold, shared)? {
            self.set_state(i, state);
            return Ok(());
        }
        if !cold {
            return self.fulfill_pending(reads);
        }
        reads.structural_reads = Some(blaze_own::Box::new_in(crate::obligation_cache::Witness::new(), reads.alloc()));
        let result = self.fulfill_pending(reads);
        let Some(&state) = self.buffers.state.get(i) else {
            root.finish(reads, State::Pending, false, shared);
            return result.and(Err(CheckError::Malformed(Self::missing_ob(i)).into()));
        };
        root.finish(reads, state, result.is_ok() && self.rows.malformed.get().is_none(), shared);
        result
    }

    fn fulfill_pending<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let env = self.env(reads)?;
        let mode = self.mode;
        if self.fulfill_env != Some(env) {
            self.invalidate_fulfill();
        }
        for _ in 0..MAX_FILLS {
            let mut f = self.fulfill.take().unwrap_or_else(|| Fulfill::new_in(self.alloc));
            if self.fulfill_dirty {
                f.clear();
                self.buffers.fulfill_obs.clear();
                self.fulfill_registered = 0;
                self.fulfill_dirty = false;
            }
            let reg_res = (|| -> Result<(), Stop> {
                let start = self.fulfill_registered.max(self.obs_floor).max(self.first_pending_ob);
                for i in start..self.buffers.obs.len() {
                    let Some((&state, &pred)) = self.buffers.state.get(i).zip(self.buffers.preds.get(i)) else {
                        return Err(CheckError::Malformed(Self::missing_ob(i)).into());
                    };
                    if state == State::Pending {
                        f.register(SGoal { env, pred, bound: 0 }).map_err(CheckError::Solve)?;
                        self.buffers.fulfill_obs.push(i);
                    }
                }
                Ok(())
            })();
            if let Err(e) = reg_res {
                self.fulfill = Some(f);
                self.invalidate_fulfill();
                return Err(e);
            }
            self.fulfill_registered = self.buffers.obs.len();
            if self.buffers.fulfill_obs.is_empty() {
                self.fulfill_env = Some(env);
                self.fulfill_undo = self.buffers.undo.len();
                self.fulfill_bindings = self.terms.bindings_len();
                self.fulfill = Some(f);
                return Ok(());
            }
            f.resolved.clear();
            // A fact a goal lacks is pulled where it is met (`Pull`): the obligations are
            // registered once, and again only under the test strategy's stop.
            let mut round = self.pull(reads);
            let result = f.select_from_quiet(round.solver, round.terms, &mut round.src, mode);
            let pulled_res = round.finish(result);
            let r = match pulled_res {
                Ok(r) => r,
                Err(e) => {
                    self.fulfill = Some(f);
                    self.invalidate_fulfill();
                    return Err(e);
                }
            };
            // Sync in obligation registration order so `pull` and `stop_for_facts` emit identical
            // diagnostic ordering regardless of which wake pass resolved each obligation.
            f.resolved.sort_unstable();
            for &j in f.resolved.iter() {
                let Some((&i, &s)) = self.buffers.fulfill_obs.get(crate::u32_to_usize(j)).zip(f.state.get(crate::u32_to_usize(j))) else {
                    self.invalidate_fulfill();
                    return Err(CheckError::Malformed(crate::error::Malformed::List {
                        column: "fulfill.resolved", start: j, len: 1,
                    }).into());
                };
                let Some((&obligation, &old)) = self.buffers.obs.get(i).zip(self.buffers.state.get(i)) else {
                    self.invalidate_fulfill();
                    return Err(CheckError::Malformed(Self::missing_ob(i)).into());
                };
                if s == State::Fails && old == State::Pending {
                    let (kind, because) = match obligation.goal {
                        Goal::Projection { .. } => (FulfillErrorKind::Mismatch, None),
                        Goal::Trait { trait_, args } => (FulfillErrorKind::Unsatisfied, self.because(trait_, args)),
                        Goal::ConstHolds { cond, args } => (FulfillErrorKind::Unsatisfied, self.because_of(cond, args)),
                        Goal::WellFormed(_) | Goal::ForFields { .. } => (FulfillErrorKind::Unsatisfied, None),
                    };
                    self.buffers.errors.push(FulfillError { obligation, kind, because });
                }
                self.set_state(i, s);
            }
            f.resolved.clear();
            match r {
                Ok(()) => {
                    self.fulfill_env = Some(env);
                    self.fulfill_undo = self.buffers.undo.len();
                    self.fulfill_bindings = self.terms.bindings_len();
                    self.fulfill = Some(f);
                    return Ok(());
                }
                Err(blaze_solve::Stop::Need(q)) => {
                    // `select_from_quiet` stopped mid-batch; keep capacity and rebuild wake state.
                    self.fulfill = Some(f);
                    self.invalidate_fulfill();
                    self.fill(q, reads)?;
                    self.need_rounds += 1;
                }
                Err(e) => {
                    self.fulfill = Some(f);
                    self.invalidate_fulfill();
                    solve_err(e)?;
                }
            }
        }
        Err(CheckError::Limit(crate::error::Limit::Solver).into())
    }

    pub(crate) fn prefilter_impls<W: World>(
        &mut self,
        trait_: ItemKey,
        shape: crate::world::Shape,
        bucket: &[ItemKey],
        goal_args: TyList,
        reads: &mut Reads<'_, '_, W>,
        out: &mut blaze_own::cap::Vec<ItemKey>,
    ) -> Result<(), crate::instance::ResolveError> {
        let s_args = self.slist(goal_args);
        self.facts.prefilter_impls(trait_, shape, bucket, &self.terms, s_args, reads, out, self.alloc)
    }

    /// Insertion and rollback must agree about which obligations have an index.
    fn indexed_trait(&self, goal: Goal) -> Option<ItemKey> {
        let (Goal::Trait { trait_, args } | Goal::Projection { trait_, args, .. }) = goal else { return None };
        (self.list_len(args) == 2).then_some(trait_)
    }

    fn push_ob(&mut self, ob: Obligation, pred: Pred) -> Result<(), CheckError> {
        let idx = crate::table_index(self.buffers.obs.len())?;
        if let Some(trait_) = self.indexed_trait(ob.goal) {
            let alloc = self.alloc;
            let epoch = self.obs_rollback_epoch;
            let entry = self.obs_2arg_by_trait.entry(trait_).or_insert_with(|| TraitObs {
                indices: Vec::new_in(alloc),
                first_active: 0,
                epoch,
            });
            entry.indices.push(idx);
        }
        self.buffers.obs.push(ob);
        self.buffers.preds.push(pred);
        // Each exhausted frontier is already at the old length, the new pending index.
        self.buffers.state.push(State::Pending);
        Ok(())
    }

    /// Registers the projection goals relating emitted, each an obligation of `cause` (the
    /// place whose check related the types: [`TypeCtx::unify_at`]).
    fn defer(&mut self, pairs: &[(STy, STy)], cause: crate::ty::Cause) -> Result<(), CheckError> {
        for &(alias, term) in pairs {
            let ty = Ty(alias.0);
            let view = self.node(alias.0).as_ty().map(|_| self.view(ty));
            let goal = if let Some(TyView::Alias { trait_, name, args }) = view {
                Goal::Projection { trait_, name, args, term: Ty(term.0) }
            } else {
                // Const and opaque aliases have no associated-type name in a typeck goal.
                Goal::WellFormed(ty)
            };
            self.push_ob(Obligation { goal, cause }, Pred::Projection { alias, term })?;
        }
        Ok(())
    }
}

/// A candidate of the solver's (`Choice`) as an undecided goal's chain names it.
fn why_cand(c: blaze_solve::witness::Choice) -> crate::diag::WhyCand {
    use blaze_solve::assembly::Source;
    use crate::diag::WhyCand;
    match c.source {
        Source::Impl(d) => WhyCand::Impl { impl_: ItemKey(d.0) },
        Source::ParamEnv { .. } => WhyCand::WhereClause { nth: c.n },
        Source::AliasBound { .. } => WhyCand::AliasBound,
        Source::Builtin(_) => WhyCand::Builtin,
        Source::CoherenceUnknowable => WhyCand::Unknowable,
    }
}

impl<'a, 'f> TypeCtx for InferCtxIn<'a, 'f> {
    type Snapshot = InferSnapshot;

    fn union_try_adjustments<'s>(
        &mut self, target: TyList, sites: &[(ExprId, Ty, Ty)], alloc: Alloc<'s>,
    ) -> Result<Vec<Result<Option<crate::AdjustKind>, blaze_ty::union_ty::UnionError>, Alloc<'s>>, CheckError> {
        use crate::error::table_alloc;
        use crate::rules::union_try::check_union_try_sites;
        use blaze_ty::union_ty::{UnionError, UnionTy};

        let mut results = Vec::try_with_capacity_in(sites.len(), alloc).map_err(table_alloc)?;
        let mut raw = crate::scratch_vec(alloc);
        let mut tags = HashMap::new_in(alloc);
        for i in 0..self.list_len(target) {
            let member = self.bty(self.list_get(target, i));
            // Canonicalization sorts and collapses duplicates. Keep the first original tag.
            tags.try_get_or_insert_with(&member, |&ty| (ty, i)).map_err(table_alloc)?;
            with alloc = alloc { raw.try_push(member) }.map_err(|r| table_alloc(r.why))?;
        }
        let union = match UnionTy::from_members(&mut self.terms.cx, raw.as_slice(), alloc) {
            Ok(union) => union,
            Err(UnionError::AllocationRefused(cause)) => return Err(table_alloc(cause)),
            Err(error) => {
                for _site in sites {
                    results.try_push(Err(error)).map_err(|r| table_alloc(r.why))?;
                }
                return Ok(results);
            }
        };
        let mut inputs = crate::scratch_vec(alloc);
        for &(expr, ok, src) in sites {
            let site = (expr, self.bty(ok), self.bty(src));
            with alloc = alloc { inputs.try_push(site) }.map_err(|r| table_alloc(r.why))?;
        }
        for result in check_union_try_sites(&mut self.terms.cx, inputs.iter().copied(), &union, alloc) {
            let adjustment = match result.map(|decision| decision.adjust) {
                Ok(Some(crate::AdjustKind::UnionInject { variant })) => {
                    let member = union.members().get(crate::u32_to_usize(variant))
                        .ok_or(CheckError::Limit(crate::Limit::Table))?;
                    tags.get(&member.ty).map(|&variant| Some(crate::AdjustKind::UnionInject { variant }))
                        .ok_or(UnionError::UnknownMember { key: member.key })
                }
                Ok(adjust) => Ok(adjust),
                Err(UnionError::AllocationRefused(cause)) => return Err(table_alloc(cause)),
                Err(error) => Err(error),
            };
            results.try_push(adjustment).map_err(|r| table_alloc(r.why))?;
        }
        Ok(results)
    }

    fn fn_ptr_header(&self, ptr: Ty) -> Option<blaze_ty::FnHeader> {
        let ty = self.node(ptr.0).as_ty()?;
        let TyKind::FnPtr(_, header) = self.terms.cx.tys.ty_kind(ty) else { return None };
        Some(header)
    }

    fn with_fn_effects(&mut self, ptr: Ty, effects: blaze_ty::effect_ty::EffectSet) -> Result<Ty, CheckError> {
        let malformed = CheckError::Malformed(crate::error::Malformed::Sort { node: ptr.0 });
        let ty = self.node(ptr.0).as_ty().ok_or(malformed)?;
        let TyKind::FnPtr(io, header) = self.terms.cx.tys.ty_kind(ty) else { return Err(malformed) };
        Ok(Ty(self.terms.cx.tys.fn_ptr(io, header.with_effects(effects)).node().bits()))
    }

    fn same_region_header(&self, a: Ty, b: Ty) -> bool {
        let header = |t: Ty| {
            let ty = self.node(t.0).as_ty()?;
            let k = self.terms.cx.tys.ty_kind(ty);
            if let TyKind::Ref(r, ..) | TyKind::OutRef(r, _) | TyKind::Dynamic(_, r) = k {
                return Some((self.terms.shallow_resolve(STy(r.node().bits())), None));
            }
            if let TyKind::FnPtr(_, h) = k {
                return Some((STy::NONE, Some(h)));
            }
            None
        };
        if header(a) != header(b) {
            return false;
        }
        let left = self.seen().existential_regions(a);
        let right = self.seen().existential_regions(b);
        let resolve = |r: &blaze_ty::Arg| self.terms.shallow_resolve(STy(r.bits()));
        left.len() == right.len() && left.iter().zip(right).all(|(x, y)| resolve(x) == resolve(y))
    }

    fn rebuild_view(&mut self, original: Ty, view: TyView) -> Result<Ty, CheckError> {
        if let TyView::ExTrait(k, l) = view {
            let args = self.rebuild_existential_list(original, l);
            return self.mk(TyView::ExTrait(k, args));
        }
        if let TyView::ExProj { trait_, name, args_term } = view {
            let args_term = self.rebuild_existential_list(original, args_term);
            return self.mk(TyView::ExProj { trait_, name, args_term });
        }
        let Some(ty) = self.node(original.0).as_ty() else { return self.mk(view) };
        let k = self.terms.cx.tys.ty_kind(ty);
        if let (TyKind::Ref(r, ..), TyView::Ref(m, p)) = (k, view) {
            let p = self.bty(p);
            return Ok(Ty(self.terms.cx.tys.reference(r, p, mutability(m)).node().bits()));
        }
        if let (TyKind::OutRef(r, _), TyView::OutRef(p)) = (k, view) {
            let p = self.bty(p);
            return Ok(Ty(self.terms.cx.tys.out_ref(r, p).node().bits()));
        }
        if let (TyKind::Dynamic(_, r), TyView::Dynamic(l)) = (k, view) {
            let l = self.blist(l);
            return Ok(Ty(self.terms.cx.tys.dynamic(l, r).node().bits()));
        }
        if let (TyKind::FnPtr(..), TyView::FnPtr(l, h)) = (k, view) {
            let l = self.blist(l);
            let binder = self.terms.fn_binder(STy(original.0));
            return Ok(Ty(self.terms.fn_ptr(l, h, Some(binder))?.node().bits()));
        }
        self.mk(view)
    }

    fn mk(&mut self, v: TyView) -> Result<Ty, CheckError> {
        use blaze_ty::Ty as B;
        let t = match v {
            TyView::Bool => B::BOOL,
            TyView::Char => B::CHAR,
            TyView::Int(i) => terms::mk_int(&mut self.terms.cx.tys, facts::int(i)),
            TyView::Uint(u) => terms::mk_uint(&mut self.terms.cx.tys, facts::uint(u)),
            TyView::Float(f) => B::float(terms::b_float(facts::float(f))),
            TyView::Str => B::STR,
            TyView::Never => B::NEVER,
            TyView::Tuple(l) => {
                let l = self.blist(l);
                self.terms.cx.tys.tuple(l)
            }
            TyView::Record(s, l) => {
                let l = self.blist(l);
                self.terms.cx.tys.record(s.0, l)
            }
            TyView::Union(l) => {
                let l = self.blist(l);
                self.terms.cx.tys.union(l)
            }
            TyView::Ref(m, t) => {
                let t = self.bty(t);
                self.terms.cx.tys.reference(Region::ERASED, t, mutability(m))
            }
            TyView::OutRef(t) => {
                let t = self.bty(t);
                self.terms.cx.tys.out_ref(Region::ERASED, t)
            }
            TyView::Ptr(m, t) => {
                let t = self.bty(t);
                self.terms.cx.tys.ptr(t, mutability(m))
            }
            TyView::Array(t, n) => {
                let t = self.bty(t);
                let Some(n) = self.node(n.0).as_const() else {
                    return Err(CheckError::Malformed(crate::error::Malformed::Sort { node: n.0 }));
                };
                self.terms.cx.tys.array(t, n)
            }
            TyView::Slice(t) => {
                let t = self.bty(t);
                self.terms.cx.tys.slice(t)
            }
            TyView::Pat(t, l) => {
                let t = self.bty(t);
                let l = self.blist(l);
                self.terms.cx.tys.pat(t, l)
            }
            TyView::Adt(k, l) => {
                let d = self.terms.bdef(SDef(k.0));
                let l = self.blist(l);
                self.terms.cx.tys.adt(d, l)
            }
            TyView::FnDef(k, l) => {
                let d = self.terms.bdef(SDef(k.0));
                let l = self.blist(l);
                self.terms.cx.tys.fn_def(d, l)
            }
            TyView::FnPtr(l, h) => {
                if let Some(owner) = self.node(l.0).as_ty() {
                    if matches!(self.terms.cx.tys.ty_kind(owner), TyKind::FnPtr(..)) {
                        return self.rebuild_view(Ty(l.0), v);
                    }
                }
                let io = self.blist(l);
                self.terms.fn_ptr(io, h, None)?
            }
            TyView::Closure(e, sig) => {
                let mut h = crate::hash::StableHasher::new("blaze-typeck closure def");
                h.u32(e.0);
                let d = u128::from(h.finish());
                let solver_sig = self.rust_call_sig(sig)?;
                // Both call-kind and structural obligations wait on capture analysis.
                let (kind, upvars) = match self.rows.closures.get(&d) {
                    Some(r) => (r.kind, r.upvars),
                    None => {
                        let kind = self.fresh(VarKind::Const)?;
                        let upvars = self.fresh(VarKind::Ty)?;
                        let kind = self.node(kind.0).as_const().ok_or(CheckError::Malformed(crate::error::Malformed::Sort { node: kind.0 }))?;
                        (kind, self.bty(upvars))
                    }
                };
                self.rows.closures.insert(d, ClosureRow { expr: e, sig, kind, upvars });
                let def = self.terms.bdef(SDef(d));
                let args = self.terms.cx.tys.mk_list(&[kind.arg(), solver_sig.arg(), upvars.arg()]);
                self.terms.cx.tys.closure(def, args)
            }
            TyView::ClosureOf { owner, ordinal, args, sig, kind, upvars } => {
                return self.imported_closure(owner, ordinal, args, sig, kind, upvars);
            }
            // The owner's record and a caller reading it use the same nominal instance.
            TyView::CoroutineOf { owner, ordinal, args, output, interior } => {
                return self.imported_coroutine(owner, ordinal, args, output, interior);
            }
            // `Coroutine(def, [output, interior])`; its def a hash of the block's expression, as
            // a closure's (one per block of this body; the owner's key separates bodies).
            TyView::Future(e, output, interior) => {
                let mut h = crate::hash::StableHasher::new("blaze-typeck future def");
                h.u32(e.0);
                let d = u128::from(h.finish());
                self.rows.futures.insert(d, e);
                let def = self.terms.bdef(SDef(d));
                let (o, i) = (self.bty(output), self.bty(interior));
                let args = self.terms.cx.tys.mk_list(&[o.arg(), i.arg()]);
                self.terms.cx.tys.coroutine(def, args)
            }
            TyView::Param(i) => self.terms.cx.tys.param(i),
            TyView::Alias { trait_, name, args } => self.alias(trait_, name, args),
            TyView::Opaque(k, l) => {
                let d = self.terms.bdef(SDef(k.0));
                let l = self.blist(l);
                // RIGID: to the checker an opaque type is itself (the Reference, "Abstract
                // return types": "a caller of the function is not permitted to know the
                // concrete type"; the body that defines it has a variable instead:
                // rules/opaque_def.rs). A non-rigid alias is unified LAZILY (the pair is
                // deferred and counted as related), so a variable was never bound to an opaque
                // (`let out = mk();` left `out` unknown, and `&mut out` then met `&mut dyn Tr`
                // by plain unification, E0308 instead of the unsizing coercion), and an
                // opaque "equalled" any type until the deferred pair failed. Its auto traits
                // are still read from its hidden type (blaze-solve structural.rs matches the
                // alias rigid or not).
                //
                // After type checking (`TypingMode::PostAnalysis`) an opaque is NEVER rigid: it
                // is its hidden type (the Reference, "Impl trait"; rustc's `Reveal::All`), a
                // non-rigid alias the solver replaces by that type, one layer, wherever it meets
                // it (a trait goal's self type: blaze-solve alias.rs `needs_normalizing`; a
                // relation: a deferred `Projection` goal). It is then also the SAME term as the
                // solver's own reading of a record (infer/facts.rs makes every opaque
                // `Rigid::No`): a rigid `O` in an instance's arguments (a recursive future's
                // interior `(Pin<Box<O>>,)`) met the revealed hidden type's non-rigid `O`, the
                // deferred `Projection { O, O_rigid }` related `O_rigid` with the hidden
                // coroutine as a constructor, and the impl was `NoImpl`
                // (suite/opaque_post_analysis_recursive.rs). Equal handles end the reveal: the
                // hidden coroutine's `O` against the instance's `O` is one term.
                match self.mode {
                    TypingMode::PostAnalysis => self.terms.cx.tys.alias(AliasKind::Opaque, d, l),
                    TypingMode::Analysis | TypingMode::Coherence => self.terms.cx.tys.rigid_alias(AliasKind::Opaque, d, l),
                }
            }
            TyView::Infer(v) | TyView::ConstInfer(v) => {
                let kind = match v.kind {
                    VarKind::Ty => blaze_ty::VarKind::Ty,
                    VarKind::Int => blaze_ty::VarKind::Int,
                    VarKind::Float => blaze_ty::VarKind::Float,
                    VarKind::Const => blaze_ty::VarKind::Const,
                };
                // A handle is a node's bits, whether the node is a type or a const.
                return match self.terms.cx.var_node(blaze_ty::VarId { kind, index: v.index }) {
                    Some(n) => Ok(Ty(n.bits())),
                    None => Err(CheckError::Malformed(crate::error::Malformed::HoleInAnswer)),
                };
            }
            TyView::Error => B::ERROR,
            TyView::ConstValue { ty, bits } => {
                let vt = self.bty(ty);
                // A scalar, or an enum without generics (`PortableTys::variant_value`).
                let kind = self.terms.cx.tys.ty_kind(vt);
                if terms::s_val_ty(kind).is_none() && !matches!(kind, TyKind::Adt(_, l) if l == blaze_ty::List::EMPTY) {
                    return Err(CheckError::Malformed(crate::error::Malformed::ConstValueType { node: ty.0 }));
                }
                return Ok(Ty(self.terms.cx.tys.const_value(vt, bits).node().bits()));
            }
            TyView::ConstParam(i) => return Ok(Ty(self.terms.cx.tys.const_param(i).node().bits())),
            // blaze-ty's `dynamic` keeps the rows in the order given: the view's one order.
            TyView::Dynamic(l) => {
                if let Some(owner) = self.node(l.0).as_ty() {
                    if matches!(self.terms.cx.tys.ty_kind(owner), TyKind::Dynamic(..)) {
                        return Ok(Ty(l.0));
                    }
                }
                // A bare predicate list comes from the lifetime-free portable view.
                let preds = self.blist(l);
                self.terms.cx.tys.dynamic(preds, Region::ERASED)
            }
            TyView::ExTrait(k, l) => {
                let d = self.terms.bdef(SDef(k.0));
                let l = self.blist(l);
                self.terms.cx.tys.ex_trait(d, l)
            }
            TyView::ExProj { trait_, name, args_term } => {
                let d = assoc_def(trait_, name);
                self.facts.names.insert(d, (trait_, name));
                let def = self.terms.bdef(SDef(d));
                let l = self.blist(args_term);
                self.terms.cx.tys.ex_projection(def, l)
            }
            TyView::ExAuto(k) => {
                let d = self.terms.bdef(SDef(k.0));
                self.terms.cx.tys.ex_auto(d)
            }
            TyView::Foreign(k) => {
                let d = self.terms.bdef(SDef(k.0));
                self.terms.cx.tys.foreign(d)
            }
        };
        Ok(Ty(t.node().bits()))
    }

    fn take_malformed(&mut self) -> Option<crate::error::Malformed> {
        self.rows.malformed.take()
    }

    #[inline]
    fn ty_flags(&self, t: Ty) -> TyFlags {
        let node = self.node(t.0);
        if node.as_ty().is_none() && node.as_const().is_none() {
            return self.unreadable(t.0, crate::error::Unreadable::NotAType, TyFlags::default());
        }
        TyFlags::from_interned(self.terms.cx.tys.node_flags(node))
    }

    #[inline]
    fn prop_state(&self, t: Ty, prop: blaze_ty::Prop) -> blaze_ty::PropState {
        let Some(node) = self.terms.cx.tys.node_at(t.0) else {
            return self.unreadable(t.0, crate::error::Unreadable::NotInArena, blaze_ty::PropState::Unknown);
        };
        match node.as_ty() {
            Some(bty) => self.terms.cx.tys.props().prop_state(bty, prop),
            None if node.as_const().is_some() => blaze_ty::PropState::Unknown,
            None => self.unreadable(t.0, crate::error::Unreadable::NotAType, blaze_ty::PropState::Unknown),
        }
    }

    #[inline]
    fn list_flags(&self, l: TyList) -> TyFlags {
        TyFlags::from_interned(self.terms.cx.tys.node_flags(self.blist(l).node()))
    }

    /// One level of `t`. A handle it cannot view is noted (`unreadable`) and viewed as the error
    /// type: the body's check then fails with it by name (rule 20), never the process.
    fn view(&self, t: Ty) -> TyView {
        self.seen().view(t)
    }

    fn mk_list(&mut self, tys: &[Ty]) -> Result<TyList, CheckError> {
        // A list holds any argument: types and const terms (const generic arguments).
        let mut inline = [blaze_ty::Ty::ERROR.arg(); 8];
        let list = if let Some(inline) = inline.get_mut(..tys.len()) {
            for (slot, &t) in inline.iter_mut().zip(tys) {
                *slot = self.list_arg(t)?;
            }
            self.terms.cx.tys.mk_list(inline)
        } else {
            self.terms.args.clear();
            self.terms.args.reserve(tys.len().min(INITIAL_ARGS));
            for &t in tys {
                let arg = self.list_arg(t)?;
                self.terms.args.push(arg);
            }
            self.terms.cx.tys.mk_list(&self.terms.args)
        };
        Ok(TyList(list.node().bits()))
    }

    fn list_len(&self, l: TyList) -> u32 {
        self.seen().list_len(l)
    }

    fn list_get(&self, l: TyList, i: u32) -> Ty {
        self.seen().list_get(l, i)
    }

    fn fresh(&mut self, kind: VarKind) -> Result<Ty, CheckError> {
        let solver_kind = match kind {
            VarKind::Ty => blaze_solve::term::VarKind::Ty,
            VarKind::Int => blaze_solve::term::VarKind::Int,
            VarKind::Float => blaze_solve::term::VarKind::Float,
            VarKind::Const => blaze_solve::term::VarKind::Const,
        };
        Ok(Ty(self.terms.fresh(solver_kind)?.0))
    }

    fn shallow_resolve(&mut self, t: Ty) -> Ty {
        let n = self.seen().live_node(t.0);
        if let Some(c) = n.as_const() {
            return Ty(self.terms.cx.shallow_resolve_const(c).node().bits());
        }
        let Some(b) = n.as_ty() else {
            return self.unreadable(t.0, crate::error::Unreadable::NotAType, Ty(blaze_ty::Ty::ERROR.node().bits()));
        };
        Ty(self.terms.cx.shallow_resolve(b).node().bits())
    }

    fn resolve(&mut self, t: Ty) -> Result<Ty, CheckError> {
        self.exporter().resolve(t)
    }

    fn list_has_infer(&mut self, args: TyList) -> bool {
        self.list_flags(args).has(TyFlags::HAS_INFER)
            && self.resolved_list_has(args, blaze_solve::term::Flags::HAS_INFER, true)
    }

    fn var_mark(&self) -> crate::ty::VarMark {
        let count = |k: blaze_ty::VarKind| u32::try_from(self.terms.cx.vars.var_count(k)).unwrap_or(u32::MAX);
        crate::ty::VarMark([
            count(blaze_ty::VarKind::Ty),
            count(blaze_ty::VarKind::Int),
            count(blaze_ty::VarKind::Float),
            count(blaze_ty::VarKind::Const),
        ])
    }

    fn list_has_infer_since(&mut self, args: TyList, mark: crate::ty::VarMark) -> bool {
        let [tys, ints, floats, consts] = mark.0;
        let l = self.slist(args);
        for i in 0..l.len {
            let t = self.terms.list_get(l, i);
            if self.terms.flags(t).has(blaze_solve::term::Flags::HAS_RE_INFER) {
                return true;
            }
            let mut made = false;
            // `visit` resolves each node it meets (`shallow_resolve`), so a bound variable is
            // seen as its value.
            let walked = blaze_solve::fold::visit(&self.terms, &mut self.buffers.visit_work, t, |_, k| {
                if let blaze_solve::term::TyKind::Infer(v) = k {
                    made |= match terms::var_of_index(v.index) {
                        Some(id) => match id.kind {
                            blaze_ty::VarKind::Ty => id.index >= tys,
                            blaze_ty::VarKind::Int => id.index >= ints,
                            blaze_ty::VarKind::Float => id.index >= floats,
                            blaze_ty::VarKind::Const => id.index >= consts,
                            // VarMark has no region counter. A surviving region
                            // variable cannot be proven older than the probe.
                            blaze_ty::VarKind::Region => true,
                        },
                        // Not an index this context makes: say it holds one (no hint taken).
                        None => true,
                    };
                }
                true
            });
            self.buffers.visit_work.clear();
            // A walk past its limit says it holds one: the hint is not taken.
            if walked.is_err() || made {
                return true;
            }
        }
        false
    }

    fn unify(&mut self, a: Ty, b: Ty) -> Result<bool, CheckError> {
        self.unify_at(a, b, crate::ty::Cause::Body)
    }

    fn unify_at(&mut self, a: Ty, b: Ty, cause: crate::ty::Cause) -> Result<bool, CheckError> {
        #[cfg(test)]
        let (a, b) = {
            let (mut a, mut b) = (a, b);
            while self.plant == InferPlant::AnyLength {
                let (ra, rb) = (self.shallow_resolve(a), self.shallow_resolve(b));
                let (TyView::Array(ea, _), TyView::Array(eb, _)) = (self.view(ra), self.view(rb)) else { break };
                (a, b) = (ea, eb);
            }
            while self.plant == InferPlant::PatIsBase {
                let (ra, rb) = (self.shallow_resolve(a), self.shallow_resolve(b));
                let (left, right) = (self.view(ra), self.view(rb));
                if matches!((left, right), (TyView::Pat(..), TyView::Pat(..))) {
                    break;
                }
                if let TyView::Pat(base, _) = left {
                    a = base;
                } else if let TyView::Pat(base, _) = right {
                    b = base;
                } else {
                    break;
                }
            }
            (a, b)
        };
        let mut pairs: Vec<(STy, STy), Alloc<'a>> = Vec::new_in(self.alloc);
        let ok = self.terms.unify(STy(a.0), STy(b.0), blaze_solve::tys::Relate::Lazy, &mut pairs)?;
        if ok {
            self.defer(&pairs, cause)?;
        }
        Ok(ok)
    }

    fn snapshot(&mut self) -> InferSnapshot {
        InferSnapshot {
            cx: self.terms.cx.snapshot(),
            obs: self.buffers.obs.len(),
            undo: self.buffers.undo.len(),
            errors: self.buffers.errors.len(),
            error_at: self.error_at,
            env_clauses: self.env_clauses.len(),
            env: self.env,
        }
    }

    fn rollback_to(&mut self, s: InferSnapshot) {
        let bindings_before = self.terms.bindings_len();
        if !self.terms.cx.rollback_to(s.cx) {
            return;
        }
        let state_undone = self.buffers.undo.len() > s.undo;
        while self.buffers.undo.len() > s.undo {
            let Some((i, old)) = self.buffers.undo.pop() else { break };
            let idx = crate::u32_to_usize(i);
            if idx < self.buffers.state.len() {
                self.write_state(idx, old);
            }
        }
        let obs_truncated = self.buffers.obs.len() > s.obs;
        if obs_truncated {
            for ob in self.buffers.obs.iter().skip(s.obs).rev() {
                let Some(trait_) = self.indexed_trait(ob.goal) else { continue };
                if let Some(entry) = self.obs_2arg_by_trait.get_mut(&trait_) {
                    entry.indices.pop();
                    if entry.first_active > entry.indices.len() {
                        entry.first_active = entry.indices.len();
                    }
                }
            }
        }
        if state_undone || self.terms.bindings_len() < bindings_before {
            self.obs_rollback_epoch = self.obs_rollback_epoch.wrapping_add(1);
        }
        if self.closure_obs.valid && (obs_truncated || self.terms.bindings_len() < bindings_before) {
            self.closure_obs.valid = false;
        }
        self.buffers.obs.truncate(s.obs);
        self.buffers.preds.truncate(s.obs);
        self.buffers.state.truncate(s.obs);
        self.first_pending_ob = self.first_pending_ob.min(self.buffers.state.len());
        self.first_active_ob = self.first_active_ob.min(self.buffers.state.len());
        self.buffers.errors.truncate(s.errors);
        self.error_at = s.error_at;
        self.env_clauses.truncate(s.env_clauses);
        self.env = s.env;
        if self.fulfill.is_some()
            && (s.obs < self.fulfill_registered
                || s.undo < self.fulfill_undo
                || self.fulfill_env != self.env
                || self.terms.bindings_len() < self.fulfill_bindings)
        {
            self.invalidate_fulfill();
        }
    }

    fn commit(&mut self, s: InferSnapshot) {
        self.terms.cx.commit(s.cx);
    }

    fn assume(&mut self, clause: Goal) -> Result<(), CheckError> {
        let pred = self.pred(clause);
        self.env_clauses.push(Clause { pred, bound: 0 });
        self.env = None;
        Ok(())
    }

    fn select_writeback_impl<W: World>(
        &mut self,
        reads: &mut Reads<'_, '_, W>,
        own: crate::instance::OwnClosures<'_>,
        trait_: ItemKey,
        args: &[crate::portable::PTy],
        types: &mut crate::portable::PortableTys<'_>,
        with_owner_env: bool,
    ) -> Result<Option<(ItemKey, crate::ids::List)>, crate::instance::ResolveError> {
        // Keep the terms, fact cache and solver warm. The old selection context had no
        // body obligations or assumptions. Reimport owner clauses only for generic rows.
        let clauses = core::mem::replace(&mut self.env_clauses, Vec::new_in(self.alloc));
        let env = self.env.take();
        let s = self.snapshot();
        let floor = core::mem::replace(&mut self.obs_floor, s.obs);
        self.error_at = self.buffers.errors.len();
        self.invalidate_fulfill();
        let foreign = self.rows.foreign.len();
        let coroutines = self.rows.foreign_coroutines.len();
        let malformed = self.rows.malformed.get();
        let result = if with_owner_env {
            crate::instance::select_owning_owner(self, reads, own.owner, Some(own), trait_, args, types)
        } else {
            crate::instance::select_owning(self, reads, Some(own), trait_, args, types)
        };
        self.rollback_to(s);
        self.rows.foreign.truncate(foreign);
        self.rows.foreign_coroutines.truncate(coroutines);
        self.rows.malformed.set(malformed);
        self.env_clauses = clauses;
        self.env = env;
        self.obs_floor = floor;
        self.invalidate_fulfill();
        result
    }

    fn register(&mut self, ob: Obligation) -> Result<(), CheckError> {
        let p = self.pred(ob.goal);
        self.push_ob(ob, p)
    }

    fn select_where_possible<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        self.select(reads)
    }

    fn select_all<W: World>(&mut self, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        self.select(reads)?;
        #[cfg(test)]
        if self.plant == InferPlant::AmbiguityByOrder {
            self.settle_by_order(reads)?;
            self.select(reads)?;
        }
        for i in self.obs_floor.max(self.first_active_ob)..self.buffers.obs.len() {
            let Some((&state, &obligation)) = self.buffers.state.get(i).zip(self.buffers.obs.get(i)) else {
                return Err(CheckError::Malformed(Self::missing_ob(i)).into());
            };
            if matches!(state, State::Pending | State::Overflow) {
                self.buffers.errors.push(FulfillError { obligation, kind: FulfillErrorKind::Ambiguous, because: None });
                self.set_state(i, State::Fails);
            }
        }
        Ok(())
    }

    fn next_error(&mut self) -> Option<FulfillError> {
        let e = self.buffers.errors.get(self.error_at).copied()?;
        self.error_at += 1;
        Some(e)
    }

    fn pending_goals(&self, out: &mut blaze_own::cap::Vec<Goal>, alloc: blaze_own::Alloc<'_>) -> Result<(), CheckError> {
        for (ob, &st) in self.buffers.obs.iter().zip(self.buffers.state.iter()).skip(self.first_pending_ob) {
            if st == State::Pending {
                with alloc = alloc { out.try_push(ob.goal).map_err(|r| crate::error::table_alloc(r.why))?; }
            }
        }
        Ok(())
    }

    fn pending_obligations(&self, out: &mut blaze_own::cap::Vec<Obligation>, alloc: blaze_own::Alloc<'_>) -> Result<(), CheckError> {
        for (ob, &st) in self.buffers.obs.iter().zip(self.buffers.state.iter()).skip(self.first_pending_ob) {
            if st == State::Pending {
                with alloc = alloc { out.try_push(*ob).map_err(|r| crate::error::table_alloc(r.why))?; }
            }
        }
        Ok(())
    }

    fn may_hold<W: World>(&mut self, goal: Goal, reads: &mut Reads<'_, '_, W>) -> Result<bool, Stop> {
        let s = self.snapshot();
        let pred = self.pred(goal);
        let r = self.evaluate(pred, reads);
        self.rollback_to(s);
        Ok(!matches!(r?, Answer::No))
    }

    fn why_chain<W: World>(
        &mut self,
        goal: Goal,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        self.why_walk(goal, steps, reads, steps_alloc)
    }

    fn why_maybe_chain<W: World>(
        &mut self,
        goal: Goal,
        steps: &mut blaze_own::cap::Vec<crate::diag::PendingWhyStep>,
        reads: &mut Reads<'_, '_, W>,
        steps_alloc: blaze_own::Alloc<'_>,
    ) -> Result<Option<crate::diag::WhyLeaf>, Stop> {
        self.why_maybe_walk(goal, steps, reads, steps_alloc)
    }

    fn probe_answer<W: World>(
        &mut self,
        goal: Goal,
        skip: &dyn Fn(ItemKey) -> bool,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<(Answer, Option<ItemKey>), Stop> {
        InferCtxIn::probe_answer(self, goal, skip, reads)
    }

    fn why_leaf<W: World>(&mut self, goal: Goal, reads: &mut Reads<'_, '_, W>) -> Result<Option<(ItemKey, TyList)>, Stop> {
        let mut steps = crate::scratch_vec(self.alloc);
        if self.why_walk(goal, &mut steps, reads, self.alloc)?.is_none() || steps.len() < 2 {
            return Ok(None);
        }
        Ok(steps.last().and_then(|s| s.goal))
    }

    fn normalize<W: World>(
        &mut self,
        trait_: ItemKey,
        args: TyList,
        name: Name,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<Option<Normalized>, Stop> {
        let non_ground_mask = blaze_ty::Flags::TY_INFER | blaze_ty::Flags::CT_INFER | blaze_ty::Flags::RE_INFER;
        let args_flags = self.terms.cx.tys.node_flags(self.blist(args).node());
        let cache_key = if !args_flags.has(non_ground_mask) && args_flags.outer_binder() == 0 {
            let env = self.env(reads)?;
            let key = (env, trait_, name, args);
            if let Some(&cached) = self.norm_memo.get(&key) {
                return Ok(cached);
            }
            Some(key)
        } else {
            None
        };
        let holes_before = reads.hole_count();
        let s = self.snapshot();
        let alias = self.alias(trait_, name, args);
        let var = match self.fresh(VarKind::Ty) {
            Ok(var) => var,
            Err(e) => {
                self.rollback_to(s);
                return Err(e.into());
            }
        };
        let pred = Pred::Projection { alias: STy(alias.node().bits()), term: STy(var.0) };
        let out = match self.evaluate(pred, reads) {
            Ok(answer @ (Answer::Yes | Answer::Maybe(Certainty::Yes | Certainty::Ambiguous))) => {
                let ambiguous = matches!(answer, Answer::Maybe(Certainty::Ambiguous));
                // Two candidates can leave the fresh variable unconstrained. A variable
                // unified with another variable (e.g. Deref::Target = ?T) must be kept.
                if ambiguous && self.terms.cx.is_singleton_ty_var(self.bty(var)) {
                    self.rollback_to(s);
                    None
                } else {
                    // Follow region unions as well as type and const bindings.
                    let resolved = match self.resolve(var) {
                        Ok(ty) => ty,
                        Err(e) => {
                            self.rollback_to(s);
                            return Err(e.into());
                        }
                    };
                    self.commit(s);
                    Some(if ambiguous { Normalized::Ambiguous(resolved) } else { Normalized::Certain(resolved) })
                }
            }
            Ok(Answer::No) => {
                self.rollback_to(s);
                None
            }
            Ok(Answer::Maybe(Certainty::Overflow | Certainty::OverflowLimit)) => {
                // The memo key does not include the solver's remaining budget.
                self.rollback_to(s);
                return Ok(None);
            }
            Err(e) => {
                self.rollback_to(s);
                return Err(e);
            }
        };
        let Some(key) = cache_key else { return Ok(out) };
        if reads.hole_count() != holes_before || self.rows.malformed.get().is_some() || self.norm_memo.len() >= MAX_NORM_MEMO {
            return Ok(out);
        }
        if let Some(Normalized::Certain(ty) | Normalized::Ambiguous(ty)) = out {
            let flags = self.terms.cx.tys.node_flags(self.node(ty.0));
            if flags.has(non_ground_mask) || flags.outer_binder() != 0 {
                return Ok(out);
            }
        }
        self.norm_memo.insert(key, out);
        Ok(out)
    }

    fn settle_closure(&mut self, closure: ExprId, kind: crate::ty::ClosureKind, upvars: Option<Ty>) -> Result<(), CheckError> {
        use blaze_solve::term::{CLOSURE_FN, CLOSURE_FN_MUT, CLOSURE_FN_ONCE};
        let mut h = crate::hash::StableHasher::new("blaze-typeck closure def");
        h.u32(closure.0);
        let id = u128::from(h.finish());
        let Some(&row) = self.rows.closures.get(&id) else {
            return Err(CheckError::Malformed(crate::error::Malformed::ClosureNotMade(closure)));
        };
        let v = match kind {
            crate::ty::ClosureKind::Fn => CLOSURE_FN,
            crate::ty::ClosureKind::FnMut => CLOSURE_FN_MUT,
            crate::ty::ClosureKind::FnOnce => CLOSURE_FN_ONCE,
        };
        let value = self.terms.cx.tys.const_value(blaze_ty::Ty::uint(blaze_ty::UintTy::Usize), u128::from(v));
        let env = match upvars {
            Some(t) => t,
            None => {
                let def = self.terms.bdef(SDef(id));
                Ty(self.terms.cx.tys.foreign(def).node().bits())
            }
        };
        // A capture conflict must not leave the call kind bound or any
        // deferred projection registered from a partially settled closure.
        let snapshot = self.snapshot();
        let result = self.unify(Ty(row.kind.node().bits()), Ty(value.node().bits()))
            .and_then(|ok| if ok { self.unify(Ty(row.upvars.node().bits()), env) } else { Ok(false) });
        match result {
            Ok(true) => {
                self.commit(snapshot);
                Ok(())
            }
            Ok(false) => {
                self.rollback_to(snapshot);
                Err(CheckError::Malformed(crate::error::Malformed::ClosureCaptureConflict(closure)))
            }
            Err(e) => {
                self.rollback_to(snapshot);
                Err(e)
            }
        }
    }

    fn closure_hint(&mut self, var: Ty, fn_traits: [ItemKey; 3], output: Name) -> Result<Option<((TyList, crate::ty::Cause, crate::ty::ClosureKind), Option<(Ty, crate::ty::Cause)>)>, CheckError> {
        let v = self.shallow_resolve(var);
        let v_is_infer = matches!(self.view(v), TyView::Infer(_));
        let epoch = self.obs_rollback_epoch;
        let mut best: Option<(usize, TyList, crate::ty::Cause, crate::ty::ClosureKind)> = None;
        let [_, _, once_trait] = fn_traits;
        let kinds = [crate::ty::ClosureKind::Fn, crate::ty::ClosureKind::FnMut, crate::ty::ClosureKind::FnOnce];
        for (ti, (&want_trait, kind)) in fn_traits.iter().zip(kinds).enumerate() {
            if fn_traits.iter().take(ti).any(|&earlier| earlier == want_trait) {
                continue;
            }
            let Some(len) = self.obs_2arg_by_trait.get(&want_trait).map(|e| e.indices.len()) else {
                continue;
            };
            let start = if v_is_infer {
                let Some(entry) = self.obs_2arg_by_trait.get_mut(&want_trait) else { continue };
                if entry.epoch != epoch {
                    entry.first_active = 0;
                    entry.epoch = epoch;
                }
                entry.first_active
            } else {
                0
            };
            let mut new_active = start;
            let mut prefix_dead = v_is_infer;
            for pos in start..len {
                let Some(&idx) = self.obs_2arg_by_trait.get(&want_trait).and_then(|entry| entry.indices.get(pos)) else {
                    return Ok(None);
                };
                let i = crate::u32_to_usize(idx);
                if best.is_some_and(|(best_i, _, _, _)| i >= best_i) {
                    break;
                }
                let Some((&ob, &state)) = self.buffers.obs.get(i).zip(self.buffers.state.get(i)) else {
                    return Ok(None);
                };
                if state != State::Pending {
                    if prefix_dead {
                        new_active = pos + 1;
                    }
                    continue;
                }
                let (is_trait, args) = match ob.goal {
                    Goal::Trait { args, .. } => (true, args),
                    Goal::Projection { args, .. } => (false, args),
                    Goal::WellFormed(_) | Goal::ConstHolds { .. } | Goal::ForFields { .. } => continue,
                };
                let self_ty = self.shallow_resolve(self.list_get(args, 0));
                if prefix_dead && !matches!(self.view(self_ty), TyView::Infer(_)) {
                    new_active = pos + 1;
                    continue;
                }
                prefix_dead = false;
                if is_trait && self_ty == v {
                    let tuple = self.shallow_resolve(self.list_get(args, 1));
                    if let TyView::Tuple(l) = self.view(tuple) {
                        // Where the expectation came from (D148): the obligation's cause, a
                        // clause of a use (`Cause::Clause`) when a declared bound filed it.
                        best = Some((i, l, ob.cause, kind));
                        break;
                    }
                }
            }
            if v_is_infer && new_active > start {
                if let Some(entry) = self.obs_2arg_by_trait.get_mut(&want_trait) {
                    entry.first_active = new_active;
                }
            }
        }
        let Some((_, inputs, cause, kind)) = best else { return Ok(None) };
        // Output belongs to the Once supertrait at these same arguments. Another bound on
        // this variable may project a different Output, and may precede the callable bound:
        // a projection whose `Args` cannot equal the inputs is another bound's. "Can equal",
        // a rolled-back unification (rustc's `can_eq`), never the same list: each clause of a
        // bound is lowered on its own (machine.rs `register_predicates`), so an alias in `Args`
        // (reth's `F: FnOnce(RpcContext<'_, NodeAdapter<T, CB::Components>, AO::EthApi>) ->
        // eyre::Result<()>`) is one fresh normalization variable in the trait goal and another
        // in the projection. Compared as lists, the output was lost there and the closure's
        // return type was left to its body: tempo's crates/zones/node/tests/it/utils.rs:2658.
        let inputs_tuple = self.mk(TyView::Tuple(inputs))?;
        if let Some(entry) = self.obs_2arg_by_trait.get_mut(&once_trait) {
            let len = entry.indices.len();
            let start = if v_is_infer {
                if entry.epoch != epoch {
                    entry.first_active = 0;
                    entry.epoch = epoch;
                }
                entry.first_active
            } else {
                0
            };
            for pos in start..len {
                let Some(&idx) = self.obs_2arg_by_trait.get(&once_trait).and_then(|entry| entry.indices.get(pos)) else {
                    return Ok(None);
                };
                let i = crate::u32_to_usize(idx);
                let Some((&ob, &state)) = self.buffers.obs.get(i).zip(self.buffers.state.get(i)) else {
                    return Ok(None);
                };
                let Goal::Projection { trait_, args, name, term } = ob.goal else { continue };
                if state == State::Pending
                    && trait_ == once_trait
                    && name == output
                    && self.shallow_resolve(self.list_get(args, 0)) == v
                {
                    let tuple = self.shallow_resolve(self.list_get(args, 1));
                    let TyView::Tuple(l) = self.view(tuple) else { continue };
                    let same = if l == inputs {
                        true
                    } else if self.list_len(l) != self.list_len(inputs) {
                        false
                    } else {
                        let s = self.snapshot();
                        let can = self.unify(tuple, inputs_tuple);
                        self.rollback_to(s);
                        can?
                    };
                    if same {
                        return Ok(Some(((inputs, cause, kind), Some((term, ob.cause)))));
                    }
                }
            }
        }
        Ok(Some(((inputs, cause, kind), None)))
    }

    fn closure_used_only_once(
        &mut self,
        closure: ExprId,
        once_traits: [Option<ItemKey>; 2],
        ref_traits: [Option<ItemKey>; 4],
    ) -> bool {
        if !self.closure_obs.valid {
            self.closure_obs.by_closure.clear();
            self.closure_obs.unresolved.clear();
            self.closure_obs.scanned = 0;
            self.closure_obs.valid = true;
        }
        let obs_len = self.buffers.obs.len();
        let scanned = self.closure_obs.scanned;
        for i in scanned..obs_len {
            let Some(ob) = self.buffers.obs.get(i) else {
                self.closure_obs.valid = false;
                return false;
            };
            let (trait_, args) = match ob.goal {
                Goal::Trait { trait_, args } | Goal::Projection { trait_, args, .. } => (trait_, args),
                Goal::WellFormed(_) | Goal::ConstHolds { .. } | Goal::ForFields { .. } => continue,
            };
            if self.list_len(args) == 0 {
                continue;
            }
            let self_ty = self.shallow_resolve(self.list_get(args, 0));
            let head = self.view(self_ty);
            if let TyView::Closure(e, _) = head {
                self.closure_obs.by_closure.insert((e, trait_));
            } else if let TyView::Infer(_) = head {
                self.closure_obs.unresolved.push(i);
            }
        }
        self.closure_obs.scanned = obs_len;
        let mut keep = 0usize;
        let unresolved_len = self.closure_obs.unresolved.len();
        for pos in 0..unresolved_len {
            let Some(&idx) = self.closure_obs.unresolved.get(pos) else {
                self.closure_obs.valid = false;
                return false;
            };
            let Some(ob) = self.buffers.obs.get(idx) else {
                self.closure_obs.valid = false;
                return false;
            };
            let (trait_, args) = match ob.goal {
                Goal::Trait { trait_, args } | Goal::Projection { trait_, args, .. } => (trait_, args),
                Goal::WellFormed(_) | Goal::ConstHolds { .. } | Goal::ForFields { .. } => continue,
            };
            let self_ty = self.shallow_resolve(self.list_get(args, 0));
            let head = self.view(self_ty);
            if let TyView::Closure(e, _) = head {
                self.closure_obs.by_closure.insert((e, trait_));
            } else if let TyView::Infer(_) = head {
                let Some(slot) = self.closure_obs.unresolved.get_mut(keep) else {
                    self.closure_obs.valid = false;
                    return false;
                };
                *slot = idx;
                keep += 1;
            }
        }
        self.closure_obs.unresolved.truncate(keep);
        let observed = |trait_: &ItemKey| self.closure_obs.by_closure.contains(&(closure, *trait_));
        once_traits.iter().flatten().any(observed) && !ref_traits.iter().flatten().any(observed)
    }

    fn remember_schema(&mut self, schema: RecordSchema, names: &[Name]) {
        self.facts.remember_schema(schema, names);
    }

    fn mk_record_with_defaults(&mut self, schema: RecordSchema, defaults: u64, fields: TyList) -> Result<Ty, CheckError> {
        let l = self.blist(fields);
        let t = self.terms.cx.tys.record_with_defaults(schema.0, defaults, l);
        Ok(Ty(t.node().bits()))
    }

    fn record_defaults_tag(&self, t: Ty) -> u64 {
        let Some(b) = self.seen().live_node(t.0).as_ty() else { return 0 };
        self.terms.cx.tys.record_defaults_tag(self.terms.cx.probe(b))
    }

    fn inherent_into<W: World>(
        &mut self,
        shape: crate::world::Shape,
        name: Name,
        reads: &mut Reads<'_, '_, W>,
        out: &mut blaze_own::cap::Vec<crate::world::AssocItem>,
        alloc: blaze_own::Alloc<'_>,
    ) -> Result<(), Stop> {
        with alloc = alloc {
            out.try_extend_from_slice(self.facts.inherent(shape, name, reads)?).map_err(crate::error::table_alloc)?;
        }
        Ok(())
    }
}

fn mutability(m: crate::ids::Mutbl) -> blaze_ty::Mutability {
    match m {
        crate::ids::Mutbl::Not => blaze_ty::Mutability::Not,
        crate::ids::Mutbl::Mut => blaze_ty::Mutability::Mut,
    }
}

fn mutbl(m: blaze_ty::Mutability) -> crate::ids::Mutbl {
    match m {
        blaze_ty::Mutability::Not => crate::ids::Mutbl::Not,
        blaze_ty::Mutability::Mut => crate::ids::Mutbl::Mut,
    }
}

fn typeck_int(i: blaze_ty::IntTy) -> crate::ids::IntTy {
    use crate::ids::IntTy as T;
    match i {
        blaze_ty::IntTy::Isize => T::Isize,
        blaze_ty::IntTy::I8 => T::I8,
        blaze_ty::IntTy::I16 => T::I16,
        blaze_ty::IntTy::I32 => T::I32,
        blaze_ty::IntTy::I64 => T::I64,
        blaze_ty::IntTy::I128 => T::I128,
    }
}

fn typeck_uint(u: blaze_ty::UintTy) -> crate::ids::UintTy {
    use crate::ids::UintTy as T;
    match u {
        blaze_ty::UintTy::Usize => T::Usize,
        blaze_ty::UintTy::U8 => T::U8,
        blaze_ty::UintTy::U16 => T::U16,
        blaze_ty::UintTy::U32 => T::U32,
        blaze_ty::UintTy::U64 => T::U64,
        blaze_ty::UintTy::U128 => T::U128,
    }
}

fn typeck_float(f: blaze_ty::FloatTy) -> crate::ids::FloatTy {
    use crate::ids::FloatTy as T;
    match f {
        blaze_ty::FloatTy::F16 => T::F16,
        blaze_ty::FloatTy::F32 => T::F32,
        blaze_ty::FloatTy::F64 => T::F64,
        blaze_ty::FloatTy::F128 => T::F128,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CheckError, FulfillErrorKind, Goal, InferCtx, Name, Normalized, Obligation, Reads, Region,
        State, Stop, Ty, TyFlags, TyKind, TyList, TyView, TypeCtx, VarKind, terms,
    };

    #[test]
    fn try_adjustments_require_disjoint_members() -> Result<(), CheckError> {
        use crate::ids::ExprId;
        use blaze_ty::union_ty::UnionError;

        let alloc = blaze_own::testing::heap().alloc();
        let mut infer = InferCtx::new_in(alloc);
        let ok = infer.mk(TyView::Bool)?;
        let t = infer.mk(TyView::Param(0))?;
        let u = infer.mk(TyView::Param(1))?;
        let generic = infer.mk_list(&[t, u])?;
        let src = infer.mk(TyView::Union(generic))?;
        // A singleton source isolates destination validation from source overlap checks.
        let sites = [(ExprId(0), ok, t), (ExprId(1), ok, src)];
        let adjustments = infer.union_try_adjustments(generic, &sites, alloc)?;
        assert!(matches!(
            adjustments.as_slice(),
            [Err(UnionError::ParamOverlap { .. }), Err(UnionError::ParamOverlap { .. })]
        ));

        let ch = infer.mk(TyView::Char)?;
        let word = infer.mk(TyView::Uint(crate::ids::UintTy::U32))?;
        let pair = infer.mk_list(&[ok, ch])?;
        let wider = infer.mk_list(&[ok, ch, word])?;
        let src = infer.mk(TyView::Union(pair))?;
        let sites = [(ExprId(0), ok, src)];
        for (members, expected) in [(pair, None), (wider, Some(crate::AdjustKind::UnionWiden))] {
            let adjustments = infer.union_try_adjustments(members, &sites, alloc)?;
            assert_eq!(adjustments.as_slice(), &[Ok(expected)]);
        }
        Ok(())
    }

    #[test]
    fn view_lists_retain_object_bounds_and_function_headers() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let param = cx.terms.cx.tys.re_early_param(0);
        let bound = cx.terms.cx.tys.re_bound(0, 0);
        let placeholder = cx.terms.cx.tys.re_placeholder(blaze_ty::Universe(1), 0);
        let mut previous = None;
        for r in [Region::STATIC, param, bound, placeholder] {
            let object = Ty(cx.terms.cx.tys.dynamic(blaze_ty::List::EMPTY, r).node().bits());
            let view = cx.view(object);
            let TyView::Dynamic(l) = view else { panic!("expected trait object") };
            assert_eq!(cx.list_len(l), 0);
            assert_eq!(cx.mk(view)?, object);
            if let Some(other) = previous {
                assert_ne!(cx.view(other), view);
                assert!(!cx.same_region_header(other, object));
                assert!(!cx.unify(other, object)?);
            }
            previous = Some(object);
        }

        let input = cx.terms.cx.tys.reference(bound, blaze_ty::Ty::BOOL, blaze_ty::Mutability::Not);
        let input = Ty(input.node().bits());
        let io = cx.mk_list(&[input, input])?;
        let ptr = cx.mk(TyView::FnPtr(io, crate::ids::FnPtrHeader::RUST))?;
        let TyKind::FnPtr(sig, h) = cx.terms.cx.tys.ty_kind(cx.bty(ptr)) else { panic!("expected fn") };
        assert_eq!(h.bound_vars(), 1);
        let effects = blaze_ty::effect_ty::EffectSet::BLOCK;
        let marked = cx.with_fn_effects(ptr, effects)?;
        assert_eq!(cx.fn_ptr_header(marked), Some(h.with_effects(effects)));
        assert_eq!(cx.declared_fn_effects(ptr), None);
        assert_eq!(cx.declared_fn_effects(marked), Some(effects));
        let wider = terms::b_header(crate::ids::FnPtrHeader::RUST, 2);
        let other = Ty(cx.terms.cx.tys.fn_ptr(sig, wider).node().bits());
        let tupled = cx.rust_call_sig(other)?;
        let TyKind::FnPtr(_, tupled_header) = cx.terms.cx.tys.ty_kind(tupled) else { panic!("expected rust-call signature") };
        assert_eq!(tupled_header, wider);
        assert!(!cx.same_region_header(ptr, other));
        assert!(!cx.unify(ptr, other)?);
        for t in [ptr, other] {
            let view = cx.view(t);
            let TyView::FnPtr(l, _) = view else { panic!("expected fn view") };
            assert_eq!(cx.list_get(l, 0), input);
            assert_eq!(cx.mk(view)?, t);
        }
        assert_eq!(cx.take_malformed(), None);
        Ok(())
    }

    #[test]
    fn overflow_stays_active_across_probe_rollback() -> Result<(), Stop> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let ty = cx.mk(TyView::Bool)?;
        let ob = Obligation { goal: Goal::WellFormed(ty), cause: crate::ty::Cause::Body };
        cx.register(ob)?;
        cx.set_state(0, State::Fails);
        let settled = cx.snapshot();
        cx.register(ob)?;
        cx.set_state(1, State::Overflow);
        cx.register(ob)?;
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (1, 2));

        let probe = cx.snapshot();
        cx.set_state(1, State::Fails);
        cx.set_state(2, State::Fails);
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (3, 3));
        cx.rollback_to(probe);
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (1, 2));
        // A writeback probe must skip the earlier overflow, which still needs a
        // diagnostic when the body resumes. Neither overflow is pending.
        let mut world = crate::fixture::Fx::new();
        world.finish();
        let mut reads = Reads::new_in(&world, cx.alloc);
        cx.set_state(2, State::Overflow);
        cx.obs_floor = 2;
        cx.invalidate_fulfill();
        cx.select_all(&mut reads)?;
        assert_eq!(cx.next_error().map(|error| error.kind), Some(FulfillErrorKind::Ambiguous));
        assert_eq!(cx.next_error(), None);
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (1, 3));
        cx.obs_floor = 0;
        cx.invalidate_fulfill();
        cx.select_all(&mut reads)?;
        assert_eq!(cx.next_error().map(|error| error.kind), Some(FulfillErrorKind::Ambiguous));
        assert_eq!(cx.next_error(), None);
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (3, 3));

        cx.rollback_to(settled);
        cx.register(ob)?;
        assert_eq!((cx.first_active_ob, cx.first_pending_ob), (1, 1));
        Ok(())
    }

    #[test]
    fn list_scratch_preserves_const_arguments_after_a_sort_error() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let constant = cx.mk(TyView::ConstParam(1))?;
        let bad = Ty(cx.mk_list(&[])?.0);
        let mut args = [constant; 9];
        args[8] = bad;
        for len in [8usize, 9] {
            assert_eq!(
                cx.mk_list(&args[9 - len..]),
                Err(CheckError::Malformed(crate::error::Malformed::Sort { node: bad.0 })),
            );
        }
        let list = cx.mk_list(&[constant; 9])?;
        assert_eq!(cx.list_len(list), 9);
        assert_eq!(cx.list_get(list, 8), constant);
        Ok(())
    }

    #[test]
    fn list_queries_follow_bindings_and_keep_const_arguments() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let var = cx.fresh(VarKind::Ty)?;
        let args = cx.mk_list(&[var])?;
        assert!(cx.list_has_infer(args));
        assert!(!cx.has_param(args));
        let param = cx.mk(TyView::Param(0))?;
        assert!(cx.unify(var, param)?);
        assert!(!cx.list_has_infer(args));
        assert!(cx.has_param(args));

        let constant = cx.mk(TyView::ConstParam(1))?;
        let args = cx.mk_list(&[constant])?;
        assert!(cx.list_flags(args).has(TyFlags::HAS_PARAM));
        assert!(cx.has_param(args));
        assert!(!cx.list_has_infer(args));
        assert_eq!(cx.prop_state(constant, blaze_ty::Prop::IS_COPY), blaze_ty::PropState::Unknown);
        assert_eq!(cx.take_malformed(), None);
        Ok(())
    }

    #[test]
    fn hints_cannot_export_probe_region_handles() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let mark = cx.var_mark();
        let probe = cx.snapshot();
        let region = cx.terms.cx.next_region_var();
        let ty = cx.terms.cx.tys.reference(region, blaze_ty::Ty::BOOL, blaze_ty::Mutability::Not);
        let args = cx.mk_list(&[Ty(ty.node().bits())])?;
        assert!(cx.list_has_infer_since(args, mark));
        let static_ty = cx.terms.cx.tys.reference(Region::STATIC, blaze_ty::Ty::BOOL, blaze_ty::Mutability::Not);
        assert!(cx.unify(Ty(ty.node().bits()), Ty(static_ty.node().bits()))?);
        assert_eq!(cx.resolve(Ty(ty.node().bits()))?, Ty(static_ty.node().bits()));
        let header = terms::b_header(crate::ids::FnPtrHeader::RUST, 2);
        let io = cx.terms.cx.tys.mk_list(&[ty.arg()]);
        let ptr = cx.terms.cx.tys.fn_ptr(io, header);
        let io = cx.terms.cx.tys.mk_list(&[static_ty.arg()]);
        let expected = cx.terms.cx.tys.fn_ptr(io, header);
        assert_eq!(cx.resolve(Ty(ptr.node().bits()))?, Ty(expected.node().bits()));
        cx.rollback_to(probe);
        Ok(())
    }

    #[test]
    fn region_inference_alone_does_not_require_list_resolution() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let region = cx.terms.cx.next_region_var();
        let reference = cx.terms.cx.tys.reference(region, blaze_ty::Ty::BOOL, blaze_ty::Mutability::Not);
        assert!(cx.terms.cx.tys.props().has_infer(reference));
        let args = cx.mk_list(&[Ty(reference.node().bits())])?;
        assert!(!cx.list_flags(args).has(TyFlags::HAS_INFER));
        assert!(!cx.list_has_infer(args));
        assert!(!cx.has_param(args));
        assert_eq!(cx.take_malformed(), None);
        Ok(())
    }

    #[test]
    fn property_query_records_a_list_passed_as_a_type() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let bad = Ty(cx.mk_list(&[])?.0);
        assert_eq!(cx.prop_state(bad, blaze_ty::Prop::IS_COPY), blaze_ty::PropState::Unknown);
        assert_eq!(cx.take_malformed(), Some(crate::error::Malformed::Unreadable {
            node: bad.0, what: crate::error::Unreadable::NotAType,
        }));
        Ok(())
    }

    #[test]
    fn list_flag_rejection_still_records_a_bad_handle() -> Result<(), CheckError> {
        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let bad = TyList(cx.mk(TyView::Bool)?.0);
        let error = crate::error::Malformed::Unreadable { node: bad.0, what: crate::error::Unreadable::NotAList };
        assert!(!cx.list_has_infer(bad));
        assert_eq!(cx.take_malformed(), Some(error));
        assert!(!cx.has_param(bad));
        assert_eq!(cx.take_malformed(), Some(error));
        Ok(())
    }

    #[test]
    fn projection_overflow_is_retried_with_a_larger_budget() -> Result<(), Stop> {
        use crate::ids::UintTy;

        let mut world = crate::fixture::Fx::new();
        let base = world.tr("Base", 1, std::vec![], &[]);
        let middle = world.tr("Middle", 1, std::vec![], &[]);
        let project = world.tr("Project", 1, std::vec![], &["Out"]);
        let input = world.u8();
        let output = world.u16();
        let base_bound = world.bound(base, &[input]);
        let middle_bound = world.bound(middle, &[input]);
        world.imp("base", 0, input, Some((base, &[])), &[], std::vec![]);
        world.imp("middle", 0, input, Some((middle, &[])), &[], std::vec![base_bound]);
        world.imp("project", 0, input, Some((project, &[])), &[("Out", output)], std::vec![middle_bound]);
        world.finish();

        let mut cx = InferCtx::new_in(blaze_own::testing::heap().alloc());
        let mut reads = Reads::new_in(&world, cx.alloc);
        let ty = cx.mk(TyView::Uint(UintTy::U8))?;
        let args = cx.mk_list(&[ty])?;
        let name = Name::of("Out");
        let key = (cx.env(&mut reads)?, project, name, args);
        cx.solver.set_recursion_limit(1);
        assert_eq!(cx.normalize(project, args, name, &mut reads)?, None);
        assert_eq!(cx.norm_memo.get(&key), None);

        cx.solver.set_recursion_limit(64);
        let expected = Some(Normalized::Certain(cx.mk(TyView::Uint(UintTy::U16))?));
        assert_eq!(cx.normalize(project, args, name, &mut reads)?, expected);
        assert_eq!(cx.norm_memo.get(&key), Some(&expected));
        Ok(())
    }
}
