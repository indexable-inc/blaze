//! The engine (solve.md (a), (b)): goals evaluated on one explicit stack of frames, the
//! reference's `EvalCtxt` (rustc_next_trait_solver solve/eval_ctxt/mod.rs) and search graph
//! (rustc_type_ir search_graph/mod.rs) as one loop with no recursion on a goal's depth.
//!
//! A frame proves one canonical goal. It instantiates its input with fresh variables
//! (`instantiate_canonical`), enters a binder with placeholders (`enter_forall`), runs its goal
//! kind's assembly (staged: goals it adds are evaluated at the frame's level), then each
//! candidate in a probe (a snapshot rolled back after): the rule's stages, the nested goals
//! (`try_evaluate_added_goals`, at most `FIXPOINT_STEP_LIMIT` rounds), the response
//! (`evaluate_added_goals_and_make_canonical_response`). Trait goals assemble their impls and
//! objects after the first candidates are evaluated. The goal kind's merge picks the answer;
//! the search graph decides whether it is final (a cycle head reruns until its result is a
//! fixpoint), cached globally, or provisional on the heads it depends on.
//!
//! Evaluating a nested goal canonicalizes it and looks it up: on the stack (a cycle: the head's
//! provisional result, or the initial one for the path's kind), in the provisional cache, in
//! the global cache; else a frame is pushed. A fact the world does not have yet is pulled: the
//! step that met it is rolled back (its bindings, rows and frame state: [`Solver::pull`]), the
//! [`FactSource`] fills it, and the step runs again in the same frame. Only a source that cannot
//! fill ([`crate::facts::Stopping`]) stops the whole evaluation (`Stop::Need`): then every
//! snapshot is rolled back and the caller fills the fact and asks the root again.

use core::sync::atomic::{AtomicU64, Ordering};

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::cap::{Arc, Vec as CapVec};
use blaze_own::{Alloc, DropWith, Vec, replace_linear, swap_linear, take_option};

use crate::DbspSolveStats;
use crate::assembly::{AStep, Added, Cand, Clause, Cx, Done, EnvId, Goal, Langs, Merger, Rule as CandRule, Source, Step, Via};
use crate::canon::{self, Canon, Decode, RespGoal, RespId, Responses};
use crate::congruence::{CanonTyId, CongruenceError, CongruencePlant, CongruenceTable};
use crate::error::{Limit, Malformed, SolveError, Stop};
use crate::facts::{Ask, Facts, ImplFlags, ImplPolarity, Question, Read, Source as FactSource, Stopping, TraitFlags};
use crate::fold::{self, Scratch};
use crate::guarded::{Guarded, guard};
use crate::readlog::{ReadLog, SegLog};
use crate::search::{Ans, FIXPOINT_STEP_LIMIT, Heads, Inputs, MAX_DEPTH, PathKind, Prov};
use crate::share::{self, Audit, GoalHit, GoalKey, NewGoal, Refuse, ShareError, ShareOpts, ShareRefused, SharedAns, SharedGoal, Taken};
use crate::term::{
    AliasKind, Certainty, Constness, Def, Flags, GoalSource, Lang, List, MarkerTrait, Polarity, Pred, Ty, TyKind,
    TypingMode, ValTy, VarKind,
};
use crate::trait_goals;
use crate::tys::Tys;
use crate::witness::{self, Answered, Choice, Derivations, Emit, Fate, NoDerivation, Refusal, Trace, TraceAsk, TracedRoot};
use crate::why_maybe::{Bail, Cause, LimitHit, MaybeLog, Shallow, Verdict, WhyMaybe};
use crate::why_no::{Failed, NoLog, Reach, Reached, WhyNo};

/// A root goal's answer, its response applied to the caller's variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    No,
    Yes,
    Maybe(Certainty),
}

/// A canonical term ID issued by one solver for its current fact epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CanonicalTermId {
    id: CanonTyId,
    generation: u64,
}

#[derive(Clone, Copy)]
struct ProjectionProof {
    reads_lo: usize,
    reads_hi: usize,
    depth: u32,
}

/// Rules handled directly by this evaluator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// Outlives constraints are checked by blaze-borrow.
    Outlives,
    /// `compute_subtype_goal`, `compute_coerce_goal`: two unresolved type variables are
    /// ambiguous; else the sides are related (subtyping is equality without regions).
    Relate,
    /// `compute_const_evaluatable_goal`: an unresolved const is ambiguous; a value holds.
    ConstEvaluatable,
    /// `compute_dyn_compatible_goal`.
    DynCompatible,
    /// Check the type carried by a const argument.
    ConstArgHasType,
    /// A sufficiently strong host-effect assumption at `Cand::n`.
    HostEffectEnv,
    /// A positive, unscoped const impl.
    HostEffectImpl,
    /// Error recovery or an unresolved receiver.
    HostEffectPassthrough,
    /// `where const { COND }` (`Pred::ConstHolds`): see [`const_holds`].
    ConstHolds,
    /// `for<F in fields(container)> F: Trait<args...>` matched against a param-env assumption
    /// at index `Cand::n`.
    ForFieldsEnv,
    /// `for<F in fields(container)> F: Trait<args...>` proved structurally over the fields of
    /// `Cand::a` (normalized container).
    ForFieldsStructural,
    /// Two terms equal (an equation goal of the tests and of coherence).
    Eq,
}

/// The recursion limit (the reference's default `recursion_limit` of 128).
pub const RECURSION_LIMIT: u32 = 128;

/// The most clauses an elaborated param env holds (rule 18).
pub const MAX_ENV: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Start,
    Assemble(u8),
    NextCand,
    Step(u8),
    Nested,
    Merge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum After {
    Assemble(u8),
    Step(u8),
    Make(Certainty),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Trait,
    Alias,
    WellFormed,
    ForFields,
    HostEffect,
    Other(Rule),
}

fn kind_of(p: Pred) -> Kind {
    match p {
        Pred::Trait { .. } => Kind::Trait,
        Pred::Projection { .. } | Pred::NormalizesTo { .. } => Kind::Alias,
        Pred::WellFormed(_) => Kind::WellFormed,
        Pred::ForFields { .. } => Kind::ForFields,
        Pred::HostEffect { .. } => Kind::HostEffect,
        Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. } => Kind::Other(Rule::Outlives),
        Pred::Subtype { .. } | Pred::Coerce { .. } => Kind::Other(Rule::Relate),
        Pred::ConstEvaluatable(_) => Kind::Other(Rule::ConstEvaluatable),
        Pred::DynCompatible(_) => Kind::Other(Rule::DynCompatible),
        Pred::ConstArgHasType { .. } => Kind::Other(Rule::ConstArgHasType),
        Pred::ConstHolds { .. } => Kind::Other(Rule::ConstHolds),
        Pred::Eq { .. } => Kind::Other(Rule::Eq),
    }
}

/// A nested goal waiting in a frame or a probe.
#[derive(Clone, Copy, Debug)]
struct Pending {
    pred: Pred,
    bound: u32,
    source: GoalSource,
    via_only: bool,
    done: bool,
    /// What the goal is of the goal its rule ran for (why_no.rs).
    reach: Reach,
}

#[derive(Clone, Copy, Debug)]
struct Nested {
    lo: u32,
    i: u32,
    round: u32,
    changed: bool,
    cert: Certainty,
}

/// A stack entry: one goal being proven (`StackEntry` of the search graph with its
/// `EvalCtxt`).
#[derive(Clone, Copy, Debug)]
struct Frame {
    input: u32,
    mode: TypingMode,
    goal: Goal,
    kind: Kind,
    vars_lo: u32,
    vars: u32,
    /// Largest universe visible before opening this goal's binder.
    input_universe: u32,
    /// The path kind of a step from this goal to a nested one (`step_kind_for_source`).
    to_nested: PathKind,
    from_parent: PathKind,
    phase: Phase,
    after: After,
    nested: Nested,
    tstate: trait_goals::State,
    impls_done: bool,
    cands_lo: u32,
    cand_at: u32,
    cand: Cand,
    dones_lo: u32,
    goals_lo: u32,
    fgoals_hi: u32,
    probe_lo: u32,
    via: Via,
    /// Where the current nested goal's original values start.
    call_orig_lo: u32,
    // The search graph.
    depth: u32,
    required_depth: u32,
    heads: Heads,
    used: u8,
    provisional: Option<Ans>,
    iterations: u32,
    scc_changed: bool,
    overflow: bool,
    big: bool,
    reads_lo: u32,
    nested_lo: u32,
    scratch_mark: (u32, u32),
}

enum Got {
    Now(Ans),
    Pushed,
}

/// What a root's look into the request's table gave (`Solver::share_root`).
enum Shared<'a> {
    /// The answer, taken: the root is done.
    Hit(Ans),
    /// A hit the audit solves again (share.rs `ShareOpts::audit`).
    Audit(Audit<'a>),
    Miss,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EnvShare {
    Local,
    Generic,
    Ground,
}

/// The solver: its tables live as long as the allocator, across goals (the global cache, the
/// interned inputs and envs). A solver serves one term arena. `E` is the derivation sink
/// (witness.rs, rule 78): `NoDerivation` by default.
pub struct Solver<'a, E = NoDerivation> {
    /// The choice each framed `Yes` goal's merge made (witness.rs).
    emit: E,
    alloc: Alloc<'a>,
    pub(crate) inputs: Inputs<'a>,
    pub(crate) resps: Responses<'a>,
    env_clauses: CapVec<Clause>,
    env_rows: CapVec<(u32, u32)>,
    env_properties: CapVec<(u32, EnvShare)>,
    env_map: Map<u64, u32, FixedState, Alloc<'a>>,
    env_next: CapVec<u32>,
    env_words: CapVec<u32>,
    env_word_rows: CapVec<(u32, u32)>,
    canon: Canon<'a>,
    decode: Decode<'a>,
    scratch: Scratch<'a>,
    words: CapVec<u32>,
    tmp: CapVec<u32>,
    frames: CapVec<Frame>,
    cands: CapVec<Cand>,
    /// Reusable scratch buffer for `assemble` and `next_cand` so candidate assembly does not
    /// allocate a fresh `Vec<Cand>` in the body's bump frame on every frame.
    cands_buf: CapVec<Cand>,
    dones: CapVec<Done>,
    merge_dones: CapVec<Done>,
    goals: CapVec<Pending>,
    origs: CapVec<Ty>,
    /// Every frame's read list, a set per frame (readlog.rs).
    reads: ReadLog<'a>,
    /// Every frame's nested goals (input ids), a set per frame.
    nested_ids: SegLog<'a>,
    added: CapVec<Added>,
    deferred: Vec<(Ty, Ty), Alloc<'a>>,
    resp_goals: CapVec<RespGoal>,
    langs: Langs,
    universe: u32,
    limit: u32,
    /// The ground fast path's reads, by (term, marker trait) (solve.md (c)).
    marker_reads: Map<(u32, u8), (usize, usize, bool), FixedState, Alloc<'a>>,
    marker_pool: CapVec<u32>,
    /// A measurement, off unless asked for ([`Solver::keep_root_keys`]): a 64-bit digest of
    /// each ground root goal's canonical input with its environment's canonical words in place
    /// of the env id, so goals of different bodies (different solvers) compare.
    root_keys: Option<CapVec<u64>>,
    /// A measurement, off unless asked for ([`Solver::trace_on`]): every candidate, merge and
    /// root evaluation of the goals of one trait (witness.rs, "the trait-goal trace").
    trace: Option<Trace<'a>>,
    /// The rows of the one [`Solver::why_no`] running, `None` otherwise (why_no.rs): on
    /// demand for one goal reported unmet, never a mode.
    why: NoLog<'a>,
    /// Whether [`Solver::why_no`] or [`Solver::why_maybe`] is running: every goal is framed.
    why_on: bool,
    /// The rows of the one [`Solver::why_maybe`] running (why_maybe.rs), empty otherwise.
    maybe: MaybeLog<'a>,
    /// Whether [`Solver::why_maybe`] is running: every hook of its rows tests this one flag.
    maybe_on: bool,
    /// The plain-goal memo: a goal whose shallow-resolved top-level terms hold no bindable
    /// inference variable — or a ground `Projection`/`NormalizesTo` whose term is a single fresh
    /// unconstrained inference variable — keyed by its resolved handles (mode, env id, bound
    /// count, resolved predicate), to its interned canonical input. Such a goal's canonical
    /// words are a function of those handles alone (`goal_input` reads `tys` only to resolve
    /// variables), so a hit skips the canonical walk and restores `canon.orig` directly; at
    /// most [`MAX_PLAIN`] entries.
    plain: Map<PlainKey, u32, FixedState, Alloc<'a>>,
    /// Whether the root being solved shares its goals (its source hands a table:
    /// `facts::Source::goals`): `finish` then keeps each final goal in `share_new`.
    sharing: bool,
    /// The final goals of the root being solved, put when it ends (share.rs `NewGoal`).
    share_new: CapVec<NewGoal>,
    /// Refused final-goal counts buffered during the current root (flushed in `share_after`),
    /// avoiding pushing refused entries into `share_new`: `[Vars, Local, ConstHolds, Overflow, Scope, Full]`.
    share_refused_pending: [u64; 6],
    /// The shared goals this solver took, in order (share.rs `GoalHit`): the one read each.
    share_hits: CapVec<GoalHit>,
    /// Scratch of the sharing: a key's words, an entry copied out, read ids, reads, a walk.
    share_key: CapVec<u32>,
    share_got: Taken,
    share_ids: CapVec<u32>,
    share_work: fold::VisitDag<'a>,
    /// Per-body memo of facts already verified and replayed under [`share::ReplayMode::SameScope`]
    /// (capped at [`MAX_PLAIN`], rule 18): maps `Question -> (digest, Option<read_id>)` so
    /// repeated shared-goal hits verify and collect interned read ids in O(1) without calling
    /// `Ask::replay`, `Source::fill`, or `ReadLog::intern` again.
    share_verified: Map<Question, (u64, Option<u32>), FixedState, Alloc<'a>>,
    congruence: CongruenceTable,
    congruence_generation: u64,
    congruence_inputs: Map<u32, CanonTyId, FixedState, Alloc<'a>>,
    congruence_keys: Map<CanonTyId, u32, FixedState, Alloc<'a>>,
    congruence_reads: CapVec<Read>,
    congruence_proofs: CapVec<ProjectionProof>,
    /// Classes already assigned a concrete output by a projection proof.
    projection_outputs: Set<CanonTyId, FixedState, Alloc<'a>>,
    congruence_plant: CongruencePlant,
    dbsp_epoch: Option<Guarded<'a, Arc<AtomicU64>>>,
    dbsp_revision: Option<u64>,
    dbsp_active: bool,
    dbsp_stats: DbspSolveStats,
    /// The step count ([`Solver::steps_now`]) when the root being solved started.
    steps_at: u64,
    returned_goals: u64,
}

/// Proof witness constructed solely by [`Solver::marker_of`] that a marker-trait goal is global,
/// ground, in `TypingMode::Analysis`, and carries an empty `ParamEnv` (so `tys.markers(ty)` is
/// independent of ambient where-clauses).
#[derive(Clone, Copy)]
struct EmptyEnvMarker {
    ty: Ty,
    marker: MarkerTrait,
}

/// The most solver steps (frames, reruns, candidates and returned obligations) one root goal may
/// take (rule 18): a count, so a goal stops at the same step whoever asks it, never a time.
/// The depth limit and the fixpoint's rerun limit give their goals an overflow ANSWER (a
/// result like any other, shared as one); this cap is a typed failure naming the root goal
/// (`SolveError::Steps`), for a search wide rather than deep (one typo made rustc's solver run
/// for hours).
pub const MAX_STEPS: u64 = 1 << 22;

/// The plain-goal memo's cap (rule 18): past it goals are canonicalized each time.
pub const MAX_PLAIN: usize = 1 << 16;

/// What the solver did, counted: plain integers, bumped on the paths they name and read by the
/// caller after a body ([`Solver::stats`]). They live in the scratch (`fold::Scratch::stats`),
/// the one table every rule and walk is handed, so a walk deep in a rule counts without a
/// second channel.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Root goals asked ([`Solver::evaluate`] calls).
    pub evaluations: u64,
    /// Distinct canonical goals the solver has interned (frames pushed for each, cache hits
    /// after): filled by [`Solver::stats`].
    pub distinct_goals: u64,
    /// Goals proven by a frame (each a stack entry that assembled and ran candidates).
    pub frames: u64,
    /// Goals answered from the task cache.
    pub cache_hits: u64,
    pub fast_path: u64,
    pub candidates: u64,
    pub reruns: u64,
    /// Impl candidates assembled, after the fingerprint prefilter (prefilter.rs): each is one
    /// impl header imported with fresh arguments (`trait_goals::step_impl`).
    pub impl_candidates: u64,
    /// Term nodes made in the arena by importing a portable answer (`fold::import_at`).
    pub terms_imported: u64,
    /// ADT fields instantiated for a structural goal (`builtin::adt_fields`).
    pub adt_fields: u64,
    /// Read lists sorted, and the reads those sorts held (none since the read log, readlog.rs:
    /// kept so the fixtures say so).
    pub read_sorts: u64,
    pub reads_sorted: u64,
    /// Read ids a finished frame's list folded into its parent's (`SegLog::close`): the read
    /// log's work per frame, where the sort was.
    pub reads_folded: u64,
    /// Auto-trait summaries made, one per (ADT, trait) (auto_summary.rs), and the fields their
    /// walks read.
    pub auto_summaries: u64,
    pub summary_fields: u64,
    /// Impl headers imported whose arguments then failed to relate with the goal's
    /// (`trait_goals::step_impl`): the imports a deeper reject would have saved.
    pub impl_header_mismatch: u64,
    /// Impl candidates refused by the header pre-match before any import
    /// (prefilter.rs `header_may_match`).
    pub impl_prematch_rejected: u64,
    /// Negative impls refused for a positive goal whose header names the goal's type, counted
    /// only under [`Solver::why_no`] (`trait_goals::step_impl`).
    pub impl_polarity_refused: u64,
    /// Goals written in canonical form (`canon::goal_input`: each root and each nested goal
    /// started), and the words written.
    pub canonicalized: u64,
    pub canon_words: u64,
    /// Goals whose input was found by their plain key, not written in canonical form
    /// ([`Solver::plain_key`]).
    pub canon_skipped: u64,
    /// Canonical inputs decoded into the arena (`canon::instantiate_input`, one per frame).
    pub decoded: u64,
    /// Root goals that reached the search with no inference variable, no parameter and no
    /// placeholder (counted only while root keys are kept: [`Solver::keep_root_keys`]).
    pub ground_roots: u64,
    /// Root evaluations stopped by a fact not yet filled (`Stop::Need`: the caller fills it and
    /// asks the root again), and the frames on the stack each such stop (or any other) threw
    /// away unfinished.
    pub need_stops: u64,
    pub frames_abandoned: u64,
    /// Facts the source filled inside an evaluation ([`Solver::pull`]): each ran one step of
    /// one frame again, where a need stop ran the whole root again.
    pub pulls: u64,
    /// Frames finished with a provisional answer (inside a cycle, not in the global cache).
    pub provisional: u64,
    /// THE SHARED GOALS (share.rs): root goals answered from the request's table; entries this
    /// solver put there; puts of a goal already there; hits the audit solved again.
    pub shared_hits: u64,
    pub shared_puts: u64,
    pub shared_present: u64,
    pub shared_audited: u64,
    /// Goals not shared, in all and by reason (share.rs `Refuse`).
    pub shared_refused: u64,
    pub shared_refused_vars: u64,
    pub shared_refused_local: u64,
    pub shared_refused_const_holds: u64,
    pub shared_refused_overflow: u64,
    pub shared_refused_scope: u64,
    pub shared_refused_full: u64,
}

impl Stats {
    /// A new counter must participate in both operations to construct the result.
    fn zip(&self, other: &Stats, combine: impl Fn(u64, u64) -> u64) -> Stats {
        Stats {
            evaluations: combine(self.evaluations, other.evaluations),
            distinct_goals: combine(self.distinct_goals, other.distinct_goals),
            frames: combine(self.frames, other.frames),
            cache_hits: combine(self.cache_hits, other.cache_hits),
            fast_path: combine(self.fast_path, other.fast_path),
            candidates: combine(self.candidates, other.candidates),
            reruns: combine(self.reruns, other.reruns),
            impl_candidates: combine(self.impl_candidates, other.impl_candidates),
            terms_imported: combine(self.terms_imported, other.terms_imported),
            adt_fields: combine(self.adt_fields, other.adt_fields),
            read_sorts: combine(self.read_sorts, other.read_sorts),
            reads_sorted: combine(self.reads_sorted, other.reads_sorted),
            reads_folded: combine(self.reads_folded, other.reads_folded),
            auto_summaries: combine(self.auto_summaries, other.auto_summaries),
            summary_fields: combine(self.summary_fields, other.summary_fields),
            impl_header_mismatch: combine(self.impl_header_mismatch, other.impl_header_mismatch),
            impl_prematch_rejected: combine(self.impl_prematch_rejected, other.impl_prematch_rejected),
            impl_polarity_refused: combine(self.impl_polarity_refused, other.impl_polarity_refused),
            canonicalized: combine(self.canonicalized, other.canonicalized),
            canon_words: combine(self.canon_words, other.canon_words),
            canon_skipped: combine(self.canon_skipped, other.canon_skipped),
            decoded: combine(self.decoded, other.decoded),
            ground_roots: combine(self.ground_roots, other.ground_roots),
            need_stops: combine(self.need_stops, other.need_stops),
            frames_abandoned: combine(self.frames_abandoned, other.frames_abandoned),
            pulls: combine(self.pulls, other.pulls),
            provisional: combine(self.provisional, other.provisional),
            shared_hits: combine(self.shared_hits, other.shared_hits),
            shared_puts: combine(self.shared_puts, other.shared_puts),
            shared_present: combine(self.shared_present, other.shared_present),
            shared_audited: combine(self.shared_audited, other.shared_audited),
            shared_refused: combine(self.shared_refused, other.shared_refused),
            shared_refused_vars: combine(self.shared_refused_vars, other.shared_refused_vars),
            shared_refused_local: combine(self.shared_refused_local, other.shared_refused_local),
            shared_refused_const_holds: combine(self.shared_refused_const_holds, other.shared_refused_const_holds),
            shared_refused_overflow: combine(self.shared_refused_overflow, other.shared_refused_overflow),
            shared_refused_scope: combine(self.shared_refused_scope, other.shared_refused_scope),
            shared_refused_full: combine(self.shared_refused_full, other.shared_refused_full),
        }
    }

    pub fn add(&mut self, other: &Stats) {
        *self = self.zip(other, u64::saturating_add);
    }

    /// Work between two readings.
    pub fn since(&self, earlier: &Stats) -> Stats {
        self.zip(earlier, u64::saturating_sub)
    }
}

/// Which of the solver's shortcuts are off. Each answers as the steps it shortcuts do; the
/// tests run with each off and compare (tests/cost.rs, rule 78).
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Off {
    /// The auto-trait summaries (auto_summary.rs): every structural step a goal of its own.
    pub summaries: bool,
    /// The impl header pre-match (prefilter.rs `header_may_match`): every surviving header
    /// imported and related.
    pub prematch: bool,
    /// The plain-goal memo ([`Solver::plain_key`]): every goal written in canonical form.
    pub memo: bool,
}

/// The most facts one step may pull before it is refused (rule 18): each fill answers a
/// question the step had not had answered, so a world never comes near it.
pub const MAX_PULLS: u32 = 1 << 16;

/// What one pulled step may change, taken before it runs ([`Solver::pull`]).
struct StepMark<S> {
    snap: S,
    frame: Frame,
    cands: usize,
    dones: usize,
    goals: usize,
    added: usize,
    deferred: usize,
    origs: usize,
    reads: usize,
    reads_lo: u32,
    universe: u32,
    resps: (u32, u32),
}

fn env_slice<'e>(clauses: &'e [Clause], rows: &[(u32, u32)], env: EnvId) -> &'e [Clause] {
    rows.get(crate::index(env.0))
        .and_then(|&(s, l)| clauses.get(crate::index(s)..)?.get(..crate::index(l)))
        .unwrap_or(&[])
}

/// The certainty of an overflow (`Certainty::overflow(false)`).
const OVERFLOW: Certainty = Certainty::Overflow;

#[cfg(test)]
fn coinductive_as_inductive() -> bool {
    crate::tests::plant::on(crate::tests::plant::Plant::CoinductiveAsInductive)
}

#[cfg(not(test))]
fn coinductive_as_inductive() -> bool {
    false
}

impl<E> Drop for Solver<'_, E> {
    fn drop(&mut self) {
        replace_linear(&mut self.env_clauses, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.env_rows, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.env_properties, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.env_next, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.env_words, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.env_word_rows, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.words, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.tmp, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.frames, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.cands, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.cands_buf, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.dones, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.merge_dones, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.resp_goals, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.goals, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.added, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.origs, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.marker_pool, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.share_hits, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.congruence, CongruenceTable::new()).drop_with(self.alloc);
        replace_linear(&mut self.congruence_reads, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.congruence_proofs, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.share_key, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.share_got, Taken::new()).drop_with(self.alloc);
        replace_linear(&mut self.share_ids, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.share_new, CapVec::new()).drop_with(self.alloc);
        take_option(&mut self.root_keys).drop_with(self.alloc);
    }
}

impl<'a> Solver<'a, NoDerivation> {
    pub fn new_in(alloc: Alloc<'a>) -> Solver<'a> {
        Solver::with_emit_in(alloc, NoDerivation)
    }
}

impl<'a> Solver<'a, Derivations<'a>> {
    /// The choice recorded for `goal` (witness.rs): the candidate the merge chose when the
    /// goal was framed and answered `Yes`. `None`: never framed in this solver (or not `Yes`).
    /// The goal is put in canonical form as the solver does, so a goal with an unconstrained
    /// variable (a `NormalizesTo`'s term) finds the frame the solver pushed for it.
    pub fn choice<T: Tys>(&mut self, tys: &T, mode: TypingMode, goal: Goal) -> Result<Option<Choice>, Stop> {
        let input = self.input_of(tys, mode, goal)?;
        self.canon.clear();
        Ok(self.emit.choice(input))
    }

    pub fn derivations(&self) -> &Derivations<'a> {
        &self.emit
    }
}

/// Key of the plain-goal memo (`Solver::plain`): a goal whose shallow-resolved top-level terms
/// hold no bindable inference variable. Storing shallow-resolved term handles for the common
/// predicate shapes avoids re-canonicalizing nested goals whose arguments are already-bound
/// inference variables or freshly interned argument lists.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct PlainKey {
    mode: TypingMode,
    env: EnvId,
    bound: u32,
    pred: PlainPred,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PlainPred {
    Trait1(Def, Polarity, Ty),
    Trait2(Def, Polarity, Ty, Ty),
    Trait3(Def, Polarity, Ty, Ty, Ty),
    WellFormed(Ty),
    NormalizesTo(Ty, Ty),
    /// Ground alias (no bindable infer vars) with a single fresh unconstrained infer var term.
    NormalizesToFresh(Ty, VarKind),
    Projection(Ty, Ty),
    /// Ground alias (no bindable infer vars) with a single fresh unconstrained infer var term.
    ProjectFresh(Ty, VarKind),
    Other(Pred),
}

fn plain_key<T: Tys>(tys: &T, mode: TypingMode, goal: Goal) -> Result<Option<(PlainKey, Option<Ty>)>, Stop> {
    let infer_flags = if T::REGIONS_BIND { Flags::HAS_INFER | Flags::HAS_RE_INFER } else { Flags::HAS_INFER };
    let resolve_plain = |t: Ty| -> Option<Ty> {
        let r = tys.shallow_resolve(t);
        (!tys.flags(r).has(infer_flags)).then_some(r)
    };
    let (pred, single_orig) = match goal.pred {
        Pred::Trait { trait_, args, polarity } if args.len == 1 => {
            let Some(a0) = resolve_plain(tys.list_get(args, 0)) else { return Ok(None) };
            (PlainPred::Trait1(trait_, polarity, a0), None)
        }
        Pred::Trait { trait_, args, polarity } if args.len == 2 => {
            let Some(a0) = resolve_plain(tys.list_get(args, 0)) else { return Ok(None) };
            let Some(a1) = resolve_plain(tys.list_get(args, 1)) else { return Ok(None) };
            (PlainPred::Trait2(trait_, polarity, a0, a1), None)
        }
        Pred::Trait { trait_, args, polarity } if args.len == 3 => {
            let Some(a0) = resolve_plain(tys.list_get(args, 0)) else { return Ok(None) };
            let Some(a1) = resolve_plain(tys.list_get(args, 1)) else { return Ok(None) };
            let Some(a2) = resolve_plain(tys.list_get(args, 2)) else { return Ok(None) };
            (PlainPred::Trait3(trait_, polarity, a0, a1, a2), None)
        }
        Pred::WellFormed(t) => {
            let Some(r) = resolve_plain(t) else { return Ok(None) };
            (PlainPred::WellFormed(r), None)
        }
        Pred::NormalizesTo { alias, term } => {
            let Some(a) = resolve_plain(alias) else { return Ok(None) };
            if let Some(t) = resolve_plain(term) {
                (PlainPred::NormalizesTo(a, t), None)
            } else {
                let r = tys.shallow_resolve(term);
                let TyKind::Infer(v) = tys.kind(r) else { return Ok(None) };
                if v.kind == VarKind::Region {
                    return Ok(None);
                }
                (PlainPred::NormalizesToFresh(a, v.kind), Some(r))
            }
        }
        Pred::Projection { alias, term } => {
            let Some(a) = resolve_plain(alias) else { return Ok(None) };
            if let Some(t) = resolve_plain(term) {
                (PlainPred::Projection(a, t), None)
            } else {
                let r = tys.shallow_resolve(term);
                let TyKind::Infer(v) = tys.kind(r) else { return Ok(None) };
                if v.kind == VarKind::Region {
                    return Ok(None);
                }
                (PlainPred::ProjectFresh(a, v.kind), Some(r))
            }
        }
        Pred::Trait { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
        | Pred::DynCompatible(_) | Pred::HostEffect { .. } | Pred::ConstHolds { .. }
        | Pred::ForFields { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => {
            let mut ok = true;
            pred_terms(tys, goal.pred, &mut |t| {
                if tys.flags(t).has(infer_flags) {
                    ok = false;
                }
                Ok(())
            })?;
            if !ok {
                return Ok(None);
            }
            (PlainPred::Other(goal.pred), None)
        }
    };
    Ok(Some((PlainKey { mode, env: goal.env, bound: goal.bound, pred }, single_orig)))
}

impl<'a, E: Emit> Solver<'a, E> {
    /// A solver recording into `emit`. A recording solver turns the auto-trait summaries off
    /// (every structural step is then a goal of its own, with its own choice) and skips the
    /// ground fast path and the request's shared goals (each would answer without a frame,
    /// so without a choice); each shortcut answers as the steps it shortcuts do (tests/cost.rs),
    /// so the answers are the same (crates/blaze-cert/src/emit_tests.rs
    /// `answers_equal_with_and_without_derivations`).
    pub fn with_emit_in(alloc: Alloc<'a>, emit: E) -> Solver<'a, E> {
        let mut s = Solver {
            emit,
            alloc,
            inputs: Inputs::new_in(alloc),
            resps: Responses::new_in(alloc),
            env_clauses: CapVec::new(),
            env_rows: CapVec::new(),
            env_properties: CapVec::new(),
            env_map: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            env_next: CapVec::new(),
            env_words: CapVec::new(),
            env_word_rows: CapVec::new(),
            canon: Canon::new_in(alloc),
            decode: Decode::new_in(alloc),
            scratch: Scratch::new_in(alloc),
            words: CapVec::new(),
            tmp: CapVec::new(),
            frames: CapVec::new(),
            cands: CapVec::new(),
            cands_buf: CapVec::new(),
            dones: CapVec::new(),
            merge_dones: CapVec::new(),
            goals: CapVec::new(),
            origs: CapVec::new(),
            reads: ReadLog::new_in(alloc),
            nested_ids: SegLog::new_in(alloc),
            added: CapVec::new(),
            deferred: Vec::new_in(alloc),
            resp_goals: CapVec::new(),
            langs: Langs::new(),
            universe: 0,
            limit: RECURSION_LIMIT,
            marker_reads: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            marker_pool: CapVec::new(),
            root_keys: None,
            trace: None,
            why: NoLog::new_in(alloc),
            why_on: false,
            maybe: MaybeLog::new_in(alloc),
            maybe_on: false,
            plain: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            sharing: false,
            share_new: CapVec::new(),
            share_refused_pending: [0; 6],
            share_hits: CapVec::new(),
            share_key: CapVec::new(),
            share_got: Taken::new(),
            share_ids: CapVec::new(),
            share_work: fold::VisitDag::new_in(alloc),
            share_verified: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            congruence: CongruenceTable::new(),
            congruence_generation: 0,
            congruence_inputs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            congruence_keys: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            congruence_reads: CapVec::new(),
            congruence_proofs: CapVec::new(),
            projection_outputs: Set::new(SetOpts { hasher: FixedState, alloc, capacity: None }),
            congruence_plant: CongruencePlant::None,
            dbsp_epoch: None,
            dbsp_revision: None,
            dbsp_active: false,
            dbsp_stats: DbspSolveStats::default(),
            steps_at: 0,
            returned_goals: 0,
        };
        if E::ON {
            s.scratch.off.summaries = true;
        }
        s
    }

    /// The shared goals this solver took so far, in order (share.rs `GoalHit`): the one read
    /// each hit names, for the body's result.
    pub fn goal_hits(&self) -> &[GoalHit] {
        &self.share_hits
    }

    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Turns shortcuts off: the tests' other strategy.
    #[cfg(test)]
    pub(crate) fn turn_off(&mut self, off: Off) {
        self.scratch.off = off;
    }

    /// Keeps a digest of each ground root goal from now on (a measurement: how many goals
    /// of one body another body asks too). Off by default: it hashes every root goal's words.
    pub fn keep_root_keys(&mut self) {
        if self.root_keys.is_none() {
            replace_linear(&mut self.root_keys, Some(CapVec::new())).drop_with(self.alloc);
        }
    }

    /// The digests kept since [`Solver::keep_root_keys`], one per ground root goal that
    /// reached the search, in order.
    pub fn root_keys(&self) -> &[u64] {
        self.root_keys.as_deref().unwrap_or(&[])
    }

    /// Traces the goals `ask` names from now on (witness.rs, "the trait-goal trace"): every
    /// candidate a frame for one of them runs, with what became of it, each merge, and each
    /// root evaluation. A measurement, off by default; asking again starts a new trace.
    pub fn trace_on(&mut self, ask: TraceAsk) {
        self.trace = Some(Trace::new_in(ask, self.alloc));
    }

    /// The trace kept since [`Solver::trace_on`], ending it; `None` when none was asked.
    pub fn take_trace(&mut self) -> Option<Trace<'a>> {
        self.trace.take()
    }

    /// What this solver did so far, counted ([`Stats`]).
    pub fn stats(&self) -> Stats {
        Stats { distinct_goals: crate::len64(self.inputs.len()), ..self.scratch.stats }
    }

    /// Incremental update and canonical cache counters.
    pub fn dbsp_stats(&self) -> DbspSolveStats {
        self.dbsp_stats
    }

    /// Intern a canonical term in the active congruence epoch.
    pub fn canonical_term_id(&mut self, words: &[u32]) -> Result<CanonicalTermId, CongruenceError> {
        self.refresh_congruence_epoch();
        if self.congruence_generation == u64::MAX {
            return Err(CongruenceError::Limit);
        }
        let alloc = self.alloc;
        let (id, _) = with alloc = alloc { self.congruence.intern_canon_term(words) }?;
        Ok(CanonicalTermId { id, generation: self.congruence_generation })
    }

    /// Resolve an ID issued in the active epoch to its current representative.
    /// A stale ID retains only its own identity, never a newer term's class.
    pub fn canonical_class_id(&self, term: CanonicalTermId) -> CanonicalTermId {
        if self.dbsp_revision != self.congruence_revision() || term.generation != self.congruence_generation {
            return term;
        }
        CanonicalTermId { id: self.congruence.class_id(term.id), generation: term.generation }
    }

    #[doc(hidden)]
    pub fn set_congruence_plant(&mut self, plant: CongruencePlant) {
        self.congruence_plant = plant;
    }

    fn reset_congruence(&mut self) {
        // MAX is terminal: no further public IDs can be issued.
        self.congruence_generation = self.congruence_generation.saturating_add(1);
        let alloc = self.alloc;
        with alloc = alloc { self.congruence.clear() }
        self.congruence_inputs.clear();
        self.congruence_keys.clear();
        self.congruence_reads.clear();
        self.congruence_proofs.clear();
        self.projection_outputs.clear();
    }

    fn congruence_revision(&self) -> Option<u64> {
        self.dbsp_epoch.as_ref().map(|epoch| epoch.0.load(Ordering::Relaxed))
    }

    fn refresh_congruence_epoch(&mut self) {
        let revision = self.congruence_revision();
        if self.dbsp_revision != revision {
            self.reset_congruence();
            self.dbsp_revision = revision;
        }
    }

    /// Sets the recursion limit (clamped to the stack's bound, `MAX_DEPTH`).
    pub fn set_recursion_limit(&mut self, n: u32) {
        let limit = n.clamp(1, MAX_DEPTH);
        if self.limit != limit {
            self.reset_congruence();
            // Marker proofs do not carry a required depth or overflow provenance.
            self.marker_reads.clear();
            self.marker_pool.clear();
            self.limit = limit;
        }
    }

    /// The clauses of `env`.
    pub fn env_clauses(&self, env: EnvId) -> &[Clause] {
        env_slice(&self.env_clauses, &self.env_rows, env)
    }

    /// Interns a param env: `clauses` and their supertraits, elaborated transitively
    /// (rustc_type_ir elaborate.rs, as the reference's param envs are), each once.
    pub fn env<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        facts: &F,
        clauses: &[Clause],
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<EnvId, Stop> {
        self.env_from(tys, &mut Stopping(facts), clauses, reads)
    }

    /// [`Solver::env`] over a source: a missing fact is filled and the elaboration (terms
    /// interned only, no bindings) runs again, its reads taken back first.
    pub fn env_from<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        clauses: &[Clause],
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<EnvId, Stop> {
        let mark = reads.len();
        for _ in 0..MAX_PULLS {
            match self.env_once(tys, src.facts(), clauses, reads) {
                Err(Stop::Need(q)) if S::PULLS => {
                    reads.truncate(mark);
                    if !src.fill(tys, q) {
                        return Err(Stop::Need(q));
                    }
                    self.scratch.stats.pulls += 1;
                }
                Ok(env) => return Ok(env),
                Err(stop) => return Err(stop),
            }
        }
        Err(Stop::Error(SolveError::Limit(Limit::Pulls)))
    }

    fn env_once<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        facts: &F,
        clauses: &[Clause],
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<EnvId, Stop> {
        let ask = Ask::new(facts);
        let init_cap = clauses.len().saturating_mul(2).min(MAX_ENV);
        let storage = self.alloc;
        let mut clauses_buf = with alloc = storage { guard(CapVec::try_with_capacity(init_cap).map_err(SolveError::Allocation)?, storage) };
        let all = &mut clauses_buf.0;
        let mut seen = with alloc = storage {
            guard(blaze_hash::cap::Set::<Clause>::try_with_capacity(init_cap).map_err(SolveError::Allocation)?, storage)
        };
        let mut enqueue = |tys: &T, all: &mut CapVec<Clause>, c: Clause| -> Result<(), Stop> {
            let inserted = with alloc = storage {
                seen.0.try_insert(c).map_err(|e| SolveError::Allocation(e.why))?
            };
            if !inserted {
                return Ok(());
            }
            if all.len() >= MAX_ENV {
                return Err(Stop::Error(SolveError::Limit(Limit::Table)));
            }
            // Store only immutable clauses. A resolving walk misses variables bound
            // in the current probe, whose bindings can later be rolled back.
            pred_terms(tys, c.pred, &mut |t| {
                let flags = tys.flags(t);
                if flags.has(Flags::HAS_INFER) || (T::REGIONS_BIND && flags.has(Flags::HAS_RE_INFER)) {
                    return Err(SolveError::Malformed(Malformed::Pred {
                        at: core::panic::Location::caller(),
                        goal: Some(bad_pred_of(tys, c.pred)),
                        asked_by: None,
                    }));
                }
                Ok(())
            })?;
            with alloc = storage { all.try_push(c).map_err(|e| SolveError::Allocation(e.why))?; }
            Ok(())
        };
        for &c in clauses {
            enqueue(tys, all, c)?;
        }
        let mut i = 0;
        while let Some(&c) = all.get(i) {
            i += 1;
            let Pred::Trait { trait_, args, polarity: Polarity::Positive } = c.pred else { continue };
            let def = ask.trait_def(reads, trait_)?;
            let v = crate::assembly::SmallTys::from_list(tys, args, self.alloc)?;
            for &sp in def.supertraits {
                let p = crate::assembly::import_pred(tys, &mut self.scratch, def.portable, sp, v.as_slice())?;
                enqueue(tys, all, Clause { pred: p, bound: c.bound })?;
            }
        }
        // The key: the clauses' canonical words (rule 21), in the given order.
        self.words.clear();
        let mut universe = 0u32;
        with alloc = storage {
            for c in all.iter() {
                self.words.try_push(c.bound).map_err(|e| SolveError::Allocation(e.why))?;
                self.canon.clear();
                self.canon.pred_into(&*tys, &mut self.words, c.pred)?;
                universe = universe.max(self.canon.max_universe);
            }
        }
        let h = crate::search::hash_words(&self.words);
        let mut at = self.env_map.get(&h).copied().unwrap_or(u32::MAX);
        while at != u32::MAX {
            if self.env_words_of(at)? == self.words.as_slice() {
                return Ok(EnvId(at));
            }
            at = *self.env_next.get(crate::index(at)).ok_or(SolveError::Malformed(Malformed::Canonical { at: 1 }))?;
        }
        // A body-local closure in an assumption makes even a ground goal local.
        // Classify the immutable environment once, not on every shared lookup.
        self.share_work.clear();
        let mut local = false;
        let mut generic = false;
        for c in all.iter() {
            generic |= c.bound != 0;
            pred_terms(tys, c.pred, &mut |t| {
                self.share_work.visit(tys, t, |kind| {
                    generic |= matches!(kind, TyKind::Param(_) | TyKind::ReParam(_) | TyKind::ConstParam(_)
                        | TyKind::Bound(..) | TyKind::ReBound(..) | TyKind::Infer(_));
                    local |= matches!(kind, TyKind::Placeholder(..) | TyKind::RePlaceholder(..)
                        | TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::Canonical(_) | TyKind::Error);
                    !local
                })
            })?;
            if local {
                break;
            }
        }
        let sharing = if local { EnvShare::Local } else if generic { EnvShare::Generic } else { EnvShare::Ground };
        // Check both pools before publishing any part of the new row.
        let id = crate::error::row(self.env_rows.len())?;
        let s = crate::error::row(self.env_clauses.len())?;
        let ws = crate::error::row(self.env_words.len())?;
        let end = crate::error::row(self.env_clauses.len().saturating_add(all.len()))?;
        let words_end = crate::error::row(self.env_words.len().saturating_add(self.words.len()))?;
        with alloc = self.alloc {
            self.env_map.try_reserve(1).map_err(SolveError::Allocation)?;
            self.env_rows.try_reserve(1).map_err(SolveError::Allocation)?;
            self.env_properties.try_reserve(1).map_err(SolveError::Allocation)?;
            self.env_words.try_reserve(self.words.len()).map_err(SolveError::Allocation)?;
            self.env_word_rows.try_reserve(1).map_err(SolveError::Allocation)?;
            self.env_next.try_reserve(1).map_err(SolveError::Allocation)?;
            self.env_clauses.try_extend_from_slice(all).map_err(SolveError::Allocation)?;
            self.env_rows.push((s, end - s));
            self.env_properties.push((universe, sharing));
            self.env_words.extend_from_slice(&self.words);
            self.env_word_rows.push((ws, words_end - ws));
            let prev = self.env_map.insert(h, id).unwrap_or(u32::MAX);
            self.env_next.push(prev);
        }
        Ok(EnvId(id))
    }

    fn env_words_of(&self, env: u32) -> Result<&[u32], SolveError> {
        // The empty environment can be keyed before the first evaluation interns it.
        if env == 0 && self.env_word_rows.is_empty() {
            return Ok(&[]);
        }
        self.env_word_rows.get(crate::index(env))
            .and_then(|&(s, l)| self.env_words.get(crate::index(s)..)?.get(..crate::index(l)))
            .ok_or(SolveError::Malformed(Malformed::Canonical { at: 1 }))
    }

    /// Evaluates `goal` and applies its response to the caller's variables
    /// (`evaluate_root_goal`). Every fact read is appended to `reads`.
    pub fn evaluate<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        facts: &F,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<Answer, Stop> {
        self.evaluate_from(tys, &mut Stopping(facts), mode, goal, reads)
    }

    /// [`Solver::evaluate`] over a source that may fill a missing fact where it is met
    /// ([`FactSource`]): `Stop::Need` only when the source does not fill it.
    pub fn evaluate_from<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<Answer, Stop> {
        self.evaluate_from_opt(tys, src, mode, goal, Some(reads), false)
    }

    /// Like [`Solver::evaluate_from`], without exporting the solver's read list into a caller
    /// `Vec<Read>` (used when the caller records reads through `src` and discards the exported
    /// log, avoiding growing an unused `Vec<Read>` in the body's bump frame).
    pub fn evaluate_from_quiet<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
    ) -> Result<Answer, Stop> {
        self.evaluate_from_opt(tys, src, mode, goal, None, false)
    }

    /// Evaluate normally, exporting the solver read log only for an undecided answer.
    /// The source still sees all fact reads, including cache replays.
    pub fn evaluate_from_with_stall_reads<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<Answer, Stop> {
        self.evaluate_from_opt(tys, src, mode, goal, Some(reads), true)
    }

    pub(crate) fn evaluate_dbsp<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
        epoch: &Arc<AtomicU64>,
        epoch_alloc: Alloc<'a>,
        stats: &mut DbspSolveStats,
    ) -> Result<Answer, Stop> {
        if self.dbsp_epoch.as_ref().map_or(true, |old| !Arc::ptr_eq(&old.0, epoch)) {
            self.dbsp_epoch = Some(guard(epoch.share(), epoch_alloc));
            self.dbsp_revision = None;
        }
        self.refresh_congruence_epoch();
        self.dbsp_stats.delta_impls_applied = stats.delta_impls_applied;
        self.dbsp_stats.invalidated_goals = stats.invalidated_goals;
        let hits = self.dbsp_stats.congruence_hits;
        // Local answers and marker proofs implicitly name one immutable fact snapshot.
        // The DBSP store keeps cross-evaluation answers with explicit read dependencies.
        self.inputs.discard_answers();
        self.resps.discard_cached();
        self.langs = Langs::new();
        let summaries_off = core::mem::replace(&mut self.scratch.off.summaries, true);
        self.dbsp_active = true;
        let result = self.evaluate_from(tys, src, mode, goal, reads);
        self.dbsp_active = false;
        self.scratch.off.summaries = summaries_off;
        self.inputs.discard_answers();
        self.resps.discard_cached();
        self.langs = Langs::new();
        self.marker_reads.clear();
        self.marker_pool.clear();
        self.share_verified.clear();
        stats.congruence_hits += self.dbsp_stats.congruence_hits - hits;
        result
    }

    fn evaluate_from_opt<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: Option<&mut Vec<Read, Alloc<'a>>>,
        stall_reads_only: bool,
    ) -> Result<Answer, Stop> {
        // The trace's root row (witness.rs): one test of `None` when off.
        let traced = match &self.trace {
            Some(t) => t.ask().matches(&*tys, goal.pred),
            None => None,
        };
        let Some(before) = traced else { return self.evaluate_once(tys, src, mode, goal, reads, stall_reads_only) };
        let at = self.scratch.stats;
        let r = self.evaluate_once(tys, src, mode, goal, reads, stall_reads_only);
        let now = self.scratch.stats;
        let how = if now.fast_path > at.fast_path {
            Answered::FastPath
        } else if now.frames > at.frames {
            Answered::Framed
        } else if now.shared_hits > at.shared_hits {
            Answered::Shared
        } else {
            Answered::Cached
        };
        let after = if let Pred::Trait { args, .. } = goal.pred {
            witness::kinds_of(&*tys, args)
        } else {
            before
        };
        let answer = r.as_ref().ok().copied();
        if let Some(t) = &mut self.trace {
            t.root(TracedRoot { before, after, answer, how });
        }
        r
    }

    /// Why `goal` has no solution (why_no.rs): evaluated again, framing every goal under it,
    /// and walked from the goal to the first goal under it that answers No by itself. Asked
    /// only for a goal the caller reports unmet, never as a mode; what the evaluation binds is
    /// rolled back (the caller's variables are as before). Every fact read is appended to
    /// `reads`, as for [`Solver::evaluate_from`]. A goal that holds gives [`Leaf::NotNo`] with
    /// the root alone.
    ///
    /// [`Leaf::NotNo`]: crate::why_no::Leaf::NotNo
    pub fn why_no<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<WhyNo<'a>, Stop> {
        let snap = tys.snapshot();
        let off = self.scratch.off;
        // Every ADT's fields a goal of their own (no summary), so a field is a step.
        self.scratch.off.summaries = true;
        self.scratch.why_no = true;
        self.why.clear();
        self.why_on = true;
        let r = self.evaluate_once(tys, src, mode, goal, Some(reads), false);
        self.why_on = false;
        self.scratch.why_no = false;
        self.scratch.off = off;
        self.rollback(tys, snap);
        let answer = r?;
        let root = self.input_of(&*tys, mode, goal)?;
        Ok(self.why.walk(root, answer != Answer::No, self.alloc))
    }

    /// Why `goal` is still ambiguous (why_maybe.rs): evaluated again as [`Solver::why_no`]
    /// evaluates (every goal under it framed), and walked from the goal to the first goal under
    /// it that is ambiguous by itself. Asked only for a goal the caller reports undecided,
    /// never as a mode; what the evaluation binds is rolled back. Every fact read is appended
    /// to `reads`. A goal that holds or fails gives [`Leaf::NotMaybe`] with the root alone.
    ///
    /// [`Leaf::NotMaybe`]: crate::why_maybe::Leaf::NotMaybe
    pub fn why_maybe<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<WhyMaybe<'a>, Stop> {
        let snap = tys.snapshot();
        let off = self.scratch.off;
        self.scratch.off.summaries = true;
        self.why.clear();
        self.maybe.clear();
        self.why_on = true;
        self.maybe_on = true;
        let r = self.evaluate_once(tys, src, mode, goal, Some(reads), false);
        self.why_on = false;
        self.maybe_on = false;
        self.scratch.off = off;
        self.rollback(tys, snap);
        let answer = r?;
        let root = self.input_of(&*tys, mode, goal)?;
        Ok(self.maybe.walk(root, matches!(answer, Answer::Maybe(_)), self.alloc))
    }

    /// `why_maybe`'s row of the frame at `top`, whose merge answered `ans` (`bail`: the
    /// candidates it could not choose between): the verdict, and the frame's candidate causes
    /// popped.
    fn maybe_merged(&mut self, top: usize, ans: Ans, bail: Option<Bail>) {
        let Some(&f) = self.frames.get(top) else { return };
        let verdict = match ans {
            Some(r) if self.resps.certainty(r) != Certainty::Yes => match bail {
                Some(b) => Verdict::Bail(b),
                None => {
                    // The candidate whose response the merge took: one not `Yes` and equal to
                    // the merged response (`with_via` aside), else the first not `Yes`.
                    let lo = crate::index(f.dones_lo);
                    let mut taken: Option<u32> = None;
                    let mut first: Option<u32> = None;
                    for (i, d) in self.dones.iter().enumerate().skip(lo) {
                        if self.resps.certainty(d.resp) == Certainty::Yes {
                            continue;
                        }
                        let Ok(at) = u32::try_from(i) else { break };
                        first = first.or(Some(at));
                        if taken.is_none() && self.resps.equal(d.resp, r) {
                            taken = Some(at);
                        }
                    }
                    match taken.or(first).and_then(|at| self.maybe.cause_of(at)) {
                        Some((cand, cause)) => Verdict::Cand { cand, cause },
                        None => Verdict::None,
                    }
                }
            },
            None | Some(_) => Verdict::None,
        };
        self.maybe.pop_cands(f.dones_lo);
        self.maybe.verdict(f.input, verdict);
    }

    /// Why the rule of the candidate of the frame at `top` answered with a shallow certainty
    /// other than `Yes` (why_maybe.rs `Shallow`), read from the frame's goal as the rule saw it:
    /// an opaque type with no hidden type under the auto-trait rule; a projection's alias, or
    /// any other goal's first term, holding an inference variable; a projection otherwise; else
    /// the rule's own.
    fn maybe_shallow<T: Tys>(&mut self, tys: &mut T, top: usize) -> Result<Shallow, Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if let (CandRule::Structural(crate::structural::Rule::Auto), Pred::Trait { args, .. }) = (f.cand.rule, f.goal.pred) {
            if args.len > 0 {
                let receiver = tys.shallow_resolve(tys.list_get(args, 0));
                if let TyKind::Alias(_, AliasKind::Opaque, opaque, _) = tys.kind(receiver) {
                    return Ok(Shallow::Hidden { opaque });
                }
            }
        }
        let mut terms = guard(CapVec::new(), self.alloc);
        pred_terms(&*tys, f.goal.pred, &mut |t| {
            with alloc = self.alloc { terms.0.push(t); }
            Ok(())
        })?;
        let alias = if let Pred::Projection { alias, .. } | Pred::NormalizesTo { alias, .. } = f.goal.pred {
            if let TyKind::Alias(_, _, d, _) = tys.kind(tys.shallow_resolve(alias)) {
                Some(d)
            } else {
                None
            }
        } else {
            None
        };
        // A projection's term is the variable the goal binds: only its alias is read.
        let read = if alias.is_some() { 1 } else { terms.0.len() };
        for (i, &t) in terms.0.iter().take(read).enumerate() {
            let t = fold::resolve(tys, &mut self.scratch, t)?;
            if tys.flags(t).has(Flags::HAS_INFER) {
                return Ok(Shallow::Unresolved { term: crate::error::row(i)? });
            }
        }
        Ok(match alias {
            Some(alias) => Shallow::Normalize { alias },
            None => Shallow::Rule,
        })
    }

    /// `why_maybe`'s cause of the candidate of the frame at `top`, whose nested goals settled
    /// with `c` after its rule's shallow certainty `shallow`: `None` when its response is
    /// `Yes`.
    fn maybe_cause<T: Tys>(&mut self, tys: &mut T, top: usize, shallow: Certainty, c: Certainty) -> Result<Option<Cause>, Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let note = self.maybe.note_of(top);
        if shallow != Certainty::Yes {
            return Ok(Some(Cause::Shallow(note.shallow)));
        }
        if c == Certainty::Yes || matches!(f.goal.pred, Pred::NormalizesTo { .. }) {
            return Ok(None);
        }
        if note.rounds {
            return Ok(Some(Cause::Rounds));
        }
        if c == Certainty::OverflowLimit {
            if let Some(hit) = note.limit {
                return Ok(Some(Cause::Limit(hit)));
            }
        }
        // The round compacted the pending goals to `nested.lo..`: the first is the one followed.
        let Some(g) = self.goals.get(crate::index(f.nested.lo)).copied() else { return Ok(Some(Cause::Unknown)) };
        let child = self.input_of(&*tys, f.mode, Goal { env: f.goal.env, pred: g.pred, bound: g.bound })?;
        let above = parent_self_kind(&*tys, f.goal.pred);
        let reached = Reached::of(Some(Choice::of(&f.cand)), g.source, g.reach, above);
        Ok(Some(Cause::Nested { child, reached }))
    }

    /// The goal of a step of a [`WhyNo`] (its canonical input), decoded into `tys`: a region or
    /// type the canonical form erased is a fresh variable (call it in a probe of the caller's
    /// and read the terms before rolling back). `None`: no such input in this solver.
    pub fn why_goal<T: Tys>(&mut self, tys: &mut T, input: u32) -> Result<Option<(TypingMode, Goal)>, Stop> {
        if crate::index(input) >= self.inputs.len() {
            return Ok(None);
        }
        let w = self.inputs.words_of(input);
        Ok(Some(canon::instantiate_input(tys, &mut self.decode, w)?))
    }

    fn evaluate_once<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        mode: TypingMode,
        goal: Goal,
        mut reads: Option<&mut Vec<Read, Alloc<'a>>>,
        stall_reads_only: bool,
    ) -> Result<Answer, Stop> {
        // A first bare goal may use zero for the empty environment. Intern it
        // before answering so a later nonempty environment cannot reuse its key.
        if goal.env == EnvId(0) && self.env_rows.is_empty() {
            self.env_once(tys, src.facts(), &[], &mut Vec::new_in(self.alloc))?;
        }
        if crate::index(goal.env.0) >= self.env_rows.len() {
            return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 1 })));
        }
        if !self.dbsp_active && self.dbsp_epoch.take().is_some() {
            self.refresh_congruence_epoch();
        }
        self.scratch.stats.evaluations += 1;
        // A recording solver frames every goal (`with_emit_in`), as `why_no` does.
        if !E::ON && !self.why_on && !self.dbsp_active {
            if let Some(a) = self.fast_path(tys, mode, goal, if stall_reads_only { None } else { reads.as_deref_mut() })? {
                self.scratch.stats.fast_path += 1;
                return Ok(a);
            }
        }
        let reads_lo = self.reads.seg.len();
        self.reads.lo = crate::error::row(reads_lo)?;
        let r = self.evaluate_root(tys, src, mode, goal);
        match r {
            Ok((ans, orig_lo)) => {
                // Only cache already-ground goals. Applying a response can bind
                // variables and must not change which key we publish.
                let marker = if self.dbsp_active || ans.is_some_and(|r| self.resps.certainty(r) != Certainty::Yes) {
                    None
                } else {
                    self.marker_of(tys, mode, goal)
                };
                // A definite identity response has no residual goals. Avoid
                // copying the full proof on the common stall-only fast path.
                if stall_reads_only && ans.map_or(true, |r| self.resps.is_identity(r) && self.resps.certainty(r) == Certainty::Yes) {
                    reads = None;
                }
                let mark = reads.as_ref().map(|out| out.len());
                let result = (|| -> Result<Answer, Stop> {
                    // Finish every fallible export before apply_root commits inference.
                    let count = self.reads.seg.from(reads_lo).len();
                    if marker.is_some() {
                        self.marker_reads.try_reserve(1).map_err(SolveError::Allocation)?;
                        with alloc = self.alloc {
                            self.marker_pool.try_reserve(count).map_err(SolveError::Allocation)?;
                        }
                    }
                    if let Some(out) = reads.as_deref_mut() {
                        out.try_reserve(count).map_err(SolveError::Allocation)?;
                        self.reads.export(reads_lo, out)?;
                    }
                    let answer = self.apply_root(tys, ans, orig_lo)?;
                    if let Some(key) = marker {
                        self.remember_marker(tys, key, answer, reads_lo);
                    }
                    Ok(answer)
                })();
                if result.is_err() || (stall_reads_only && !matches!(result, Ok(Answer::Maybe(_)))) {
                    if let (Some(out), Some(mark)) = (reads, mark) {
                        out.truncate(mark);
                    }
                }
                self.origs.truncate(crate::index(orig_lo));
                self.reads.seg.truncate(reads_lo);
                self.resps.truncate_scratch((0, 0));
                result
            }
            Err(e) => {
                self.reads.seg.truncate(reads_lo);
                self.origs.clear();
                self.resps.truncate_scratch((0, 0));
                Err(e)
            }
        }
    }

    /// The marker trait a goal asks about, if the fast path may answer it.
    ///
    /// Requires an empty `ParamEnv` (`self.env_clauses(goal.env).is_empty()`): any ambient
    /// where-clause (such as `u8: Gate` for `impl<T: Gate + Copy> Copy for W<T>`, or an
    /// associated-type projection) can flip a nested obligation of `t: trait_`, so reading or
    /// writing `tys.markers(t)` under a non-empty environment contaminates both empty-env and
    /// non-empty-env queries.
    fn marker_of<T: Tys>(&self, tys: &T, mode: TypingMode, goal: Goal) -> Option<EmptyEnvMarker> {
        if mode != TypingMode::Analysis || goal.bound != 0 {
            return None;
        }
        let Pred::Trait { trait_, args, polarity: Polarity::Positive } = goal.pred else { return None };
        if args.len != 1 {
            return None;
        }
        let lang = |l: Lang| self.langs.state.get(l.index()) == Some(&Some(Some(trait_)));
        let marker = if lang(Lang::Sized) {
            MarkerTrait::Sized
        } else if lang(Lang::Copy) {
            MarkerTrait::Copy
        } else if lang(Lang::Send) {
            MarkerTrait::Send
        } else if lang(Lang::Sync) {
            MarkerTrait::Sync
        } else {
            return None;
        };
        let ty = tys.shallow_resolve(tys.list_get(args, 0));
        if !tys.flags(ty).is_global_ground() {
            return None;
        }
        if !self.env_clauses(goal.env).is_empty() {
            return None;
        }
        Some(EmptyEnvMarker { ty, marker })
    }

    /// The ground fast path (solve.md (c)): a global ground type's answer for a marker trait,
    /// kept in its `markers` byte, with the reads it was valid by.
    fn fast_path<T: Tys>(
        &mut self, tys: &T, mode: TypingMode, goal: Goal, reads: Option<&mut Vec<Read, Alloc<'a>>>,
    ) -> Result<Option<Answer>, SolveError> {
        let Some(EmptyEnvMarker { ty, marker }) = self.marker_of(tys, mode, goal) else { return Ok(None) };
        let Some(holds) = tys.markers(ty).get(marker) else { return Ok(None) };
        let Some(&(s, l, proven)) = self.marker_reads.get(&(ty.0, marker.code())) else { return Ok(None) };
        // The arena byte can be overwritten by a different solver sharing the arena.
        if holds != proven {
            return Ok(None);
        }
        if let Some(reads) = reads {
            let bad = || SolveError::Malformed(crate::error::bad_pred());
            let ids = self.marker_pool.get(s..s.checked_add(l).ok_or_else(bad)?).ok_or_else(bad)?;
            let mark = reads.len();
            reads.try_reserve(ids.len()).map_err(SolveError::Allocation)?;
            for &id in ids {
                let Some(read) = self.reads.read(id) else {
                    reads.truncate(mark);
                    return Err(bad());
                };
                reads.push(read);
            }
        }
        Ok(Some(if holds { Answer::Yes } else { Answer::No }))
    }

    fn remember_marker<T: Tys>(&mut self, tys: &mut T, key: EmptyEnvMarker, answer: Answer, reads_lo: usize) {
        let holds = match answer {
            Answer::Yes => true,
            Answer::No => false,
            Answer::Maybe(_) => return,
        };
        let EmptyEnvMarker { ty, marker } = key;
        let s = self.marker_pool.len();
        let rs = self.reads.seg.from(reads_lo);
        with alloc = self.alloc { self.marker_pool.extend_from_slice(rs); }
        self.marker_reads.insert((ty.0, marker.code()), (s, rs.len(), holds));
        let k = tys.markers(ty).with(marker, holds);
        tys.set_markers(ty, k);
    }

    fn apply_root<T: Tys>(&mut self, tys: &mut T, ans: Ans, orig_lo: u32) -> Result<Answer, Stop> {
        let Some(r) = ans else { return Ok(Answer::No) };
        self.resp_goals.clear();
        let origs = self.origs.get(crate::index(orig_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let ok = with alloc = self.alloc {
            self.resps.apply(tys, &mut self.decode, &mut self.deferred, r, origs, &mut self.resp_goals)?
        };
        if !ok {
            return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 0 })));
        }
        let c = self.resps.certainty(r);
        Ok(if c == Certainty::Yes && self.resp_goals.is_empty() {
            Answer::Yes
        } else if c == Certainty::Yes {
            Answer::Maybe(Certainty::Ambiguous)
        } else {
            Answer::Maybe(c)
        })
    }

    /// The goal's interned canonical input; `canon.orig` holds its original values after. A
    /// goal with no inference variable — or a ground `Projection`/`NormalizesTo` whose term is
    /// a single fresh unconstrained inference variable — is found by its own identity in the
    /// plain memo when it was seen before (no canonical walk: `canon_skipped`); any other goal
    /// is canonicalized (`canonicalized`). `self.words` holds the canonical words only after a
    /// walk: read them back by `Inputs::words_of`.
    fn input_of<T: Tys>(&mut self, tys: &T, mode: TypingMode, goal: Goal) -> Result<u32, Stop> {
        let key = if !self.dbsp_active && !self.scratch.off.memo { plain_key(tys, mode, goal)? } else { None };
        if let Some((input, single_orig)) = key.and_then(|(k, orig)| self.plain.get(&k).map(|&i| (i, orig))) {
            self.canon.clear();
            if let Some(orig) = single_orig {
                self.canon.orig.try_push(orig).map_err(|e| SolveError::Allocation(e.why))?;
            }
            self.scratch.stats.canon_skipped += 1;
            return Ok(input);
        }
        with alloc = self.alloc { canon::goal_input(tys, &mut self.canon, &mut self.words, mode, goal)?; }
        self.scratch.stats.canonicalized += 1;
        self.scratch.stats.canon_words += crate::len64(self.words.len());
        let input = self.inputs.intern(&self.words)?;
        if let Some((k, single_orig)) = key {
            if self.canon.orig.len() == usize::from(single_orig.is_some()) && self.plain.len() < MAX_PLAIN {
                self.plain.try_reserve(1).map_err(SolveError::Allocation)?;
                let _previous: Option<_> = self.plain.insert(k, input);
            }
        }
        Ok(input)
    }

    /// Runs the root goal to its answer; the root's original values are left on `origs` from
    /// the returned index.
    fn evaluate_root<T: Tys, S: FactSource<T>>(&mut self, tys: &mut T, src: &mut S, mode: TypingMode, goal: Goal) -> Result<(Ans, u32), Stop> {
        let input = self.input_of(&*tys, mode, goal)?;
        if self.root_keys.is_some() && self.canon.orig.is_empty() {
            let mut ground = true;
            pred_terms(&*tys, goal.pred, &mut |t| {
                if !tys.flags(t).is_global_ground() {
                    ground = false;
                }
                Ok(())
            })?;
            if ground {
                self.scratch.stats.ground_roots += 1;
                let env = crate::search::hash_words(self.env_words_of(goal.env.0)?);
                let [mode_word, _, tail @ ..] = self.inputs.words_of(input) else {
                    return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 0 })));
                };
                let key = crate::search::hash_words(tail) ^ env.rotate_left(17) ^ u64::from(*mode_word);
                if let Some(keys) = &mut self.root_keys {
                    with alloc = self.alloc { keys.push(key); }
                }
            }
        }
        let orig_lo = crate::error::row(self.origs.len())?;
        with alloc = self.alloc { self.origs.try_extend_from_slice(&self.canon.orig).map_err(SolveError::Allocation)?; }
        // `why_no` frames the goal again, so each goal under it is seen (why_no.rs).
        if !self.why_on {
            if let Some(e) = self.inputs.lookup(input, self.limit, true) {
                self.scratch.stats.cache_hits += 1;
                let lo = self.reads.lo;
                self.reads.seg.extend(lo, self.inputs.reads_of(&e))?;
                return Ok((e.ans, orig_lo));
            }
        }
        // THE REQUEST'S SHARED GOALS (share.rs): a goal another body solved is one read here.
        let root_lo = crate::index(self.reads.lo);
        let mut audit: Option<Audit<'a>> = None;
        // A recording solver takes no shared answer (it has no choice behind it: witness.rs);
        // it still puts its own final goals (`share_after`) for the bodies that do.
        if !E::ON && !self.why_on {
            if let Some(opts) = src.goals().map(|g| g.opts()) {
                match self.share_root(tys, src, input, goal, opts) {
                    Ok(Shared::Hit(ans)) => return Ok((ans, orig_lo)),
                    Ok(Shared::Audit(a)) => audit = Some(a),
                    Ok(Shared::Miss) => {}
                    Err(e) => {
                        self.origs.truncate(crate::index(orig_lo));
                        return Err(e);
                    }
                }
            }
        }
        self.sharing = src.goals().is_some();
        self.share_new.clear();
        self.share_refused_pending = [0; 6];
        self.steps_at = self.steps_now();
        let mut snaps = with alloc = self.alloc { guard(CapVec::with_capacity(16), self.alloc) };
        let mut probes = with alloc = self.alloc { guard(CapVec::with_capacity(16), self.alloc) };
        let r = self.push_frame(tys, &mut snaps.0, &mut probes.0, input, mode, self.limit, PathKind::Inductive)
            .and_then(|()| self.drive(tys, src, &mut snaps.0, &mut probes.0));
        self.sharing = false;
        let r = match r {
            Ok(ans) => {
                let shared = self.share_after(&*tys, src, ans, root_lo, goal, audit);
                if shared.is_ok()
                    && self.dbsp_active
                    && !self.why_on
                    && matches!(goal.pred, Pred::Projection { .. } | Pred::NormalizesTo { .. })
                {
                    if let Some(entry) = self.inputs.lookup(input, self.limit, true) {
                        if !entry.overflow && entry.ans == ans {
                            self.learn_root_projection(src.facts(), input, ans, root_lo, entry.required_depth);
                        }
                    }
                }
                shared.map(|()| ans)
            }
            Err(e) => Err(e),
        };
        self.share_new.clear();
        self.share_refused_pending = [0; 6];
        match r {
            Ok(ans) => Ok((ans, orig_lo)),
            Err(e) => {
                // Unwind: the root's base snapshot undoes every frame's and probe's bindings.
                if let Some(&s) = snaps.0.first() {
                    self.rollback(tys, s);
                }
                if matches!(e, Stop::Need(_)) {
                    self.scratch.stats.need_stops += 1;
                }
                self.scratch.stats.frames_abandoned += crate::len64(self.frames.len());
                for f in self.frames.iter() {
                    if let Some(slot) = self.inputs.on_stack.get_mut(crate::index(f.input)) {
                        *slot = u32::MAX;
                    }
                }
                self.frames.clear();
                self.cands.clear();
                self.dones.clear();
                self.goals.clear();
                self.nested_ids.truncate(0);
                self.added.clear();
                self.deferred.clear();
                self.inputs.clear_provisional();
                self.inputs.clear_seeds();
                Err(e)
            }
        }
    }

    /// The solver's steps so far (the count [`MAX_STEPS`] bounds per root).
    fn steps_now(&self) -> u64 {
        let s = &self.scratch.stats;
        s.frames + s.reruns + s.candidates + self.returned_goals
    }

    fn check_steps<T: Tys>(&self, tys: &T) -> Result<(), Stop> {
        if self.steps_now().saturating_sub(self.steps_at) > MAX_STEPS {
            let goal = self.frames.first().map(|f| bad_pred_of(tys, f.goal.pred));
            let top = self.frames.last().map(|f| bad_pred_of(tys, f.goal.pred));
            let depth = u32::try_from(self.frames.len()).unwrap_or(u32::MAX);
            return Err(Stop::Error(SolveError::Steps { goal, top, depth, most: MAX_STEPS }));
        }
        Ok(())
    }

    /// Why a goal may not be shared, or `None` (share.rs, "WHAT IS SHARED"): `vars` is the
    /// number of canonical variables of its input. For a finished frame, `goal` is the
    /// instantiated input; the encoded response is checked separately.
    fn share_refusal<T: Tys>(&mut self, tys: &T, goal: Goal, vars: u32) -> Result<Option<Refuse>, SolveError> {
        let &(_, sharing) = self.env_properties.get(crate::index(goal.env.0))
            .ok_or(SolveError::Malformed(Malformed::Canonical { at: 1 }))?;
        if sharing == EnvShare::Local || (vars != 0 && sharing == EnvShare::Generic) {
            return Ok(Some(Refuse::Local));
        }
        let work = &mut self.share_work;
        work.clear();
        let mut local = false;
        if vars == 0 {
            pred_terms(tys, goal.pred, &mut |t| Self::share_visit(tys, work, t, &mut local))?;
        } else {
            let (1, Pred::Projection { alias, term }) = (vars, goal.pred) else {
                return Ok(Some(Refuse::Vars));
            };
            if goal.bound != 0 || !matches!(tys.kind(term), TyKind::Infer(v) if v.kind == VarKind::Ty) {
                return Ok(Some(Refuse::Vars));
            }
            Self::share_projection_term(tys, work, alias, &mut local)?;
        }
        Ok(if local { Some(Refuse::Local) } else { None })
    }

    fn share_projection_term<T: Tys>(tys: &T, work: &mut fold::VisitDag<'a>, t: Ty, local: &mut bool) -> Result<(), SolveError> {
        if *local {
            return Ok(());
        }
        work.visit(tys, t, |k| {
            // `visit` follows bindings, including variables inside an otherwise ground alias.
            *local |= matches!(k, TyKind::Infer(_) | TyKind::Canonical(_) | TyKind::Error
                | TyKind::Param(_) | TyKind::ConstParam(_) | TyKind::ReParam(_)
                | TyKind::Bound(..) | TyKind::ReBound(..) | TyKind::Placeholder(..)
                | TyKind::RePlaceholder(..) | TyKind::Closure(..) | TyKind::Coroutine(..));
            !*local
        })
    }

    fn share_visit<T: Tys>(tys: &T, work: &mut fold::VisitDag<'a>, t: Ty, local: &mut bool) -> Result<(), SolveError> {
        if *local {
            return Ok(());
        }
        if tys.flags(t).has(Flags::HAS_INFER | Flags::HAS_PLACEHOLDER | Flags::HAS_ERROR | Flags::HAS_CANONICAL) {
            *local = true;
            return Ok(());
        }
        work.visit(tys, t, |k| {
            *local |= matches!(k, TyKind::Closure(..) | TyKind::Coroutine(..));
            !*local
        })
    }

    /// Validate the stored canonical value, which can differ from the live candidate's
    /// bindings after merging responses. No returned goals or additional slots may escape.
    fn share_projection_response<T: Tys>(&mut self, tys: &mut T, ans: Ans) -> Result<bool, SolveError> {
        let Some(value) = ans.and_then(|id| self.resps.single_value(id)) else { return Ok(false) };
        let snap = tys.snapshot();
        self.decode.reset();
        let decoded = self.decode.run(tys, value);
        let result = match decoded {
            Ok(None) if self.decode.slots().is_empty() => match self.decode.take_ty() {
                Some(t) if !tys.flags(t).has(Flags::HAS_NON_RIGID_ALIAS) => {
                    let mut local = false;
                    self.share_work.clear();
                    Self::share_projection_term(tys, &mut self.share_work, t, &mut local).map(|()| !local)
                }
                Some(_) | None => Ok(false),
            },
            Ok(_) => Ok(false),
            Err(e) => Err(e),
        };
        self.decode.reset();
        self.rollback(tys, snap);
        result
    }

    fn count_refused(&mut self, why: Refuse) {
        let s = &mut self.scratch.stats;
        s.shared_refused += 1;
        match why {
            Refuse::Vars => s.shared_refused_vars += 1,
            Refuse::Local => s.shared_refused_local += 1,
            Refuse::ConstHolds => s.shared_refused_const_holds += 1,
            Refuse::Overflow => s.shared_refused_overflow += 1,
            Refuse::Scope => s.shared_refused_scope += 1,
            Refuse::Full => s.shared_refused_full += 1,
        }
    }

    /// The shared key's words of interned input `input` (share.rs, "THE KEY"): the code id,
    /// the recursion limit, the mode, the bound count, the environment's canonical words (its
    /// length first) in place of this solver's env id, then the predicate's words.
    fn key_words(&self, input: u32, out: &mut CapVec<u32>) -> Result<(), SolveError> {
        let w = self.inputs.words_of(input);
        let [mode, env, bound, pred @ ..] = w else {
            return Err(SolveError::Malformed(Malformed::Canonical { at: 0 }));
        };
        let env_words = self.env_words_of(*env)?;
        if env_words.len().saturating_add(pred.len()).saturating_add(5) > share::MOST_KEY_WORDS {
            return Err(SolveError::Limit(Limit::CanonicalSize));
        }
        out.clear();
        with alloc = self.alloc {
            out.push(share::SOLVER_CODE_ID);
            out.push(self.limit);
            out.push(*mode);
            out.push(*bound);
            out.push(crate::error::row(env_words.len())?);
            out.extend_from_slice(env_words);
            out.extend_from_slice(pred);
        }
        Ok(())
    }

    fn intern_goal_input(&mut self, input: u32) -> Option<CanonTyId> {
        if let Some(&id) = self.congruence_inputs.get(&input) {
            return Some(self.congruence.class_id(id));
        }
        let mut words = guard(replace_linear(&mut self.share_key, CapVec::new()), self.alloc);
        let alloc = self.alloc;
        let id = self.key_words(input, &mut words.0).ok().and_then(|()| {
            with alloc = alloc { self.congruence.intern_canon_goal_key(&words.0).ok().map(|(id, _)| id) }
        });
        swap_linear(&mut self.share_key, &mut words.0);
        if let Some(id) = id {
            let _previous: Option<_> = self.congruence_inputs.insert(input, id);
        }
        id
    }

    fn copy_reads(&self, ids: &[u32], out: &mut CapVec<Read>) -> Result<(), SolveError> {
        out.clear();
        with alloc = self.alloc {
            for &id in ids {
                out.push(self.reads.read(id).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?);
            }
        }
        Ok(())
    }

    fn learn_root_projection<F: Facts>(&mut self, facts: &F, input: u32, ans: Ans, root_lo: usize, depth: u32) {
        let Some(ans) = ans else { return };
        let mut key = guard(replace_linear(&mut self.share_key, CapVec::new()), self.alloc);
        let mut got = guard(replace_linear(&mut self.share_got, Taken::new()), self.alloc);
        // Never learn a projection from a partial list of premises.
        if self.key_words(input, &mut key.0).is_ok()
            && self.copy_reads(self.reads.seg.from(root_lo), &mut got.0.reads).is_ok()
        {
            got.0.words.clear();
            with alloc = self.alloc { got.0.words.extend_from_slice(self.resps.words_of(ans)); }
            self.learn_projection(facts, &key.0, self.resps.certainty(ans), &got.0.words, &got.0.reads, depth);
        }
        swap_linear(&mut self.share_key, &mut key.0);
        swap_linear(&mut self.share_got, &mut got.0);
    }

    fn learn_projection<F: Facts>(
        &mut self, facts: &F, key: &[u32], certainty: Certainty, response: &[u32], reads: &[Read], depth: u32,
    ) {
        // A projection under assumptions, another typing mode or a binder cannot justify a
        // global equality. Only replayable facts can support an equality used by shared goals.
        if certainty != Certainty::Yes
            || !matches!(key, [share::SOLVER_CODE_ID, _, 0, 0, 0, ..])
            || reads.is_empty()
            || reads.iter().any(|r| matches!(r.question,
                Question::ConstHolds(..) | Question::Opaque(_) | Question::OpaqueHidden(_)
                    | Question::Impls(_, crate::term::Shape::Closure(_) | crate::term::Shape::Coroutine(_))))
        {
            return;
        }
        let value = if Responses::identity_words(response) {
            None
        } else {
            let Some(value) = Responses::single_value_words(response) else { return };
            Some(value)
        };
        let storage = self.alloc;
        with alloc = storage {
            // One retry after clearing stale evidence. Re-intern both operands
            // because no node or label survives the reset.
            for _ in 0..2 {
                let Ok(proof) = u32::try_from(self.congruence_proofs.len()) else { return };
                let terms = match value {
                    Some(value) => self.congruence.intern_goal_projection_value(key, value),
                    None => self.congruence.intern_goal_projection(key),
                };
                let Ok(Some((alias, output))) = terms else { return };
                let equal = self.congruence.equiv(alias, output);
                if !equal && self.projection_outputs.contains(&self.congruence.class_id(alias)) {
                    // Never use an obsolete alias assignment to equate distinct outputs.
                    self.reset_congruence();
                    continue;
                }
                let mut premises = guard(CapVec::new(), storage);
                if self.congruence.explain_goal(key, &mut premises.0).is_err()
                    || value.is_some_and(|value| self.congruence.explain_term(value, &mut premises.0).is_err())
                {
                    return;
                }
                if equal && self.congruence.explain_equivalence(alias, output, &mut premises.0).is_err() {
                    return;
                }
                premises.0.sort_unstable();
                if premises.0.last().is_some_and(|&label| label >= proof) {
                    return;
                }
                // Each premise already owns the transitive reads supporting it.
                // Replaying every unrelated class here made N insertions quadratic.
                let mut previous = None;
                let stale = premises.0.iter().any(|&label| {
                    if previous == Some(label) {
                        return false;
                    }
                    previous = Some(label);
                    let Some(p) = self.congruence_proofs.get(crate::index(label)) else { return true };
                    let Some(reads) = self.congruence_reads.get(p.reads_lo..p.reads_hi) else { return true };
                    reads.iter()
                        .any(|r| Ask::new(facts).replay(r.question) != Ok(r.digest))
                });
                if stale {
                    self.reset_congruence();
                    continue;
                }
                if equal {
                    return;
                }
                let mark = self.congruence.checkpoint();
                let output_class = self.congruence.class_id(output);
                let mut depth = depth.saturating_add(1);
                if self.congruence.merge_proven(alias, output, self.congruence_plant, proof).is_ok() {
                    let start = self.congruence_reads.len();
                    self.congruence_reads.extend_from_slice(reads);
                    let mut previous = None;
                    for &label in premises.0.iter() {
                        if previous == Some(label) {
                            continue;
                        }
                        previous = Some(label);
                        let Some(&premise) = self.congruence_proofs.get(crate::index(label)) else {
                            self.reset_congruence();
                            return;
                        };
                        depth = depth.saturating_add(premise.depth);
                        for at in premise.reads_lo..premise.reads_hi {
                            let Some(&read) = self.congruence_reads.get(at) else {
                                self.reset_congruence();
                                return;
                            };
                            self.congruence_reads.push(read);
                        }
                    }
                    let Some(tail) = self.congruence_reads.get_mut(start..) else {
                        self.reset_congruence();
                        return;
                    };
                    tail.sort_unstable();
                    // Compact only this proof's reads. Earlier proofs keep their offsets.
                    let mut at = 0;
                    let mut unique = 0;
                    let mut last = None;
                    while let Some(&read) = tail.get(at) {
                        at += 1;
                        if last != Some(read) {
                            let Some(slot) = tail.get_mut(unique) else {
                                self.reset_congruence();
                                return;
                            };
                            *slot = read;
                            last = Some(read);
                            unique += 1;
                        }
                    }
                    let end = start + unique;
                    self.congruence_reads.truncate(end);
                    self.congruence_proofs.push(ProjectionProof { reads_lo: start, reads_hi: end, depth });
                    let mut conflict = false;
                    self.projection_outputs.insert(output_class);
                    for (winner, loser) in self.congruence.merged_classes_since(mark) {
                        if self.projection_outputs.remove(&loser) && !self.projection_outputs.insert(winner) {
                            conflict = true;
                        }
                        if let Some(input) = self.congruence_keys.remove(&loser) {
                            if !self.congruence_keys.contains_key(&winner) {
                                let _previous: Option<_> = self.congruence_keys.insert(winner, input);
                            }
                        }
                    }
                    if conflict {
                        self.reset_congruence();
                        continue;
                    }
                }
                return;
            }
        }
    }

    fn rewrite_answer(got: &Taken) -> bool {
        matches!(got.ans, Some((Certainty::Yes, _))) && !got.overflow && Responses::identity_words(&got.words)
    }

    /// The root goal `input` looked up in the request's table (share.rs). A hit's read list is
    /// checked against this body's facts first (`share_replay`, "THE SCOPE").
    fn share_root<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        input: u32,
        goal: Goal,
        opts: ShareOpts,
    ) -> Result<Shared<'a>, Stop> {
        let vars = crate::error::row(self.canon.orig.len())?;
        if self.share_refusal(&*tys, goal, vars)?.is_some() {
            // Counted once, where the goal would be put (`share_after`).
            return Ok(Shared::Miss);
        }
        let rewrite = self.dbsp_active
            && vars == 0
            && matches!(goal.pred, Pred::Trait { polarity: Polarity::Positive, .. })
            && !opts.audit
            && !opts.one_read_only
            && !opts.plant_hit_without_read;
        let projection = matches!(goal.pred, Pred::Projection { .. } | Pred::NormalizesTo { .. });
        let canonical = if rewrite { self.intern_goal_input(input) } else { None };
        let mut kw = guard(replace_linear(&mut self.share_key, CapVec::new()), self.alloc);
        let mut got = guard(replace_linear(&mut self.share_got, Taken::new()), self.alloc);
        let r = self.share_root_with(tys, src, input, opts, canonical, rewrite, projection, &mut kw.0, &mut got.0);
        swap_linear(&mut self.share_key, &mut kw.0);
        swap_linear(&mut self.share_got, &mut got.0);
        r
    }

    fn share_root_with<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        input: u32,
        opts: ShareOpts,
        canonical: Option<CanonTyId>,
        rewrite: bool,
        projection: bool,
        kw: &mut CapVec<u32>,
        got: &mut Taken,
    ) -> Result<Shared<'a>, Stop> {
        self.key_words(input, kw)?;
        let key = GoalKey { digest: share::key_digest(kw), words: kw };
        let mut digest = key.digest;
        got.clear();
        let Some(table) = src.goals() else { return Ok(Shared::Miss) };
        let exact = match table.get(key, &mut |g| with alloc = self.alloc { got.fill(g) }) {
            Ok(found) => found,
            Err(ShareRefused::Collision { digest }) => return Err(Stop::Error(SolveError::Share(ShareError::Collision { digest }))),
            Err(ShareRefused::Full { .. }) => false,
        };
        let rewritten = !exact;
        if rewritten {
            let Some(class) = canonical else { return Ok(Shared::Miss) };
            let Some(&representative) = self.congruence_keys.get(&class) else {
                return Ok(Shared::Miss);
            };
            if !rewrite
                || !matches!(key.words, [share::SOLVER_CODE_ID, _, 0, 0, 0, ..])
                || self.congruence_reads.is_empty()
                || representative == input
            {
                return Ok(Shared::Miss);
            }
            let mut words = guard(CapVec::new(), self.alloc);
            self.key_words(representative, &mut words.0)?;
            digest = share::key_digest(&words.0);
            let rep = GoalKey { digest, words: &words.0 };
            match table.get(rep, &mut |g| with alloc = self.alloc { got.fill(g) }) {
                Ok(true) => {}
                Ok(false) | Err(ShareRefused::Full { .. }) => return Ok(Shared::Miss),
                Err(ShareRefused::Collision { digest }) => return Err(Stop::Error(SolveError::Share(ShareError::Collision { digest }))),
            }
            // Read replay validates the fact scope. A rewritten proof must be a complete
            // ground success at the requested depth, with no bindings or deferred obligations.
            if !Self::rewrite_answer(got) {
                return Ok(Shared::Miss);
            }
            let storage = self.alloc;
            let mut proof = guard(CapVec::new(), storage);
            let explains = with alloc = storage {
                self.congruence.explain_goal(key.words, &mut proof.0) == Ok(class)
                    && self.congruence.explain_goal(rep.words, &mut proof.0) == Ok(class)
            };
            if !explains || proof.0.is_empty() {
                return Ok(Shared::Miss);
            }
            proof.0.sort_unstable();
            let mut previous = None;
            for &label in proof.0.iter() {
                if previous == Some(label) {
                    continue;
                }
                previous = Some(label);
                let Some(proof) = self.congruence_proofs.get(crate::index(label)) else {
                    return Ok(Shared::Miss);
                };
                // Charge the projection subproofs to the representative's required depth.
                got.required_depth = got.required_depth.saturating_add(proof.depth);
                let Some(reads) = self.congruence_reads.get(proof.reads_lo..proof.reads_hi) else {
                    return Ok(Shared::Miss);
                };
                with alloc = self.alloc { got.reads.extend_from_slice(reads); }
            }
            if got.required_depth >= self.limit {
                return Ok(Shared::Miss);
            }
        }
        let plant = opts.plant_hit_without_read;
        let record_ids = !opts.one_read_only && !plant && !opts.audit;
        let replay_mode = if rewritten { share::ReplayMode::Standard } else { opts.replay };
        self.share_ids.clear();
        let representative_reads_digest = got.reads_digest;
        if rewritten {
            got.reads.sort_unstable();
            got.reads.dedup();
            got.reads_digest = share::reads_digest(&got.reads);
        }
        // THE SCOPE: the entry is taken only if every fact it read answers the same digest in
        // this body's facts (filled where they lack one, as solving the goal here would).
        if !opts.one_read_only {
            let replayed = match self.share_replay(tys, src, &got.reads, replay_mode, record_ids) {
                Err(Stop::Need(_)) if self.dbsp_active => Ok(false),
                Ok(hit) => Ok(hit),
                Err(stop) => Err(stop),
            };
            if !replayed? {
                self.count_refused(Refuse::Scope);
                if rewritten {
                    self.reset_congruence();
                } else {
                    src.forget_stale_shared_goal(digest);
                }
                return Ok(Shared::Miss);
            }
        }
        if exact && Self::rewrite_answer(got) {
            if let Some(id) = canonical {
                let _previous: Option<_> = self.congruence_keys.insert(id, input);
            }
        }
        if rewritten {
            let ans = got.ans.map(|(certainty, via)| SharedAns { certainty, via, words: &got.words });
            let derived = SharedGoal {
                ans,
                required_depth: got.required_depth,
                overflow: false,
                reads: &got.reads,
                reads_digest: got.reads_digest,
            };
            match src.put_shared_goal(key, derived) {
                Ok(true) => self.scratch.stats.shared_puts += 1,
                Ok(false) => self.scratch.stats.shared_present += 1,
                Err(ShareRefused::Full { .. }) => self.count_refused(Refuse::Full),
                Err(ShareRefused::Collision { digest }) => {
                    return Err(Stop::Error(SolveError::Share(ShareError::Collision { digest })));
                }
            }
        }
        self.scratch.stats.shared_hits += 1;
        with alloc = self.alloc {
            self.share_hits.push(GoalHit { key: digest, reads_digest: representative_reads_digest });
        }
        if opts.audit {
            // THE AUDIT: the hit is solved again by the caller (`evaluate_root`), the fresh
            // solve's reads are the ones recorded, and `share_after` compares.
            let hit_reads = if plant || opts.one_read_only { share::reads_digest(&[]) } else { got.reads_digest };
            let words = with alloc = self.alloc { guard(CapVec::from_slice(&got.words), self.alloc) };
            return Ok(Shared::Audit(Audit { key: digest, ans: got.ans, words, reads_digest: got.reads_digest, hit_reads }));
        }
        let ans = match got.ans {
            Some((c, via)) => Some(self.resps.push_cached(&got.words, c, via)?),
            None => None,
        };
        if record_ids {
            if matches!(replay_mode, share::ReplayMode::Standard) {
                for &r in got.reads.iter() {
                    let id = self.reads.intern(r)?;
                    with alloc = self.alloc { self.share_ids.push(id); }
                }
            }
            // SOUND WITH TODAY'S ENGINE (plan row A4, this piece): the hit ALSO appends the
            // goal's own reads to the body's list, exactly as solving the goal in the body
            // would, so a body is invalidated by the same facts as before. The one goal read
            // (`share_hits`) is recorded beside them; `ShareOpts::one_read_only` (tests, until
            // the engine keeps goals as records with their own rows) records it alone.
            let lo = self.reads.lo;
            self.reads.seg.extend(lo, &self.share_ids)?;
        }
        if !opts.one_read_only && !rewritten {
            // Into this solver's own cache, applicable only with an empty stack (its nested
            // goals are not known here): the next root ask of it is this solver's hit.
            self.inputs.insert(input, self.limit, got.overflow, ans, got.required_depth, &[], true, &self.share_ids)?;
        }
        if self.dbsp_active && exact && projection && !opts.one_read_only && !got.overflow {
            if let Some((certainty, _)) = got.ans {
                self.learn_projection(src.facts(), key.words, certainty, &got.words, &got.reads, got.required_depth);
            }
        }
        if rewritten {
            self.dbsp_stats.congruence_hits += 1;
        }
        Ok(Shared::Hit(ans))
    }

    /// Asks every read of a shared entry again of this body's facts: `true` when each answers
    /// the digest the entry holds. A fact the facts lack is filled by the source (and noted in
    /// the body's own list by it, as solving would); one it does not fill stops the root
    /// (`Stop::Need`), and the caller fills it and asks again.
    ///
    /// Under [`share::ReplayMode::SameScope`], verified non-opaque questions and their interned
    /// read ids are memoized in `share_verified` so repeated hits in the same body verify and
    /// populate `share_ids` in O(1).
    fn share_replay<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        reads: &[Read],
        mode: share::ReplayMode,
        record_ids: bool,
    ) -> Result<bool, Stop> {
        let same_scope = matches!(mode, share::ReplayMode::SameScope);
        for r in reads {
            if same_scope {
                if let Some(&(seen, cached_id)) = self.share_verified.get(&r.question) {
                    if seen != r.digest {
                        return Ok(false);
                    }
                    if record_ids {
                        let id = match cached_id {
                            Some(id) => id,
                            None => {
                                let id = self.reads.intern(*r)?;
                                if let Some(slot) = self.share_verified.get_mut(&r.question) {
                                    slot.1 = Some(id);
                                }
                                id
                            }
                        };
                        with alloc = self.alloc { self.share_ids.push(id); }
                    }
                    continue;
                }
            }
            let mut filled = 0u32;
            loop {
                let got = Ask::new(src.facts()).replay(r.question);
                match got {
                    Ok(d) => {
                        if d != r.digest {
                            return Ok(false);
                        }
                        let mut cached_id = None;
                        if same_scope && record_ids {
                            let id = self.reads.intern(*r)?;
                            with alloc = self.alloc { self.share_ids.push(id); }
                            cached_id = Some(id);
                        }
                        if same_scope
                            && !matches!(r.question, Question::Opaque(_) | Question::OpaqueHidden(_) | Question::ConstHolds(..))
                            && self.share_verified.len() < MAX_PLAIN
                        {
                            let _previous: Option<_> = self.share_verified.insert(r.question, (d, cached_id));
                        }
                        break;
                    }
                    Err(Stop::Need(q)) if S::PULLS && filled < MAX_PULLS => {
                        if !src.fill(tys, q) {
                            return Err(Stop::Need(q));
                        }
                        filled += 1;
                        self.scratch.stats.pulls += 1;
                    }
                    Err(e) => return Err(e),
                }
            }
        }
        Ok(true)
    }

    /// After a root finished: each final goal of its solve put in the request's table, and the
    /// audit's comparison when the root was a hit solved again.
    fn share_after<T: Tys, S: FactSource<T>>(&mut self, tys: &T, src: &mut S, root_ans: Ans, root_lo: usize, goal: Goal, audit: Option<Audit<'a>>) -> Result<(), Stop> {
        let Some(opts) = src.goals().map(|table| table.opts()) else { return Ok(()) };
        let [vars, local, const_holds, overflow, scope, full] = core::mem::take(&mut self.share_refused_pending);
        let s = &mut self.scratch.stats;
        s.shared_refused += vars + local + const_holds + overflow + scope + full;
        s.shared_refused_vars += vars;
        s.shared_refused_local += local;
        s.shared_refused_const_holds += const_holds;
        s.shared_refused_overflow += overflow;
        s.shared_refused_scope += scope;
        s.shared_refused_full += full;
        let mut news = guard(replace_linear(&mut self.share_new, CapVec::new()), self.alloc);
        let mut kw = guard(replace_linear(&mut self.share_key, CapVec::new()), self.alloc);
        // Lookup has finished, so publication can reuse its read buffer.
        let mut rs = guard(replace_linear(&mut self.share_got.reads, CapVec::new()), self.alloc);
        let r = self.share_after_with(tys, src, opts, &news.0, root_ans, root_lo, goal, audit, &mut kw.0, &mut rs.0);
        swap_linear(&mut self.share_new, &mut news.0);
        swap_linear(&mut self.share_key, &mut kw.0);
        swap_linear(&mut self.share_got.reads, &mut rs.0);
        r
    }

    fn share_after_with<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &T,
        src: &mut S,
        opts: ShareOpts,
        news: &[NewGoal],
        root_ans: Ans,
        root_lo: usize,
        goal: Goal,
        audit: Option<Audit<'a>>,
        kw: &mut CapVec<u32>,
        rs: &mut CapVec<Read>,
    ) -> Result<(), Stop> {
        if let Some(a) = audit {
            self.scratch.stats.shared_audited += 1;
            let same_ans = match (root_ans, a.ans) {
                (None, None) => true,
                (Some(id), Some((c, via))) => self.resps.certainty(id) == c && self.resps.via(id) == via && self.resps.words_of(id) == a.words.0.as_slice(),
                (None, Some(_)) | (Some(_), None) => false,
            };
            self.copy_reads(self.reads.seg.from(root_lo), rs)?;
            rs.sort_unstable();
            rs.dedup();
            let fresh = share::reads_digest(rs);
            let what = if !same_ans {
                Some(share::AuditMiss::Answer)
            } else if fresh != a.reads_digest {
                Some(share::AuditMiss::EntryReads)
            } else if !opts.one_read_only && a.hit_reads != fresh {
                Some(share::AuditMiss::HitReads)
            } else {
                None
            };
            if let Some(what) = what {
                return Err(Stop::Error(SolveError::Share(ShareError::Audit { goal: bad_pred_of(tys, goal.pred), key: a.key, what })));
            }
        }
        for n in news {
            let mut const_holds = false;
            let mut local_read = false;
            for &id in self.inputs.reads_of(&n.entry) {
                match self.reads.read(id).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.question {
                    Question::ConstHolds(..) => const_holds = true,
                    // An opaque's hidden type (and its digest when read inside its defining body)
                    // and any closure/coroutine impl bucket depend on the asking body's scope:
                    // never put into the shared table, lest another body replay reads that sort
                    // before the scope mismatch (rules 21, 25).
                    Question::Opaque(_)
                    | Question::OpaqueHidden(_)
                    | Question::Impls(_, crate::term::Shape::Closure(_) | crate::term::Shape::Coroutine(_)) => {
                        local_read = true;
                    }
                    Question::TraitDef(_) | Question::Impls(..) | Question::ImplHeader(_)
                    | Question::Adt(_) | Question::FnSig(_) | Question::Assoc(_) | Question::Lang(_)
                    | Question::IsLocal(_) | Question::Specializes(..) | Question::AdtAlwaysSized(_) => {}
                }
            }
            if const_holds {
                self.count_refused(Refuse::ConstHolds);
                continue;
            }
            if local_read {
                self.count_refused(Refuse::Local);
                continue;
            }
            self.key_words(n.input, kw)?;
            let key = GoalKey { digest: share::key_digest(kw.as_slice()), words: kw.as_slice() };
            let Some(table) = src.goals() else { break };
            match table.contains(key) {
                Ok(true) => {
                    self.scratch.stats.shared_present += 1;
                    continue;
                }
                Ok(false) => {}
                Err(ShareRefused::Collision { digest }) => return Err(Stop::Error(SolveError::Share(ShareError::Collision { digest }))),
                Err(ShareRefused::Full { .. }) => {}
            }
            self.copy_reads(self.inputs.reads_of(&n.entry), rs)?;
            rs.sort_unstable();
            rs.dedup();
            let reads_digest = share::reads_digest(rs);
            let ans = n.entry.ans.map(|id| SharedAns { certainty: self.resps.certainty(id), via: self.resps.via(id), words: self.resps.words_of(id) });
            let put = src.put_shared_goal(key, SharedGoal {
                ans,
                required_depth: n.entry.required_depth,
                overflow: n.entry.overflow,
                reads: rs.as_slice(),
                reads_digest,
            });
            if self.dbsp_active
                && matches!(put, Ok(true))
                && !n.entry.overflow
                && ans.is_some_and(|ans| ans.certainty == Certainty::Yes && Responses::identity_words(ans.words))
            {
                if let Some(id) = self.intern_goal_input(n.input) {
                    let _previous: Option<_> = self.congruence_keys.insert(id, n.input);
                }
            }
            match put {
                Ok(true) => self.scratch.stats.shared_puts += 1,
                Ok(false) => self.scratch.stats.shared_present += 1,
                Err(ShareRefused::Full { .. }) => self.count_refused(Refuse::Full),
                Err(ShareRefused::Collision { digest }) => return Err(Stop::Error(SolveError::Share(ShareError::Collision { digest }))),
            }
        }
        Ok(())
    }

    fn push_frame<T: Tys>(
        &mut self,
        tys: &mut T,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
        input: u32,
        mode: TypingMode,
        depth: u32,
        from_parent: PathKind,
    ) -> Result<(), Stop> {
        let at = crate::error::row(self.frames.len())?;
        let goals_lo = crate::error::row(self.goals.len())?;
        let vars_lo = crate::error::row(self.origs.len())?;
        let cands_lo = crate::error::row(self.cands.len())?;
        let dones_lo = crate::error::row(self.dones.len())?;
        let reads_lo = crate::error::row(self.reads.seg.len())?;
        let nested_lo = crate::error::row(self.nested_ids.len())?;
        *self.inputs.on_stack.get_mut(crate::index(input)).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))? = at;
        self.scratch.stats.frames += 1;
        with alloc = self.alloc {
            snaps.push(tys.snapshot());
            probes.push(None);
            self.frames.push(Frame {
                input,
                mode,
                goal: Goal { env: EnvId(0), pred: Pred::DynCompatible(Def(0)), bound: 0 },
                kind: Kind::Other(Rule::DynCompatible),
                vars_lo,
                vars: 0,
                input_universe: 0,
                to_nested: PathKind::ForcedAmbiguity,
                from_parent,
                phase: Phase::Start,
                after: After::Make(Certainty::Yes),
                nested: Nested { lo: goals_lo, i: goals_lo, round: 0, changed: false, cert: Certainty::Yes },
                tstate: trait_goals::State::NEW,
                impls_done: false,
                cands_lo,
                cand_at: cands_lo,
                cand: Cand::new(Source::Builtin(crate::assembly::BuiltinSource::Misc), CandRule::Certain(Certainty::Yes)),
                dones_lo,
                goals_lo,
                fgoals_hi: goals_lo,
                probe_lo: goals_lo,
                via: Via::None,
                call_orig_lo: 0,
                depth,
                required_depth: 0,
                heads: Heads::default(),
                used: 0,
                provisional: self.inputs.seed_of(input),
                iterations: 0,
                scc_changed: false,
                overflow: false,
                big: false,
                reads_lo,
                nested_lo,
                scratch_mark: self.resps.scratch_mark(),
            });
        }
        self.reads.lo = reads_lo;
        Ok(())
    }

    /// The main loop: runs the top frame until the root frame finishes.
    fn drive<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
    ) -> Result<Ans, Stop> {
        loop {
            self.check_steps(&*tys)?;
            let top = self.frames.len().checked_sub(1).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            match self.drive_one(tys, src, snaps, probes, top) {
                Ok(Some(done)) => return Ok(done),
                Ok(None) => {}
                Err(Stop::Error(SolveError::Malformed(Malformed::Pred { at, goal: None, .. }))) => {
                    // The goal being solved names the refusal (the frame may have finished and
                    // been popped by `finish`: then no goal is known here), and the goal that
                    // nested it names who asked.
                    let goal = self.frames.get(top).map(|f| bad_pred_of(tys, f.goal.pred));
                    let asked_by = top.checked_sub(1).and_then(|p| self.frames.get(p)).map(|f| bad_pred_of(tys, f.goal.pred));
                    return Err(Stop::Error(SolveError::Malformed(Malformed::Pred { at, goal, asked_by })));
                }
                Err(Stop::Error(SolveError::Malformed(Malformed::Sort { term, met, at, goal: None }))) => {
                    let goal = self.frames.get(top).map(|f| bad_pred_of(tys, f.goal.pred));
                    return Err(Stop::Error(SolveError::Malformed(Malformed::Sort { term, met, at, goal })));
                }
                Err(Stop::Error(SolveError::Malformed(Malformed::Param { index, args, head, at, goal: None }))) => {
                    let goal = self.frames.get(top).map(|f| bad_pred_of(tys, f.goal.pred));
                    return Err(Stop::Error(SolveError::Malformed(Malformed::Param { index, args, head, at, goal })));
                }
                Err(e) => return Err(e),
            }
        }
    }

    /// One phase of the top frame: the answer when the root finished.
    fn drive_one<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
        top: usize,
    ) -> Result<Option<Ans>, Stop> {
        let phase = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.phase;
        match phase {
            Phase::Start => {
                self.pull(tys, src, top, |s, tys, facts| s.start(tys, facts, top))?;
                if let Some(t) = &mut self.trace {
                    let f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                    if let (Some(args), Pred::Trait { trait_, .. }) = (t.ask().matches(&*tys, f.goal.pred), f.goal.pred) {
                        t.admit(f.input, trait_, args);
                    }
                }
            }
            Phase::Assemble(k) => self.assemble(tys, src, top, k)?,
            Phase::NextCand => self.next_cand(tys, src, probes, top)?,
            Phase::Step(k) => self.step(tys, src, probes, top, k)?,
            Phase::Nested => {
                self.nested(tys, snaps, probes, top)?;
            }
            Phase::Merge => {
                let ans = self.merge(tys, src, top)?;
                return self.finish(tys, snaps, probes, top, ans);
            }
        }
        Ok(None)
    }

    /// Runs one step of frame `top` that may ask the world (`run`), pulling each fact it lacks
    /// (the module, [`FactSource`]): on `Need(q)` everything the step changed is put back (the
    /// arena's bindings by a snapshot of the step, the frame's row, the rows it appended:
    /// candidates, done candidates, pending and added goals, deferred pairs, the original
    /// values, the read log's open segment, the universe, the response scratch), the source
    /// fills `q`, and the step runs again. Every step `run` stands for only appends to those
    /// rows and opens no snapshot it leaves open on success, so the rollback is exact and the
    /// second run sees what the first did. A source that cannot fill gets the old stop.
    fn pull<T: Tys, S: FactSource<T>, R>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        top: usize,
        mut run: impl FnMut(&mut Self, &mut T, &S::Facts) -> Result<R, Stop>,
    ) -> Result<R, Stop> {
        if !S::PULLS {
            return run(self, tys, src.facts());
        }
        for _ in 0..MAX_PULLS {
            let mark = StepMark {
                snap: tys.snapshot(),
                frame: *self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?,
                cands: self.cands.len(),
                dones: self.dones.len(),
                goals: self.goals.len(),
                added: self.added.len(),
                deferred: self.deferred.len(),
                origs: self.origs.len(),
                reads: self.reads.seg.len(),
                reads_lo: self.reads.lo,
                universe: self.universe,
                resps: self.resps.scratch_mark(),
            };
            match run(self, tys, src.facts()) {
                Ok(v) => {
                    tys.commit(mark.snap);
                    return Ok(v);
                }
                // Another stop ends the root, whose unwind rolls back past this snapshot; the
                // frame stays as the step left it, so the error names the goal it was at.
                Err(Stop::Error(e)) => return Err(Stop::Error(e)),
                Err(Stop::Need(q)) => {
                    self.rollback(tys, mark.snap);
                    *self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))? = mark.frame;
                    self.cands.truncate(mark.cands);
                    self.dones.truncate(mark.dones);
                    self.goals.truncate(mark.goals);
                    self.added.truncate(mark.added);
                    self.deferred.truncate(mark.deferred);
                    self.origs.truncate(mark.origs);
                    self.reads.seg.truncate(mark.reads);
                    self.reads.lo = mark.reads_lo;
                    self.universe = mark.universe;
                    self.resps.truncate_scratch(mark.resps);
                    if !src.fill(tys, q) {
                        return Err(Stop::Need(q));
                    }
                    self.scratch.stats.pulls += 1;
                }
            }
        }
        Err(Stop::Error(SolveError::Limit(Limit::Pulls)))
    }

    fn cx<'c, T: Tys, F: Facts>(&'c mut self, tys: &'c mut T, facts: &'c F, top: usize) -> Result<Cx<'c, 'a, T, F>, Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        self.reads.lo = f.reads_lo;
        Ok(Cx {
            tys,
            ask: Ask::new(facts),
            reads: &mut self.reads,
            added: &mut self.added,
            deferred: &mut self.deferred,
            scratch: &mut self.scratch,
            langs: &mut self.langs,
            universe: &mut self.universe,
            via: f.via,
            goal: f.goal,
            env: env_slice(&self.env_clauses, &self.env_rows, f.goal.env),
            mode: f.mode,
            alloc: self.alloc,
        })
    }

    /// Slot identities must not survive rollback and reuse of inference variable indices.
    fn rollback<T: Tys>(&mut self, tys: &mut T, snap: T::Snapshot) {
        tys.rollback_to(snap);
        self.scratch.bound_vars.clear();
    }

    /// Instantiates the frame's input (`instantiate_canonical`), enters its binder
    /// (`enter_forall`), and computes the path kind of its nested steps.
    fn start<T: Tys, F: Facts>(&mut self, tys: &mut T, facts: &F, top: usize) -> Result<(), Stop> {
        self.scratch.bound_vars.clear();
        let input = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.input;
        if self.scratch.why_no {
            self.why.framed(input);
        }
        let (mode, goal) = {
            let w = self.inputs.words_of(input);
            canon::instantiate_input(tys, &mut self.decode, w)?
        };
        self.scratch.stats.decoded += 1;
        let vars_lo = crate::error::row(self.origs.len())?;
        for &s in self.decode.slots() {
            if s == Ty::NONE {
                return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 0 })));
            }
        }
        with alloc = self.alloc {
            self.origs.try_extend_from_slice(self.decode.slots()).map_err(SolveError::Allocation)?;
        }
        let vars = crate::error::row(self.decode.slots().len())?;
        let &(env_universe, _) = self.env_properties.get(crate::index(goal.env.0))
            .ok_or(SolveError::Malformed(Malformed::Canonical { at: 1 }))?;
        let input_universe = self.decode.max_universe.max(env_universe);
        {
            let f = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            f.mode = mode;
            f.goal = goal;
            f.vars_lo = vars_lo;
            f.vars = vars;
            f.input_universe = input_universe;
            f.kind = kind_of(goal.pred);
        }
        // Choose the fresh universe from the canonical query, independent of the
        // order in which other queries have opened binders in this solver.
        if goal.bound > 0 && input_universe == u32::MAX {
            return Err(Stop::Error(SolveError::Limit(Limit::Arena)));
        }
        self.universe = input_universe;
        let mut cx = self.cx(tys, facts, top)?;
        let goal = if goal.bound > 0 {
            let with = cx.placeholders(goal.bound)?;
            let pred = cx.map_pred(goal.pred, |cx, t| cx.instantiate_bound(t, with))?;
            Goal { env: goal.env, pred, bound: 0 }
        } else {
            goal
        };
        // `step_kind_for_source` through `CurrentGoalKind`: a coinductive trait's nested goals
        // are coinductive steps, a projection's unknown, any other goal's forced ambiguity.
        let to_nested = match goal.pred {
            Pred::Trait { trait_, .. } | Pred::ForFields { trait_, .. } => {
                let d = cx.trait_def(trait_)?;
                if d.flags.has(TraitFlags::AUTO) || d.flags.has(TraitFlags::COINDUCTIVE) {
                    PathKind::Coinductive
                } else {
                    PathKind::ForcedAmbiguity
                }
            }
            Pred::Projection { .. } | Pred::NormalizesTo { .. } => PathKind::Unknown,
            Pred::HostEffect { .. }
            | Pred::ConstHolds { .. }
            | Pred::TypeOutlives { .. }
            | Pred::RegionOutlives { .. }
            | Pred::Subtype { .. }
            | Pred::Coerce { .. }
            | Pred::WellFormed(_)
            | Pred::ConstEvaluatable(_)
            | Pred::DynCompatible(_)
            | Pred::ConstArgHasType { .. }
            | Pred::Eq { .. } => PathKind::ForcedAmbiguity,
        };
        let f = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        f.goal = goal;
        f.to_nested = to_nested;
        f.phase = Phase::Assemble(0);
        Ok(())
    }

    /// Moves the goals a rule added into the pending list.
    fn take_added(&mut self) -> Result<(), SolveError> {
        with alloc = self.alloc {
            self.goals.try_reserve(self.added.len()).map_err(SolveError::Allocation)?;
            for a in self.added.iter() {
                self.goals.push(Pending { pred: a.pred, bound: a.bound, source: a.source, via_only: a.via_only, done: false, reach: a.reach });
            }
        }
        self.added.clear();
        Ok(())
    }

    fn assemble<T: Tys, S: FactSource<T>>(&mut self, tys: &mut T, src: &mut S, top: usize, stage: u8) -> Result<(), Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        // `out` holds the candidates of earlier stages: a stage may keep a row there for a
        // later one (alias.rs's stash) and remove it. The rows stay in `cands` until the stage
        // answered, so a pulled stage starts again from them.
        let (r, st) = self.pull(tys, src, top, |s, tys, facts| {
            let previous = s.cands.get(crate::index(f.cands_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            let mut out = guard(replace_linear(&mut s.cands_buf, CapVec::new()), s.alloc);
            out.0.clear();
            with alloc = s.alloc { out.0.try_extend_from_slice(previous).map_err(SolveError::Allocation)?; }
            let mut st = f.tstate;
            let res = {
                let mut cx = s.cx(tys, facts, top)?;
                match f.kind {
                    Kind::Trait => trait_goals::assemble(&mut cx, stage, &mut st, &mut out.0),
                    Kind::Alias => crate::alias::assemble(&mut cx, stage, &mut out.0),
                    Kind::WellFormed => {
                        let Pred::WellFormed(t) = f.goal.pred else {
                            return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
                        };
                        crate::structural::assemble_wf(&mut cx, t, &mut out.0).map(|()| AStep::Done)
                    }
                    Kind::ForFields => assemble_for_fields(&mut cx, stage, &mut st, &mut out.0),
                    Kind::HostEffect => assemble_host_effect(&mut cx, stage, &mut st, &mut out.0),
                    Kind::Other(rule) => {
                        cx.push_candidate(&mut out.0, Cand::new(Source::Builtin(crate::assembly::BuiltinSource::Misc), CandRule::Other(rule)))?;
                        Ok(AStep::Done)
                    }
                }
            };
            blaze_own::swap_linear(&mut s.cands_buf, &mut out.0);
            Ok((res?, st))
        })?;
        self.cands.truncate(crate::index(f.cands_lo));
        with alloc = self.alloc { self.cands.try_extend_from_slice(&self.cands_buf).map_err(SolveError::Allocation)?; }
        self.take_added()?;
        let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        fr.tstate = st;
        match r {
            AStep::Done => {
                fr.fgoals_hi = crate::error::row(self.goals.len())?;
                fr.cand_at = fr.cands_lo;
                fr.phase = Phase::NextCand;
            }
            AStep::Then(k) => {
                let lo = fr.goals_lo;
                Self::begin_nested(fr, lo, After::Assemble(k));
            }
            AStep::No => {
                self.cands.truncate(crate::index(fr.cands_lo));
                fr.phase = Phase::Merge;
            }
        }
        Ok(())
    }

    fn begin_nested(f: &mut Frame, lo: u32, after: After) {
        f.nested = Nested { lo, i: lo, round: 0, changed: false, cert: Certainty::Yes };
        f.after = after;
        f.phase = Phase::Nested;
    }

    fn next_cand<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        probes: &mut [Option<T::Snapshot>],
        top: usize,
    ) -> Result<(), Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if let Some(&cand) = self.cands.get(crate::index(f.cand_at)) {
            self.scratch.stats.candidates += 1;
            let probe = probes.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            *probe = Some(tys.snapshot());
            let lo = crate::error::row(self.goals.len())?;
            for i in f.goals_lo..f.fgoals_hi {
                let g = *self.goals.get(crate::index(i)).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                if !g.done {
                    with alloc = self.alloc {
                        self.goals.try_push(g).map_err(|e| SolveError::Allocation(e.why))?;
                    }
                }
            }
            let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            fr.probe_lo = lo;
            fr.via = Via::None;
            fr.cand = cand;
            fr.phase = Phase::Step(0);
            return Ok(());
        }
        if f.kind == Kind::Trait && !f.impls_done {
            self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.impls_done = true;
            let done = self.dones.get(crate::index(f.dones_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            if trait_goals::wants_impls(f.mode, &f.tstate, &self.resps, done) {
                let st = f.tstate;
                self.pull(tys, src, top, |s, tys, facts| {
                    let mut out = guard(replace_linear(&mut s.cands_buf, CapVec::new()), s.alloc);
                    out.0.clear();
                    let res = {
                        let mut cx = s.cx(tys, facts, top)?;
                        trait_goals::assemble_impls(&mut cx, &st, &mut out.0)
                    };
                    blaze_own::swap_linear(&mut s.cands_buf, &mut out.0);
                    res
                })?;
                self.scratch.stats.impl_candidates += crate::len64(self.cands_buf.iter().filter(|c| matches!(c.source, Source::Impl(_))).count());
                self.added.clear();
                with alloc = self.alloc { self.cands.try_extend_from_slice(&self.cands_buf).map_err(SolveError::Allocation)?; }
                return Ok(());
            }
        }
        if f.kind == Kind::Trait && f.tstate.defer_global_env && !f.tstate.global_env_done {
            self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.tstate.global_env_done = true;
            // Global `ParamEnv` candidates are discarded by `trait_goals::merge` whenever any
            // `Builtin`/`Impl` candidate succeeded; only assemble them if nothing else matched.
            if self.dones.get(crate::index(f.dones_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.is_empty() {
                let st = f.tstate;
                self.pull(tys, src, top, |s, tys, facts| {
                    let mut out = guard(replace_linear(&mut s.cands_buf, CapVec::new()), s.alloc);
                    out.0.clear();
                    let res = {
                        let mut cx = s.cx(tys, facts, top)?;
                        trait_goals::assemble_deferred_global_env(&mut cx, &st, &mut out.0)
                    };
                    blaze_own::swap_linear(&mut s.cands_buf, &mut out.0);
                    res
                })?;
                self.added.clear();
                with alloc = self.alloc { self.cands.try_extend_from_slice(&self.cands_buf).map_err(SolveError::Allocation)?; }
                if !self.cands_buf.is_empty() {
                    return Ok(());
                }
            }
        }
        self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.phase = Phase::Merge;
        Ok(())
    }

    fn step<T: Tys, S: FactSource<T>>(
        &mut self,
        tys: &mut T,
        src: &mut S,
        probes: &mut [Option<T::Snapshot>],
        top: usize,
        stage: u8,
    ) -> Result<(), Stop> {
        // The trace's two counters before the step (witness.rs `Refusal`), only when tracing
        // or under `why_no`; and the negative impls `why_no` counts.
        let at = (self.trace.is_some() || self.scratch.why_no).then_some((self.scratch.stats.impl_prematch_rejected, self.scratch.stats.impl_header_mismatch));
        let polarity_at = self.scratch.stats.impl_polarity_refused;
        let (r, cand) = self.pull(tys, src, top, |s, tys, facts| {
            let mut cand = s.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.cand;
            let mut cx = s.cx(tys, facts, top)?;
            let r = match cand.rule {
                CandRule::Certain(c) => Step::Done(c),
                CandRule::Trait(r) => trait_goals::step(&mut cx, &mut cand, r, stage)?,
                CandRule::Builtin(r) => crate::builtin::step(&mut cx, &mut cand, r, stage)?,
                CandRule::Structural(r) => crate::structural::step(&mut cx, &mut cand, r, stage)?,
                CandRule::Alias(r) => crate::alias::step(&mut cx, &mut cand, r, stage)?,
                CandRule::Coherence(r) => crate::coherence::step(&mut cx, &mut cand, r, stage)?,
                CandRule::Other(r) => step_other(&mut cx, &mut cand, r, stage)?,
            };
            Ok((r, cand))
        })?;
        self.take_added()?;
        if let (Some((prematch, mismatch)), Step::No) = (at, r) {
            let now = self.scratch.stats;
            let why = if now.impl_prematch_rejected > prematch {
                Refusal::Prematch
            } else if now.impl_header_mismatch > mismatch {
                Refusal::Header
            } else {
                Refusal::Rule
            };
            let negative = now.impl_polarity_refused > polarity_at;
            let input = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.input;
            self.trace_cand(input, cand, Fate::Refused(why));
            if self.scratch.why_no {
                self.why.refused(input, Choice::of(&cand), why, negative);
            }
        }
        self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.cand = cand;
        // Under `why_maybe`: why the rule's own certainty is not `Yes`, as the rule saw the
        // goal; the round limit is noted afresh for each nested loop that follows.
        if self.maybe_on {
            let shallow = match r {
                Step::Done(c) if c != Certainty::Yes => Some(self.maybe_shallow(tys, top)?),
                Step::Done(_) | Step::Then(_) | Step::No => None,
            };
            if let Some(n) = self.maybe.note(top) {
                n.rounds = false;
                n.limit = None;
                if let Some(s) = shallow {
                    n.shallow = s;
                }
            }
        }
        let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let lo = fr.probe_lo;
        match r {
            Step::No => self.end_probe(tys, probes, top, None)?,
            Step::Then(k) => Self::begin_nested(fr, lo, After::Step(k)),
            Step::Done(c) => Self::begin_nested(fr, lo, After::Make(c)),
        }
        Ok(())
    }

    /// Record the candidate's fate when its goal is traced.
    fn trace_cand(&mut self, input: u32, cand: Cand, fate: Fate) {
        if let Some(t) = &mut self.trace {
            t.cand(input, Choice::of(&cand), fate);
        }
    }

    fn end_probe<T: Tys>(&mut self, tys: &mut T, probes: &mut [Option<T::Snapshot>], top: usize, resp: Option<RespId>) -> Result<(), Stop> {
        if let Some(s) = probes.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.take() {
            self.rollback(tys, s);
        }
        let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        self.goals.truncate(crate::index(fr.fgoals_hi));
        if let Some(r) = resp {
            with alloc = self.alloc {
                self.dones.try_push(Done { cand: fr.cand, resp: r }).map_err(|e| SolveError::Allocation(e.why))?;
            }
            // In non-coherence modes, `trait_goals::merge` unconditionally selects a winning
            // `BuiltinSource::Trivial` candidate (`Sized`/`MetaSized`), or (when
            // `prefer_alias_bounds` holds and `Trivial` already ran first) an unconstrained
            // `Yes` `AliasBound { self_bounds: true }` candidate, or an unconstrained `Yes`
            // non-global `ParamEnv` candidate (provided no `AliasBound { self_bounds: true }`
            // beat it under `prefer_alias_bounds`), discarding all remaining `ParamEnv` and
            // `Impl` candidates. Short-circuiting here skips probing unrelated `ParamEnv`
            // alias-bound clauses whose normalization cannot affect the result (#2964, #1636).
            let alias_bound_blocks_env = fr.tstate.prefer_alias_bounds
                && self.dones.get(crate::index(fr.dones_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?
                    .iter().any(|d| d.cand.source == Source::AliasBound { self_bounds: true });
            if fr.kind == Kind::Trait
                && fr.mode != TypingMode::Coherence
                && !self.why_on
                && !self.maybe_on
                && self.trace.is_none()
                && self.resps.certainty(r) == Certainty::Yes
                && self.resps.is_identity(r)
                && (fr.cand.source == Source::Builtin(crate::assembly::BuiltinSource::Trivial)
                    || (fr.tstate.prefer_alias_bounds
                        && fr.cand.source == Source::AliasBound { self_bounds: true })
                    || (fr.cand.source == Source::ParamEnv { global: false } && !alias_bound_blocks_env))
            {
                fr.impls_done = true;
                fr.phase = Phase::Merge;
                return Ok(());
            }
        }
        fr.cand_at = fr.cand_at.checked_add(1).ok_or(SolveError::Limit(Limit::Table))?;
        fr.phase = Phase::NextCand;
        Ok(())
    }

    /// One step of the nested-goal loop (`evaluate_added_goals_step`); `true` when a frame was
    /// pushed or finished (the loop continues with the new top).
    fn nested<T: Tys>(
        &mut self,
        tys: &mut T,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
        top: usize,
    ) -> Result<bool, Stop> {
        loop {
            let n = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.nested;
            if let Some(&g) = self.goals.get(crate::index(n.i)) {
                if g.done {
                    let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                    fr.nested.i = n.i.checked_add(1).ok_or(SolveError::Limit(Limit::Table))?;
                    continue;
                }
                match self.start_goal(tys, snaps, probes, top, g)? {
                    Got::Pushed => return Ok(true),
                    Got::Now(ans) => {
                        if !self.receive(tys, top, ans)? {
                            self.nested_failed(tys, probes, top)?;
                            return Ok(false);
                        }
                    }
                }
                continue;
            }
            // The round is over: drop the goals that hold.
            let mut w = crate::index(n.lo);
            for r in crate::index(n.lo)..self.goals.len() {
                let &goal = self.goals.get(r).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                if !goal.done {
                    *self.goals.get_mut(w).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))? = goal;
                    w += 1;
                }
            }
            self.goals.truncate(w);
            let c = if w == crate::index(n.lo) {
                Some(Certainty::Yes)
            } else if !n.changed {
                Some(n.cert)
            } else if n.round + 1 >= FIXPOINT_STEP_LIMIT {
                if self.maybe_on {
                    if let Some(note) = self.maybe.note(top) {
                        note.rounds = true;
                    }
                }
                Some(OVERFLOW)
            } else {
                None
            };
            match c {
                Some(c) => {
                    self.nested_done(tys, probes, top, c)?;
                    return Ok(false);
                }
                None => {
                    let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                    fr.nested = Nested { lo: n.lo, i: n.lo, round: n.round + 1, changed: false, cert: Certainty::Yes };
                }
            }
        }
    }

    /// A nested goal has no solution.
    fn nested_failed<T: Tys>(&mut self, tys: &mut T, probes: &mut [Option<T::Snapshot>], top: usize) -> Result<(), Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        // Under `why_no`: the goal that failed (`receive` leaves `nested.i` at it), by its
        // canonical input, and how the candidate (none: the frame itself) reached it.
        if self.scratch.why_no {
            if let Some(g) = self.goals.get(crate::index(f.nested.i)).copied() {
                let child = self.input_of(&*tys, f.mode, Goal { env: f.goal.env, pred: g.pred, bound: g.bound })?;
                let cand = match f.after {
                    After::Assemble(_) => None,
                    After::Step(_) | After::Make(_) => Some(Choice::of(&f.cand)),
                };
                let above = parent_self_kind(&*tys, f.goal.pred);
                let reached = Reached::of(cand, g.source, g.reach, above);
                self.why.failed(f.input, Failed { child, reached });
            }
        }
        match f.after {
            After::Assemble(_) => {
                self.cands.truncate(crate::index(f.cands_lo));
                self.goals.truncate(crate::index(f.goals_lo));
                let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                fr.fgoals_hi = f.goals_lo;
                fr.phase = Phase::Merge;
            }
            After::Step(_) | After::Make(_) => {
                if self.trace.is_some() {
                    // `receive` leaves `nested.i` at the goal that failed.
                    let failed = self.goals.get(crate::index(f.nested.i)).map(|g| g.pred);
                    let (trait_, self_kind) = if let Some(Pred::Trait { trait_, args, .. }) = failed {
                        (Some(trait_), witness::kinds_of(&*tys, args).first().copied().flatten())
                    } else {
                        (None, None)
                    };
                    self.trace_cand(f.input, f.cand, Fate::NestedNo { trait_, self_kind });
                }
                self.end_probe(tys, probes, top, None)?
            }
        }
        Ok(())
    }

    /// The nested goals settled with certainty `c`.
    fn nested_done<T: Tys>(&mut self, tys: &mut T, probes: &mut [Option<T::Snapshot>], top: usize, c: Certainty) -> Result<(), Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        match f.after {
            After::Assemble(k) => {
                let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
                fr.fgoals_hi = crate::error::row(self.goals.len())?;
                fr.phase = Phase::Assemble(k);
            }
            After::Step(k) => self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.phase = Phase::Step(k),
            After::Make(shallow) => {
                // Under `why_maybe`: why this candidate is not certain, kept by the index its
                // response takes in `dones` (`end_probe` pushes it next).
                let r = self.make_response(tys, top, shallow, c)?;
                if self.maybe_on {
                    if let Some(cause) = self.maybe_cause(tys, top, shallow, c)? {
                        self.maybe.cand_done(crate::error::row(self.dones.len())?, Choice::of(&f.cand), cause);
                    }
                }
                if self.trace.is_some() {
                    let fate = Fate::Held { certainty: self.resps.certainty(r), constrains: !self.resps.is_identity(r) };
                    self.trace_cand(f.input, f.cand, fate);
                }
                self.end_probe(tys, probes, top, Some(r))?;
            }
        }
        Ok(())
    }

    /// `evaluate_added_goals_and_make_canonical_response`: a `NormalizesTo` goal proven with
    /// shallow certainty `Yes` hands its pending goals back in the response.
    fn make_response<T: Tys>(&mut self, tys: &mut T, top: usize, shallow: Certainty, goals_c: Certainty) -> Result<RespId, Stop> {
        let &f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        self.resp_goals.clear();
        let normalizes = matches!(f.goal.pred, Pred::NormalizesTo { .. });
        let certainty = if normalizes && shallow == Certainty::Yes && !goals_c.is_overflow() {
            for g in self.goals.get(crate::index(f.probe_lo)..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.iter() {
                if !g.done && !g.via_only {
                    with alloc = self.alloc {
                        self.resp_goals.try_push(RespGoal { source: g.source, bound: g.bound, pred: g.pred })
                            .map_err(|e| SolveError::Allocation(e.why))?;
                    }
                }
            }
            Certainty::Yes
        } else {
            shallow.and(goals_c)
        };
        if certainty.is_overflow() {
            self.resp_goals.clear();
            return Ok(self.resps.no_constraints(f.vars, certainty, Via::None)?);
        }
        let end = f.vars_lo.checked_add(f.vars).ok_or(SolveError::Limit(Limit::Table))?;
        let vals = self.origs.get(crate::index(f.vars_lo)..crate::index(end)).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        with alloc = self.alloc {
            Ok(self.resps.make_for_input(
                &*tys, &mut self.canon, &mut self.tmp, vals, &self.resp_goals, certainty, Via::None, f.input_universe,
            )?)
        }
    }

    /// Takes a nested goal's answer: applies its response (`instantiate_and_apply_query_response`)
    /// and keeps the goal pending unless it holds. `false`: no solution.
    fn receive<T: Tys>(&mut self, tys: &mut T, top: usize, ans: Ans) -> Result<bool, Stop> {
        let f = self.frames.get(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let i = crate::index(f.nested.i);
        let orig_lo = crate::index(f.call_orig_lo);
        let goal = self.goals.get_mut(i).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let next = f.nested.i.checked_add(1).ok_or(SolveError::Limit(Limit::Table))?;
        if goal.via_only {
            // A failed probe of how a trait holds does not fail its enclosing goal.
            let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            fr.via = ans.map_or(Via::Failed, |r| self.resps.via(r));
            goal.done = true;
            self.origs.truncate(orig_lo);
            fr.nested.i = next;
            return Ok(true);
        }
        let Some(r) = ans else {
            self.origs.truncate(orig_lo);
            return Ok(false);
        };
        self.resp_goals.clear();
        let origs = self.origs.get(orig_lo..).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let ok = with alloc = self.alloc {
            self.resps.apply(tys, &mut self.decode, &mut self.deferred, r, origs, &mut self.resp_goals)?
        };
        self.origs.truncate(orig_lo);
        if !ok {
            return Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 0 })));
        }
        // A cached normalization can return further goals without pushing a frame.
        // Charge those before extending the same round's worklist.
        if !self.resp_goals.is_empty() {
            self.returned_goals += crate::len64(self.resp_goals.len());
            self.check_steps(&*tys)?;
        }
        let identity = self.resps.vars_identity(r);
        let c = self.resps.certainty(r);
        with alloc = self.alloc {
            self.goals.try_reserve(self.resp_goals.len()).map_err(SolveError::Allocation)?;
            for g in self.resp_goals.iter() {
                self.goals.push(Pending { pred: g.pred, bound: g.bound, source: g.source, via_only: false, done: false, reach: Reach::Nth(u32::MAX) });
            }
        }
        let fr = self.frames.get_mut(top).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if !identity {
            fr.nested.changed = true;
        }
        if c == Certainty::Yes {
            self.goals.get_mut(i).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.done = true;
        } else {
            fr.nested.cert = fr.nested.cert.and(c);
        }
        fr.nested.i = next;
        Ok(true)
    }

    /// `initial_provisional_result`.
    fn initial(&mut self, vars: u32, path: PathKind) -> Result<Ans, SolveError> {
        let path = if path == PathKind::Coinductive && coinductive_as_inductive() { PathKind::Inductive } else { path };
        Ok(match path {
            PathKind::Coinductive => Some(self.resps.no_constraints(vars, Certainty::Yes, Via::None)?),
            PathKind::Unknown | PathKind::ForcedAmbiguity => Some(self.resps.no_constraints(vars, OVERFLOW, Via::None)?),
            // Unreachable in the reference (no step is inductive); the planted bug's answer.
            PathKind::Inductive => None,
        })
    }

    /// The path kind from the stack entry `head` to a new goal under the top.
    fn path_from(&self, head: usize, step: PathKind) -> PathKind {
        let mut p = step;
        for f in self.frames.iter().skip(head.saturating_add(1)) {
            p = p.extend(f.from_parent);
        }
        p
    }

    /// Whether a nested global cache entry `e` for `input` can be reused directly during
    /// `why_no` or `why_maybe` without losing any explanation step.
    ///
    /// - Under `why_no`: `NoLog::walk` only descends into nested goals that answered `No`
    ///   (`ans.is_none()`), and keeps only the first failure per failing input. Any cached
    ///   `Yes`/`Maybe` subgoal (`e.ans.is_some()`), or any failing subgoal already recorded in
    ///   `self.why` (or once `self.why` is full), never needs re-framing.
    /// - Under `why_maybe`: `MaybeLog::walk` only descends into nested goals that stayed
    ///   ambiguous (`ans == Some(r)` with `certainty(r) != Certainty::Yes`). Any cached `Yes`
    ///   or `No` subgoal, or any non-overflow ambiguous subgoal already recorded in `self.maybe`
    ///   (or once `self.maybe` is full), never needs re-framing.
    fn why_can_use_cache(&self, input: u32, e: &crate::search::Entry) -> bool {
        if !self.why_on {
            return true;
        }
        if self.maybe_on {
            let decided = match e.ans {
                None => true,
                Some(r) => self.resps.certainty(r) == Certainty::Yes,
            };
            decided || (!e.overflow && self.maybe.has_row(input)) || self.maybe.is_full()
        } else {
            e.ans.is_some() || self.why.has_row(input) || self.why.is_full()
        }
    }

    /// Starts evaluating the pending goal `g` of the top frame: an answer now (a cycle, a
    /// cache hit, overflow), or a pushed frame.
    fn start_goal<T: Tys>(
        &mut self,
        tys: &mut T,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
        top: usize,
        g: Pending,
    ) -> Result<Got, Stop> {
        let bad = || SolveError::Malformed(crate::error::bad_pred());
        let &f = self.frames.get(top).ok_or_else(bad)?;
        let goal = Goal { env: f.goal.env, pred: g.pred, bound: g.bound };
        let input = self.input_of(&*tys, f.mode, goal)?;
        let orig_lo = crate::error::row(self.origs.len())?;
        with alloc = self.alloc { self.origs.try_extend_from_slice(&self.canon.orig).map_err(SolveError::Allocation)?; }
        let fr = self.frames.get_mut(top).ok_or_else(bad)?;
        fr.call_orig_lo = orig_lo;
        let vars = crate::error::row(self.canon.orig.len())?;
        let step = f.to_nested;
        // A cycle (`lookup_cycle` / `cycle_on_stack`).
        let &h = self.inputs.on_stack.get(crate::index(input)).ok_or_else(bad)?;
        if h != u32::MAX {
            let path = self.path_from(crate::index(h), step);
            let head = self.frames.get_mut(crate::index(h)).ok_or_else(bad)?;
            head.used |= path.bit();
            let (head_input, prov, iterations) = (head.input, head.provisional, head.iterations);
            self.frames.get_mut(top).ok_or_else(bad)?.heads.insert(h);
            // The head met is a nested goal of every goal between (`CycleOnStack(head)`): an
            // entry holding it does not apply while it is on the stack again.
            self.nested_ids.push(f.nested_lo, head_input)?;
            let ans = match prov {
                Some(a) => {
                    // A first-iteration seed came from an enclosing fixpoint.
                    // If this iteration short-circuits before revisiting that
                    // owner, the seed still cannot justify a global answer.
                    if iterations == 0 {
                        if let Some(owner) = self.inputs.seed_owner(input) {
                            let owner_input = self.frames.get(crate::index(owner))
                                .ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?.input;
                            self.frames.get_mut(top).ok_or_else(bad)?.heads.insert(owner);
                            self.nested_ids.push(f.nested_lo, owner_input)?;
                        }
                    }
                    a
                }
                None => self.initial(vars, path)?,
            };
            return Ok(Got::Now(ans));
        }
        // The provisional cache.
        let avail = f.depth.saturating_sub(1);
        let mut hit = None;
        if !self.inputs.prov.is_empty() {
            let mut at = self.inputs.prov_head(input);
            while at != u32::MAX {
                let &p = self.inputs.prov.get(crate::index(at)).ok_or_else(bad)?;
                if crate::index(p.highest) < self.frames.len() && self.path_from(crate::index(p.highest), step) == p.path {
                    if let Some(required) = self.inputs.provisional_requirement(at, avail) {
                        hit = Some((p, required));
                        break;
                    }
                }
                at = self.inputs.prov_next(at);
            }
        }
        if let Some((p, required)) = hit {
            // rustc `lookup_provisional_cache` -> `update_parent_goal`: the entry's overflow
            // is the parent's too.
            let fr = self.frames.get_mut(top).ok_or_else(bad)?;
            fr.overflow |= p.overflow;
            fr.required_depth = f.required_depth.max(required.saturating_add(1));
            fr.heads.union(&p.heads);
            self.frames.get_mut(crate::index(p.highest)).ok_or_else(bad)?.used |= p.path.bit();
            // An answer that depends on a cycle (`ProvisionalCacheHit`): kept as a nested goal.
            self.nested_ids.push(f.nested_lo, input)?;
            return Ok(Got::Now(p.ans));
        }
        // The global cache.
        // Under `why_no` / `why_maybe`, reuse cached subgoals that can never appear on the walk
        // (decided `Yes`/`Maybe` under `why_no`; decided `Yes`/`No` under `why_maybe`) or whose
        // explanation row is already recorded in this walk (preventing exponential re-solving of
        // shared `typenum`/`CoreWrapper`/`NormalizesTo` sub-DAGs).
        if let Some(e) = self.inputs.lookup(input, avail, false).filter(|e| self.why_can_use_cache(input, e)) {
            self.scratch.stats.cache_hits += 1;
            self.reads.seg.extend(f.reads_lo, self.inputs.reads_of(&e))?;
            let (big, depends) = match self.inputs.nested_of(&e) {
                Some(n) => {
                    self.nested_ids.extend(f.nested_lo, n)?;
                    (false, !n.is_empty())
                }
                None => (true, true),
            };
            // WHICH NESTED GOALS (`finish`): the entry's goal itself only when its answer met
            // a cycle or overflow.
            if depends || e.overflow {
                self.nested_ids.push(f.nested_lo, input)?;
            }
            let fr = self.frames.get_mut(top).ok_or_else(bad)?;
            fr.big |= big;
            fr.required_depth = fr.required_depth.max(e.required_depth.saturating_add(1));
            // rustc search_graph/mod.rs `lookup_global_cache` -> `update_parent_goal`:
            // `parent.encountered_overflow |= encountered_overflow`. An overflow entry holds at
            // its own depth only (search.rs `lookup`); a parent built on it that is not marked
            // would be filed as a success, reused at any deeper limit with the child's
            // overflow inside (tests/overflow_cache.rs).
            fr.overflow |= e.overflow;
            return Ok(Got::Now(e.ans));
        }
        // Overflow (`stack_overflow_result`).
        if avail == 0 {
            if self.maybe_on {
                let depth = u32::try_from(self.frames.len()).unwrap_or(u32::MAX);
                let hit = LimitHit::Depth { depth, limit: self.limit };
                self.maybe.verdict(input, Verdict::Limit(hit));
                if let Some(n) = self.maybe.note(top) {
                    n.limit = Some(hit);
                }
            }
            self.frames.get_mut(top).ok_or_else(bad)?.overflow = true;
            return Ok(Got::Now(Some(self.resps.no_constraints(vars, Certainty::OverflowLimit, Via::None)?)));
        }
        self.push_frame(tys, snaps, probes, input, f.mode, avail, step)?;
        Ok(Got::Pushed)
    }

    fn merge<T: Tys, S: FactSource<T>>(&mut self, tys: &mut T, src: &mut S, top: usize) -> Result<Ans, Stop> {
        let bad = || SolveError::Malformed(crate::error::bad_pred());
        let &f = self.frames.get(top).ok_or_else(bad)?;
        self.merge_dones.clear();
        with alloc = self.alloc {
            self.merge_dones.try_extend_from_slice(self.dones.get(crate::index(f.dones_lo)..).ok_or_else(bad)?)
                .map_err(SolveError::Allocation)?;
        }
        let mut m = Merger { resps: &mut self.resps, vars: f.vars, bail: None };
        // Specialization between two impl candidates, a fact of the impls read like any other
        // (the frame's read list keeps it). Pull missing pairs in place so `filter_specialized_impls`
        // does not restart from `(0, 0)` on every miss (avoiding O(N^4) rescans).
        self.reads.lo = f.reads_lo;
        let reads = &mut self.reads;
        let dones = &mut self.merge_dones;
        let mut pulls = 0u32;
        let mut specializes = |a: Def, b: Def| -> Result<bool, Stop> {
            loop {
                match Ask::new(src.facts()).specializes(reads, a, b) {
                    Ok(v) => return Ok(v),
                    Err(Stop::Need(q)) if S::PULLS => {
                        if pulls >= MAX_PULLS {
                            return Err(Stop::Error(SolveError::Limit(Limit::Pulls)));
                        }
                        if !src.fill(tys, q) {
                            return Err(Stop::Need(q));
                        }
                        pulls += 1;
                    }
                    Err(e) => return Err(e),
                }
            }
        };
        let merged = match f.kind {
            Kind::Trait => match trait_goals::merge(&mut m, f.mode, &f.tstate, dones, &mut specializes) {
                Ok(Some((r, via))) => Ok(Some(m.with_via(r, via)?)),
                Ok(None) => Ok(None),
                Err(e) => Err(e),
            },
            Kind::Alias => crate::alias::merge(&mut m, f.mode, f.goal.pred, dones, &mut specializes),
            Kind::WellFormed | Kind::ForFields | Kind::HostEffect | Kind::Other(_) => m.merge_responses(dones).map_err(Stop::Error),
        };
        self.scratch.stats.pulls += u64::from(pulls);
        let ans = merged?;
        let bail = m.bail;
        if self.maybe_on {
            self.maybe_merged(top, ans, bail);
        }
        if let Some(t) = &mut self.trace {
            let verdict = ans.map(|r| (self.resps.certainty(r), !self.resps.is_identity(r)));
            t.merge(f.input, crate::error::row(self.merge_dones.len())?, verdict);
        }
        if E::ON {
            if let Some(r) = ans {
                self.note_choice(f.input, r)?;
            }
        }
        Ok(ans)
    }

    /// Records the frame's choice (witness.rs): of the candidates the merge kept (`merge_dones`,
    /// as it filtered them), those answering `Yes` with the merged response's words; the least
    /// by `witness::least`. Nothing is recorded for an answer other than `Yes`.
    fn note_choice(&mut self, input: u32, r: RespId) -> Result<(), Stop> {
        if self.resps.certainty(r) != Certainty::Yes {
            return Ok(());
        }
        let resps = &self.resps;
        let best = crate::witness::least(
            self.merge_dones
                .iter()
                .filter(|d| resps.certainty(d.resp) == Certainty::Yes && resps.equal(d.resp, r))
                .map(|d| Choice::of(&d.cand)),
        );
        if let Some(c) = best {
            self.emit.record(input, c)?;
        }
        Ok(())
    }

    fn ans_eq(&self, a: Ans, b: Ans) -> bool {
        match (a, b) {
            (None, None) => true,
            (Some(x), Some(y)) => self.resps.equal(x, y),
            (None, Some(_)) | (Some(_), None) => false,
        }
    }

    /// The search graph's pop (`SearchGraph::with_new_goal`'s tail): a cycle head reruns until
    /// its result is a fixpoint; the result is cached globally, or provisionally while it
    /// depends on heads still on the stack. `Some`: the root finished.
    fn finish<T: Tys>(
        &mut self,
        tys: &mut T,
        snaps: &mut CapVec<T::Snapshot>,
        probes: &mut CapVec<Option<T::Snapshot>>,
        top: usize,
        ans: Ans,
    ) -> Result<Option<Ans>, Stop> {
        let mut ans = match ans {
            Some(r) => Some(self.resps.keep(r)?),
            None => None,
        };
        let bad = || SolveError::Malformed(crate::error::bad_pred());
        let &f = self.frames.get(top).ok_or_else(bad)?;
        let top_id = crate::error::row(top)?;
        let mut heads = f.heads;
        heads.remove(top_id);
        let outer_head = heads.highest();
        if outer_head.is_some_and(|h| crate::index(h) >= top) {
            return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
        }
        let is_scc_root = outer_head.is_none();
        let mut reached = true;
        if f.used != 0 {
            for k in PathKind::ALL {
                if f.used & k.bit() == 0 {
                    continue;
                }
                let prev = match f.provisional {
                    Some(p) => p,
                    None => {
                        let i = self.initial(f.vars, k)?;
                        match i {
                            Some(r) => Some(self.resps.keep(r)?),
                            None => None,
                        }
                    }
                };
                if !self.ans_eq(prev, ans) {
                    reached = false;
                }
            }
        }
        // Only the outermost cycle root of an SCC (`heads` empty after removing `top`) drives
        // fixpoint reruns; inner cycle heads record their updated seed and defer rerunning to the
        // SCC root so N mutually recursive goals iterate in O(N) instead of O(2^N) (#2964).
        if is_scc_root && (!reached || f.scc_changed) {
            if f.iterations + 1 < FIXPOINT_STEP_LIMIT {
                self.scratch.stats.reruns += 1;
                self.inputs.drop_provisional(top_id);
                self.rerun(tys, snaps, probes, top, ans)?;
                return Ok(None);
            }
            // `fixpoint_overflow_result`: the SCC did not reach a simultaneous fixpoint within
            // `FIXPOINT_STEP_LIMIT` iterations.
            if self.maybe_on {
                self.maybe.verdict(f.input, Verdict::Limit(LimitHit::Fixpoint { reruns: FIXPOINT_STEP_LIMIT }));
            }
            let r = self.resps_no_constraints(f.vars, OVERFLOW)?;
            ans = Some(self.resps.keep(r)?);
        }
        // Whether the goal may be shared (share.rs, "WHAT IS SHARED"): asked of its decoded
        // goal while its terms are still in the arena, before the pop rolls them back.
        let share_why = if self.sharing && is_scc_root {
            // `start` has already entered the binder. Use the original count to
            // exclude bound projection inputs even if their body did not use it.
            let bound = *self.inputs.words_of(f.input).get(2)
                .ok_or(SolveError::Malformed(Malformed::Canonical { at: 2 }))?;
            let mut why = self.share_refusal(&*tys, Goal { bound, ..f.goal }, f.vars)?;
            if why.is_none() && f.vars == 1 && !self.share_projection_response(tys, ans)? {
                why = Some(Refuse::Local);
            }
            Some(why)
        } else {
            None
        };
        // Pop.
        if snaps.len() != self.frames.len() || probes.len() != self.frames.len() || top + 1 != self.frames.len() {
            return Err(bad().into());
        }
        if let Some(s) = probes.pop().ok_or_else(bad)? {
            self.rollback(tys, s);
        }
        self.rollback(tys, snaps.pop().ok_or_else(bad)?);
        self.frames.pop();
        *self.inputs.on_stack.get_mut(crate::index(f.input)).ok_or_else(bad)? = u32::MAX;
        self.cands.truncate(crate::index(f.cands_lo));
        self.dones.truncate(crate::index(f.dones_lo));
        self.goals.truncate(crate::index(f.goals_lo));
        self.origs.truncate(crate::index(f.vars_lo));
        self.resps.truncate_scratch(f.scratch_mark);
        // The frame's reads and nested goals are sets already (readlog.rs): the entry takes them
        // as they are, and they fold into the parent's below.
        let rl = crate::index(f.reads_lo);
        let nl = crate::index(f.nested_lo);
        if is_scc_root {
            if self.scratch.why_no && ans.is_some() {
                self.why.discard(f.input);
            }
            self.inputs.drop_provisional(top_id);
            self.inputs.drop_seeds(top_id);
            let (inputs, nested, reads) = (&mut self.inputs, self.nested_ids.from(nl), self.reads.seg.from(rl));
            let entry = inputs.insert(f.input, f.depth, f.overflow, ans, f.required_depth, nested, f.big, reads)?;
            // A FINAL result (no cycle head below it): put when the root ends. A cycle's
            // members other than its head finish provisional (the branch below) and are never
            // put; the head is the goal whose frame is lowest on the stack, so every worker
            // that enters the cycle at one goal puts that goal's answer, a function of it
            // alone (share.rs). A nested goal's overflow holds only at its depth: not put.
            if let Some(why) = share_why {
                let why = if why.is_none() && f.overflow && top != 0 { Some(Refuse::Overflow) } else { why };
                let [vars, local, const_holds, overflow, scope, full] = &mut self.share_refused_pending;
                match why {
                    Some(Refuse::Vars) => *vars += 1,
                    Some(Refuse::Local) => *local += 1,
                    Some(Refuse::ConstHolds) => *const_holds += 1,
                    Some(Refuse::Overflow) => *overflow += 1,
                    Some(Refuse::Scope) => *scope += 1,
                    Some(Refuse::Full) => *full += 1,
                    None => with alloc = self.alloc {
                        self.share_new.push(NewGoal { input: f.input, entry });
                    },
                }
            }
        } else if let Some(highest) = outer_head {
            self.scratch.stats.provisional += 1;
            let path = self.path_from(crate::index(highest), f.from_parent);
            if !reached {
                self.inputs.set_seed(f.input, highest, ans);
            }
            // Always rebase provisional entries depending on `top` onto `top`'s remaining outer
            // cycle heads so sibling branches under `highest` reuse them instead of re-solving
            // cyclic subtrees in O(N!) permutations (#2964). When `!reached`, `scc_changed`
            // propagates to the SCC root, which drops all provisional entries and reruns a clean
            // verification iteration using the updated seeds before accepting any final result.
            self.inputs.rebase_provisional(top_id, &heads, highest, path, f.overflow);
            self.inputs.push_at_depth(
                Prov { input: f.input, heads, highest, path, ans, overflow: f.overflow },
                f.depth,
                f.required_depth,
            );
        }
        if top == 0 {
            // The root's reads stay for `evaluate` to hand out; its nested goals are done with.
            self.nested_ids.truncate(nl);
            return Ok(Some(ans));
        }
        let p = top - 1;
        let pf = self.frames.get_mut(p).ok_or_else(bad)?;
        self.scratch.stats.reads_folded += crate::len64(self.reads.seg.len().checked_sub(rl).ok_or_else(bad)?);
        self.reads.seg.close(pf.reads_lo, f.reads_lo);
        self.reads.lo = pf.reads_lo;
        // WHICH NESTED GOALS (`update_parent_goal`: "once we've got goals which encountered
        // overflow or a cycle, we track all goals whose behavior may depend changed if they're
        // moved onto the stack"): this goal is kept in its parent's nested goals only when its
        // own are not empty (it met a cycle head, a provisional answer, or such an entry) or it
        // overflowed. A cycle-free goal's answer is the same with any goal on the stack: were a
        // goal of its subtree on the stack and asking it, that goal's own evaluation would have
        // met it as a cycle (evaluation is a function of the goal), so its subtree is not
        // cycle-free. Before, every goal below was kept: an entry with more than `MAX_NESTED`
        // applied only to an empty stack, and so did every entry above it, so a shared subtree
        // under two parents was solved again under each, 2^depth times (tempo
        // crates/consensus/src/follow/resolver/mod.rs `get_block`, `SolveError::Steps` at
        // depth 30; tests/cost.rs `cost_shared_wide_subtree_is_solved_once`).
        let depends = self.nested_ids.len() > nl || f.overflow || f.big;
        self.nested_ids.close(pf.nested_lo, f.nested_lo);
        if depends {
            self.nested_ids.push(pf.nested_lo, f.input)?;
        }
        pf.required_depth = pf.required_depth.max(f.required_depth.saturating_add(1));
        pf.overflow |= f.overflow;
        pf.big |= f.big;
        pf.heads.union(&heads);
        if !is_scc_root {
            pf.scc_changed |= f.scc_changed || !reached;
        }
        if !self.receive(tys, p, ans)? {
            self.nested_failed(tys, probes, p)?;
        }
        Ok(None)
    }

    fn resps_no_constraints(&mut self, vars: u32, c: Certainty) -> Result<RespId, SolveError> {
        self.resps.no_constraints(vars, c, Via::None)
    }

    /// Reruns a cycle head with its last result as the provisional one.
    ///
    /// Preserves the frame's accumulated `reads`, `nested_ids`, `required_depth`, `overflow`, and
    /// `big` monotonically across fixpoint iterations: when iteration `k` derives `ans` from a
    /// failing or deeper subgoal and iteration `k + 1` short-circuits earlier on `provisional =
    /// Some(ans)`, truncating those logs would publish a stabilized cached answer missing the fact
    /// dependencies and resource requirements that actually produced `ans`.
    fn rerun<T: Tys>(
        &mut self,
        tys: &mut T,
        snaps: &mut [T::Snapshot],
        probes: &mut [Option<T::Snapshot>],
        top: usize,
        ans: Ans,
    ) -> Result<(), Stop> {
        let bad = || SolveError::Malformed(crate::error::bad_pred());
        let snap = snaps.get_mut(top).ok_or_else(bad)?;
        if let Some(s) = probes.get_mut(top).ok_or_else(bad)?.take() {
            self.rollback(tys, s);
        }
        self.rollback(tys, *snap);
        *snap = tys.snapshot();
        let fr = self.frames.get_mut(top).ok_or_else(bad)?;
        self.cands.truncate(crate::index(fr.cands_lo));
        self.dones.truncate(crate::index(fr.dones_lo));
        self.goals.truncate(crate::index(fr.goals_lo));
        self.origs.truncate(crate::index(fr.vars_lo));
        self.reads.lo = fr.reads_lo;
        fr.provisional = Some(ans);
        fr.iterations += 1;
        fr.scc_changed = false;
        fr.used = 0;
        fr.heads = Heads::default();
        fr.impls_done = false;
        fr.tstate = trait_goals::State::NEW;
        fr.fgoals_hi = fr.goals_lo;
        fr.phase = Phase::Start;
        Ok(())
    }
}

/// The receiver shown by both failed and ambiguous nested-goal explanations.
fn parent_self_kind<T: Tys>(tys: &T, pred: Pred) -> Option<TyKind> {
    let receiver = match pred {
        Pred::Trait { args, .. } => {
            if args.len == 0 {
                return None;
            }
            tys.list_get(args, 0)
        }
        Pred::ForFields { container, .. } => container,
        Pred::Projection { .. } | Pred::NormalizesTo { .. } | Pred::TypeOutlives { .. }
        | Pred::RegionOutlives { .. } | Pred::WellFormed(_) | Pred::ConstEvaluatable(_)
        | Pred::Subtype { .. } | Pred::Coerce { .. } | Pred::DynCompatible(_) | Pred::HostEffect { .. }
        | Pred::ConstHolds { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => return None,
    };
    Some(tys.kind(tys.shallow_resolve(receiver)))
}

/// Calls `f` on every term of `p`.
fn pred_terms<T: Tys>(tys: &T, p: Pred, f: &mut impl FnMut(Ty) -> Result<(), SolveError>) -> Result<(), SolveError> {
    let list = |l: crate::term::List, f: &mut dyn FnMut(Ty) -> Result<(), SolveError>| -> Result<(), SolveError> {
        for i in 0..l.len {
            f(tys.list_get(l, i))?;
        }
        Ok(())
    };
    match p {
        Pred::Trait { args, .. } | Pred::HostEffect { args, .. } | Pred::ConstHolds { args, .. } => list(args, f),
        Pred::ForFields { container, args_after_self, .. } => {
            f(container)?;
            list(args_after_self, f)
        }
        Pred::Projection { alias: a, term: b }
        | Pred::NormalizesTo { alias: a, term: b }
        | Pred::TypeOutlives { ty: a, region: b }
        | Pred::RegionOutlives { a, b }
        | Pred::Subtype { a, b }
        | Pred::Coerce { a, b }
        | Pred::ConstArgHasType { ct: a, ty: b }
        | Pred::Eq { a, b } => {
            f(a)?;
            f(b)
        }
        Pred::WellFormed(t) | Pred::ConstEvaluatable(t) => f(t),
        Pred::DynCompatible(_) => Ok(()),
    }
}

/// Recheck the normalized term once. An unresolved or rigid result supplies
/// no evidence and must not recursively request the same normalization.
fn project_const<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, stage: u8, alias: Ty,
) -> Result<Step, Stop> {
    let stall = Step::Done(Certainty::Ambiguous);
    let TyKind::Alias(crate::term::Rigid::No, AliasKind::Const, item, args) = cx.kind(alias) else {
        return Ok(stall);
    };
    if stage != 0 || args.len == 0 {
        return Ok(stall);
    }
    let assoc = cx.assoc(item)?;
    if assoc.kind != crate::facts::AssocKind::Const || assoc.trait_.is_none() {
        return Ok(stall);
    }
    cand.b = cx.fresh(VarKind::Const)?;
    cx.add(GoalSource::NormalizeGoal, Pred::NormalizesTo { alias, term: cand.b })?;
    Ok(Step::Then(1))
}

/// The steps of [`Rule`].
fn step_other<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    let bad = || Stop::Error(SolveError::Malformed(crate::error::bad_pred()));
    let is_var = |k: TyKind| matches!(k, TyKind::Infer(v) if v.kind == VarKind::Ty);
    Ok(match rule {
        Rule::Outlives => Step::Done(Certainty::Yes),
        Rule::ConstArgHasType => {
            let Pred::ConstArgHasType { ct, ty } = cx.goal.pred else { return Err(bad()) };
            let ty = cx.resolve(ty);
            let ct = if stage == 0 { ct } else { cand.b };
            if crate::builtin::non_type(cx.kind(ty)) {
                return Ok(Step::No);
            }
            // Only a const-sorted placeholder can carry type evidence.
            let kind = cx.kind(ct);
            if kind != TyKind::Error && !crate::term::is_const(kind) {
                return Ok(Step::No);
            }
            match kind {
                TyKind::ConstValue(vt, _) => {
                    let ct_ty = cx.mk(match vt {
                        ValTy::Bool => TyKind::Bool,
                        ValTy::Char => TyKind::Char,
                        ValTy::Int(i) => TyKind::Int(i),
                        ValTy::Uint(u) => TyKind::Uint(u),
                        ValTy::Enum(d) => TyKind::Adt(d, List::EMPTY),
                    })?;
                    if cx.eq(ct_ty, ty)? { Step::Done(Certainty::Yes) } else { Step::No }
                }
                TyKind::Infer(_) => Step::Done(Certainty::Ambiguous),
                TyKind::ConstParam(_) | TyKind::Placeholder(..) | TyKind::Alias(_, AliasKind::Const, ..) => {
                    // The symbolic term carries no declared type. Use only evidence for
                    // this exact constant, without capturing another clause's binder.
                    let ct = cx.resolve(ct);
                    let mut declared: Option<Ty> = None;
                    for clause in cx.env {
                        if let Pred::ConstArgHasType { ct: subject, ty: known } = clause.pred {
                            if clause.bound == 0 && subject == ct {
                                if declared.is_some_and(|previous| previous != known) {
                                    return Ok(Step::Done(Certainty::Ambiguous));
                                }
                                declared = Some(known);
                            }
                        }
                    }
                    let Some(known) = declared else { return project_const(cx, cand, stage, ct) };
                    if cx.eq(known, ty)? { Step::Done(Certainty::Yes) } else { Step::No }
                }
                TyKind::Error => Step::Done(Certainty::Yes),
                TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
                | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
                | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
                | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
                | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
                | TyKind::Dynamic(..)
                | TyKind::Alias(_, AliasKind::Projection | AliasKind::Inherent | AliasKind::Opaque | AliasKind::Free, ..)
                | TyKind::Param(_) | TyKind::Bound(..) | TyKind::Canonical(_)
                | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
                | TyKind::RePlaceholder(..) | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => Step::No,
            }
        }
        Rule::Relate => {
            let (Pred::Subtype { a, b } | Pred::Coerce { a, b }) = cx.goal.pred else { return Err(bad()) };
            if is_var(cx.kind(a)) && is_var(cx.kind(b)) {
                Step::Done(Certainty::Ambiguous)
            } else if cx.eq(a, b)? {
                Step::Done(Certainty::Yes)
            } else {
                Step::No
            }
        }
        Rule::Eq => {
            let Pred::Eq { a, b } = cx.goal.pred else { return Err(bad()) };
            if cx.eq(a, b)? { Step::Done(Certainty::Yes) } else { Step::No }
        }
        Rule::ConstEvaluatable => {
            let Pred::ConstEvaluatable(t) = cx.goal.pred else { return Err(bad()) };
            let t = cx.resolve(if stage == 0 { t } else { cand.b });
            let kind = cx.kind(t);
            if matches!(kind, TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::Error) {
                Step::Done(Certainty::Yes)
            } else if crate::term::is_const(kind) && !matches!(kind, TyKind::Bound(..)) {
                project_const(cx, cand, stage, t)?
            } else {
                Step::No
            }
        }
        Rule::DynCompatible => {
            let Pred::DynCompatible(d) = cx.goal.pred else { return Err(bad()) };
            // An undecided verdict stops the goal (builtin.rs `dyn_compatible`), never No.
            if crate::builtin::dyn_compatible(cx, d)? { Step::Done(Certainty::Yes) } else { Step::No }
        }
        Rule::ConstHolds => {
            let Pred::ConstHolds { cond, args } = cx.goal.pred else { return Err(bad()) };
            const_holds(cx, cond, args)?
        }
        Rule::ForFieldsEnv => step_for_fields_env(cx, cand.n)?,
        Rule::ForFieldsStructural => step_for_fields_structural(cx, cand.a)?,
        Rule::HostEffectPassthrough => {
            if matches!(cx.kind(cand.a), TyKind::Error) {
                Step::Done(Certainty::Yes)
            } else if matches!(cx.kind(cand.a), TyKind::Infer(_)) {
                Step::Done(Certainty::Ambiguous)
            } else {
                return Err(bad());
            }
        }
        Rule::HostEffectEnv => {
            let Pred::HostEffect { args, .. } = cx.goal.pred else { return Err(bad()) };
            let Some(&clause) = cx.env.get(crate::index(cand.n)) else { return Err(bad()) };
            let Pred::HostEffect { args: mut cargs, .. } = clause.pred else { return Err(bad()) };
            if clause.bound > 0 {
                let with = cx.fresh_args(clause.bound)?;
                cargs = cx.map_list(cargs, &mut |cx, t| cx.instantiate_bound(t, with))?;
            }
            let normalized = host_effect_args(cx, args, cand.a)?;
            if cx.eq_lists(normalized, cargs)? { Step::Done(Certainty::Yes) } else { Step::No }
        }
        Rule::HostEffectImpl => {
            let Pred::HostEffect { trait_, args, constness } = cx.goal.pred else { return Err(bad()) };
            let Source::Impl(imp) = cand.source else { return Err(bad()) };
            let h = cx.impl_header(imp)?.for_trait(trait_)?;
            let vars = cx.fresh_impl_args_of(imp, &h)?;
            let impl_args = cx.import_list(h.portable, h.args, vars)?;
            let normalized = host_effect_args(cx, args, cand.a)?;
            if !cx.eq_lists(normalized, impl_args)? {
                return Ok(Step::No);
            }
            for (i, &w) in h.where_clauses.iter().enumerate() {
                let mut pred = cx.import_pred(h.portable, w, vars)?;
                if constness == Constness::Const {
                    if let Pred::HostEffect { constness: needed, .. } = &mut pred {
                        *needed = Constness::Const;
                    }
                }
                let bound = h.where_clause_bounds.get(i).copied().unwrap_or(0);
                cx.add_bound_from(GoalSource::ImplWhereBound, pred, bound, Reach::Clause(crate::error::row(i)?))?;
            }
            Step::Done(Certainty::Yes)
        }
    })
}

/// Both host-effect candidate sources must compare the normalized receiver.
fn host_effect_args<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, args: List, receiver: Ty) -> Result<List, Stop> {
    if args.len == 0 {
        return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
    }
    if cx.arg(args, 0) == receiver {
        return Ok(args);
    }
    let mut normalized = cx.list_small(args)?;
    let first = normalized.as_mut_slice().first_mut()
        .ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
    *first = receiver;
    cx.mk_list(normalized.as_slice())
}

fn assemble_host_effect<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    stage: u8,
    st: &mut trait_goals::State,
    out: &mut CapVec<Cand>,
) -> Result<AStep, Stop> {
    let bad = || Stop::Error(SolveError::Malformed(crate::error::bad_pred()));
    let Pred::HostEffect { trait_, args, constness } = cx.goal.pred else { return Err(bad()) };
    if stage == 0 {
        if !cx.trait_def(trait_)?.flags.has(TraitFlags::CONST) {
            return Ok(AStep::Done);
        }
        if args.len == 0 {
            return Err(bad());
        }
        let receiver = cx.resolve(cx.arg(args, 0));
        st.self_ty = receiver;
        if crate::alias::needs_normalizing(cx, receiver)? {
            st.self_ty = cx.fresh_ty()?;
            cx.add(GoalSource::NormalizeGoal, Pred::Projection { alias: receiver, term: st.self_ty })?;
            return Ok(AStep::Then(1));
        }
    }
    let receiver = cx.resolve(st.self_ty);
    if matches!(cx.kind(receiver), TyKind::Error | TyKind::Infer(_)) {
        let source = Source::Builtin(crate::assembly::BuiltinSource::Misc);
        let mut cand = Cand::new(source, CandRule::Other(Rule::HostEffectPassthrough));
        cand.a = receiver;
        cx.push_candidate(out, cand)?;
        return Ok(AStep::Done);
    }
    for (i, clause) in (0u32..).zip(cx.env.iter()) {
        if let Pred::HostEffect { trait_: ct, constness: cc, .. } = clause.pred {
            if ct == trait_ && (cc == Constness::Const || constness == Constness::Maybe) {
                let mut cand = Cand::new(Source::ParamEnv { global: false }, CandRule::Other(Rule::HostEffectEnv));
                cand.d = trait_;
                cand.n = i;
                cand.a = receiver;
                cx.push_candidate(out, cand)?;
            }
        }
    }
    if let Some(shape) = crate::object_shape::shape_of_ty(&*cx.tys, receiver) {
        for &imp in cx.impls(trait_, shape)?.impls {
            let h = cx.impl_header(imp)?.for_trait(trait_)?;
            if h.polarity == ImplPolarity::Positive && h.flags.has(ImplFlags::CONST) && !h.flags.has(ImplFlags::SCOPED) {
                let mut cand = Cand::new(Source::Impl(imp), CandRule::Other(Rule::HostEffectImpl));
                cand.d = imp;
                cand.a = receiver;
                cx.push_candidate(out, cand)?;
            }
        }
    }
    Ok(AStep::Done)
}

/// Assembles candidates for `Pred::ForFields { container, trait_, args_after_self }`:
/// stage 0 normalizes a non-rigid alias container via `Projection`; stage 1 emits one
/// `ParamEnv` candidate per matching `ForFields` assumption plus one structural candidate.
fn assemble_for_fields<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    stage: u8,
    st: &mut trait_goals::State,
    out: &mut CapVec<Cand>,
) -> Result<AStep, Stop> {
    let Pred::ForFields { container, trait_, .. } = cx.goal.pred else {
        return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
    };
    if stage == 0 {
        let container = cx.resolve(container);
        st.self_ty = container;
        if crate::alias::needs_normalizing(cx, container)? {
            let v = cx.fresh_ty()?;
            cx.add(GoalSource::NormalizeGoal, Pred::Projection { alias: container, term: v })?;
            st.self_ty = v;
            return Ok(AStep::Then(1));
        }
    }
    let container = cx.resolve(st.self_ty);
    // Step A: ParamEnv assumptions for the same trait.
    for (i, c) in (0u32..).zip(cx.env.iter()) {
        if matches!(c.pred, Pred::ForFields { trait_: env_tr, .. } if env_tr == trait_) {
            let mut cand = Cand::new(Source::ParamEnv { global: false }, CandRule::Other(Rule::ForFieldsEnv));
            cand.d = trait_;
            cand.n = i;
            cx.push_candidate(out, cand)?;
        }
    }
    // Steps B, C, D: structural decomposition of `container`.
    let mut cand = Cand::new(Source::Builtin(crate::assembly::BuiltinSource::Misc), CandRule::Other(Rule::ForFieldsStructural));
    cand.a = container;
    cand.d = trait_;
    cx.push_candidate(out, cand)?;
    Ok(AStep::Done)
}

/// Step A: match `Pred::ForFields` against param-env clause `idx`.
fn step_for_fields_env<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, idx: u32) -> Result<Step, Stop> {
    let bad = || Stop::Error(SolveError::Malformed(crate::error::bad_pred()));
    let Pred::ForFields { container, trait_, args_after_self } = cx.goal.pred else { return Err(bad()) };
    let Some(&clause) = usize::try_from(idx).ok().and_then(|i| cx.env.get(i)) else { return Err(bad()) };
    let Pred::ForFields { container: env_c, trait_: env_tr, args_after_self: env_args } = clause.pred else {
        return Err(bad());
    };
    if env_tr != trait_ {
        return Ok(Step::No);
    }
    let (env_c, env_args) = if clause.bound > 0 {
        let with = cx.fresh_args(clause.bound)?;
        let env_c = cx.instantiate_bound(env_c, with)?;
        let mut f = |cx: &mut Cx<'_, '_, T, F>, t: Ty| cx.instantiate_bound(t, with);
        let env_args = cx.map_list(env_args, &mut f)?;
        (env_c, env_args)
    } else {
        (env_c, env_args)
    };
    if !cx.eq(container, env_c)? || !cx.eq_lists(args_after_self, env_args)? {
        return Ok(Step::No);
    }
    Ok(Step::Done(Certainty::Yes))
}

/// Steps B, C, D: structurally prove `Pred::ForFields` over a concrete product type
/// (struct ADT, structural record, or tuple), stall on `TyKind::Infer`, and reject all
/// other types (including primitives, enums, unions, and unassumed generic params).
fn step_for_fields_structural<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, container: Ty) -> Result<Step, Stop> {
    let Pred::ForFields { trait_, args_after_self, .. } = cx.goal.pred else {
        return Err(Stop::Error(SolveError::Malformed(crate::error::bad_pred())));
    };
    let container = cx.resolve(container);
    match cx.tys.kind(container) {
        TyKind::Infer(_) => Ok(Step::Done(Certainty::Ambiguous)),
        TyKind::Error => Ok(Step::Done(Certainty::Yes)),
        TyKind::Adt(adt_def, adt_args) => {
            let adt = cx.adt(adt_def)?;
            if !adt.flags.has(crate::facts::AdtFlags::STRUCT) {
                return Ok(Step::No);
            }
            let mut fields = guard(CapVec::new(), cx.alloc);
            with alloc = cx.alloc { crate::builtin::adt_fields(cx, adt_def, adt_args, &mut fields.0) }?;
            add_for_fields_goals(cx, trait_, args_after_self, &fields.0, true)?;
            Ok(Step::Done(Certainty::Yes))
        }
        TyKind::Record(_, _, fields_list) => {
            let fields = cx.list_small(fields_list)?;
            add_for_fields_goals(cx, trait_, args_after_self, fields.as_slice(), false)?;
            Ok(Step::Done(Certainty::Yes))
        }
        TyKind::Tuple(elems_list) => {
            let elems = cx.list_small(elems_list)?;
            add_for_fields_goals(cx, trait_, args_after_self, elems.as_slice(), false)?;
            Ok(Step::Done(Certainty::Yes))
        }
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Union(_) | TyKind::Ref(..) | TyKind::OutRef(..)
        | TyKind::RawPtr(..) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Pat(..)
        | TyKind::Foreign(_) | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..)
        | TyKind::Coroutine(..) | TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(_)
        | TyKind::Placeholder(..) | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::ReStatic
        | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..)
        | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExTrait(..) | TyKind::ExProj(..)
        | TyKind::ExAuto(_) => Ok(Step::No),
    }
}

/// Adds `F_i: trait_<args_after_self...>` as an `ImplWhereBound` nested goal for every field `F_i`.
fn add_for_fields_goals<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    trait_: Def,
    args_after_self: crate::term::List,
    fields: &[Ty],
    is_adt: bool,
) -> Result<(), Stop> {
    let rest = cx.list_small(args_after_self)?;
    let rest = rest.as_slice();
    let len = rest.len().checked_add(1).ok_or(SolveError::Limit(Limit::Table))?;
    let mut args = crate::assembly::SmallTys::new_with_len(len, cx.alloc)?;
    let args = args.as_mut_slice();
    let bad = || SolveError::Malformed(crate::error::bad_pred());
    let (_, tail) = args.split_first_mut().ok_or_else(bad)?;
    tail.copy_from_slice(rest);
    for (i, &field_ty) in (0u32..).zip(fields.iter()) {
        *args.first_mut().ok_or_else(bad)? = field_ty;
        let list = cx.mk_list(args)?;
        let pred = Pred::Trait { trait_, args: list, polarity: Polarity::Positive };
        let reach = if is_adt { Reach::Field(i) } else { Reach::Element(i) };
        cx.add_from(GoalSource::ImplWhereBound, pred, reach)?;
    }
    Ok(())
}

/// `where const { COND }` at `args` (extensions.md, `where const`). The clause is a nested goal
/// of its impl, so `false` fails that impl's goal; it never sends selection elsewhere.
/// - Coherence: ambiguous, so a condition never proves two impls disjoint.
/// - An argument still an inference variable (or a non-rigid alias): ambiguous, a stall.
/// - An argument over a generic parameter, a placeholder or an opaque type: undecided for a
///   generic type, so the clause fails (never true, never stalled forever).
/// - Every argument ground: the world's answer; `Missing` is this goal's `Need`.
fn const_holds<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cond: Def, args: crate::term::List) -> Result<Step, Stop> {
    if cx.mode == TypingMode::Coherence {
        return Ok(Step::Done(Certainty::Ambiguous));
    }
    let mut v = cx.list_small(args)?;
    let v = v.as_mut_slice();
    let mut flags = 0u16;
    for t in v.iter_mut() {
        *t = cx.resolve_deep(*t)?;
        flags |= cx.tys.flags(*t).0;
    }
    let f = Flags(flags);
    if f.has(Flags::HAS_INFER | Flags::HAS_NON_RIGID_ALIAS) {
        return Ok(Step::Done(Certainty::Ambiguous));
    }
    // A type error is already a finding; the clause adds none of its own.
    if f.has(Flags::HAS_ERROR) {
        return Ok(Step::Done(Certainty::Yes));
    }
    if f.has(Flags::HAS_PARAM | Flags::HAS_PLACEHOLDER | Flags::HAS_BOUND | Flags::HAS_ALIAS | Flags::HAS_OPAQUE) {
        // The item's own clause, assumed in its param env, meets the same condition at the
        // same (hash-consed) arguments; nothing else decides it for a generic type.
        let assumed = cx.env.iter().any(|c| {
            let Pred::ConstHolds { cond: d, args: a } = c.pred else { return false };
            d == cond && a.len == args.len && (0..a.len).map(|i| cx.tys.list_get(a, i)).eq(v.iter().copied())
        });
        return Ok(if assumed { Step::Done(Certainty::Yes) } else { Step::No });
    }
    let list = cx.mk_list(v)?;
    Ok(match cx.const_holds(cond, list, v)? {
        crate::facts::ConstHolds::True => Step::Done(Certainty::Yes),
        crate::facts::ConstHolds::False | crate::facts::ConstHolds::Error => Step::No,
    })
}

/// The sort and shape of one argument of a refused goal.
fn arg_shape<T: Tys>(tys: &T, t: Ty) -> crate::error::ArgShape {
    use crate::error::ArgShape;
    let k = tys.kind(tys.shallow_resolve(t));
    match k {
        TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..) => ArgShape::Region,
        TyKind::Infer(v) if v.kind == VarKind::Region => ArgShape::Region,
        TyKind::Infer(v) if v.kind == VarKind::Const => ArgShape::Const,
        TyKind::Bound(..) | TyKind::Placeholder(..) if crate::term::is_const(k) => ArgShape::Const,
        TyKind::ConstValue(..) | TyKind::ConstParam(_) => ArgShape::Const,
        TyKind::Bound(..) | TyKind::Canonical(_) => ArgShape::Bound,
        TyKind::Alias(_, _, d, _) => ArgShape::Alias(d),
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
        | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
        | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
        | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
        | TyKind::Dynamic(..) | TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Infer(_)
        | TyKind::Error | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => match crate::term::shape_of_kind(k) {
            Some(s) => ArgShape::Ty(s),
            None => ArgShape::Var,
        },
    }
}

/// A goal's predicate summarised for `Malformed::Pred`: kind, item, first argument shapes.
fn bad_pred_of<T: Tys>(tys: &T, p: Pred) -> crate::error::BadPred {
    use crate::error::{BadPred, PredKind};
    let mut out = BadPred { kind: PredKind::Other, def: Def(0), args: [None; 4], n_args: 0 };
    let two = |out: &mut BadPred, kind: PredKind, a: Ty, b: Ty| {
        out.kind = kind;
        out.args = [Some(arg_shape(tys, a)), Some(arg_shape(tys, b)), None, None];
        out.n_args = 2;
    };
    let named = |out: &mut BadPred, kind: PredKind, def: Def, args: List| {
        out.kind = kind;
        out.def = def;
        out.n_args = args.len;
        for (i, slot) in (0..args.len).zip(out.args.iter_mut()) {
            *slot = Some(arg_shape(tys, tys.list_get(args, i)));
        }
    };
    match p {
        Pred::Trait { trait_, args, .. } => named(&mut out, PredKind::Trait, trait_, args),
        Pred::HostEffect { trait_, args, .. } => named(&mut out, PredKind::HostEffect, trait_, args),
        Pred::ConstHolds { cond, args } => named(&mut out, PredKind::ConstHolds, cond, args),
        Pred::ForFields { container, trait_, args_after_self } => {
            out.kind = PredKind::ForFields;
            out.def = trait_;
            out.n_args = args_after_self.len.saturating_add(1);
            out.args = [Some(arg_shape(tys, container)), None, None, None];
            for (i, slot) in (0..args_after_self.len).zip(out.args.iter_mut().skip(1)) {
                *slot = Some(arg_shape(tys, tys.list_get(args_after_self, i)));
            }
        }
        Pred::Projection { alias, term } => {
            two(&mut out, PredKind::Projection, alias, term);
            if let TyKind::Alias(_, _, d, _) = tys.kind(alias) {
                out.def = d;
            }
        }
        Pred::NormalizesTo { alias, term } => {
            two(&mut out, PredKind::NormalizesTo, alias, term);
            if let TyKind::Alias(_, _, d, _) = tys.kind(alias) {
                out.def = d;
            }
        }
        Pred::TypeOutlives { ty, region } => two(&mut out, PredKind::TypeOutlives, ty, region),
        Pred::RegionOutlives { a, b } => two(&mut out, PredKind::RegionOutlives, a, b),
        Pred::Subtype { a, b } => two(&mut out, PredKind::Subtype, a, b),
        Pred::Coerce { a, b } => two(&mut out, PredKind::Coerce, a, b),
        Pred::ConstArgHasType { ct, ty } => two(&mut out, PredKind::ConstArgHasType, ct, ty),
        Pred::Eq { a, b } => two(&mut out, PredKind::Other, a, b),
        Pred::WellFormed(t) | Pred::ConstEvaluatable(t) => {
            out.kind = if matches!(p, Pred::WellFormed(_)) { PredKind::WellFormed } else { PredKind::ConstEvaluatable };
            out.args = [Some(arg_shape(tys, t)), None, None, None];
            out.n_args = 1;
        }
        Pred::DynCompatible(d) => {
            out.kind = PredKind::DynCompatible;
            out.def = d;
        }
    }
    out
}

#[cfg(test)]
mod env_tests {
    use super::{Answer, Clause, Def, EnvId, Goal, Limit, MAX_ENV, Malformed, Pred, SolveError, Solver, Stop, TyKind, TypingMode, Vec};
    use crate::term::VarKind;
    use crate::testing::{tys::TestTys, world::World};
    use crate::tys::{Relate, Tys};

    #[test]
    fn unissued_environments_cannot_seed_future_cache_entries() -> Result<(), Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
        let mut reads = Vec::new_in(alloc);
        let r = tys.mk(TyKind::ReStatic)?;
        let pred = Pred::RegionOutlives { a: r, b: r };
        let goal = Goal { env: EnvId(0), pred, bound: 0 };
        assert_eq!(solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads), Ok(Answer::Yes));
        let future = Goal { env: EnvId(1), ..goal };
        assert!(matches!(
            solver.evaluate(&mut tys, &world, TypingMode::Analysis, future, &mut reads),
            Err(Stop::Error(SolveError::Malformed(Malformed::Canonical { at: 1 })))
        ));
        assert_eq!(solver.env(&mut tys, &world, &[Clause { pred, bound: 0 }], &mut reads), Ok(future.env));
        assert_eq!(solver.env(&mut tys, &world, &[], &mut reads), Ok(goal.env));
        assert_eq!(solver.evaluate(&mut tys, &world, TypingMode::Analysis, future, &mut reads), Ok(Answer::Yes));
        Ok(())
    }

    #[test]
    fn initial_environment_limit_counts_distinct_clauses() -> Result<(), Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
        let mut reads = Vec::new_in(alloc);
        let mut rows = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let clauses = &mut rows.0;
        with alloc = alloc {
            for i in 0..MAX_ENV {
                clauses.push(Clause { pred: Pred::DynCompatible(Def(u128::from(crate::len64(i)))), bound: 0 });
            }
            let duplicate = clauses[0];
            clauses.push(duplicate);
            let env = solver.env(&mut tys, &world, clauses, &mut reads)?;
            assert_eq!(solver.env_clauses(env).len(), MAX_ENV);
            clauses.push(Clause { pred: Pred::DynCompatible(Def(u128::from(crate::len64(MAX_ENV)))), bound: 0 });
        }
        assert_eq!(solver.env(&mut tys, &world, clauses, &mut reads), Err(Stop::Error(SolveError::Limit(Limit::Table))));
        Ok(())
    }

    #[test]
    fn ground_goals_do_not_share_body_local_assumptions() -> Result<(), Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
        let placeholder = tys.mk(TyKind::Placeholder(1, 0))?;
        let clause = Clause { pred: Pred::WellFormed(placeholder), bound: 0 };
        let env = solver.env(&mut tys, &world, &[clause], &mut Vec::new_in(alloc))?;
        let ty = tys.mk(TyKind::Bool)?;
        let goal = Goal { env, pred: Pred::WellFormed(ty), bound: 0 };
        assert!(matches!(solver.share_refusal(&tys, goal, 0), Ok(Some(super::Refuse::Local))));
        Ok(())
    }

    #[test]
    fn a_bound_inference_variable_is_not_an_immutable_environment() -> Result<(), Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
        let mut reads = Vec::new_in(alloc);
        let var = tys.fresh(VarKind::Ty)?;
        let ty = tys.mk(TyKind::Bool)?;
        let snapshot = tys.snapshot();
        assert!(tys.unify(var, ty, Relate::Structural, &mut Vec::new_in(alloc))?);
        let clause = Clause { pred: Pred::WellFormed(var), bound: 0 };
        assert!(matches!(
            solver.env(&mut tys, &world, &[clause], &mut reads),
            Err(Stop::Error(SolveError::Malformed(Malformed::Pred { .. })))
        ));
        tys.rollback_to(snapshot);
        let fixed = Clause { pred: Pred::WellFormed(ty), bound: 0 };
        let env = solver.env(&mut tys, &world, &[fixed], &mut reads)?;
        assert_eq!(solver.env_clauses(env), &[fixed]);
        Ok(())
    }
}

#[cfg(test)]
mod project_fresh_tests {
    use super::{EnvId, Goal, PlainPred, Pred, Solver, TypingMode, plain_key};
    use crate::term::{AliasKind, Def, Rigid, TyKind, VarKind};
    use crate::testing::tys::TestTys;
    use crate::tys::Tys;

    #[test]
    fn projection_learning_replays_only_the_equality_it_uses() -> Result<(), super::Stop> {
        use crate::facts::{Question, Read};
        use crate::term::{Certainty, List};
        use crate::testing::world::World;
        let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let mut tys = TestTys::new();
        let shared = tys.mk(TyKind::Bool)?;
        let mut key = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let identity = [u32::MAX, 0];
        let mut last = shared;
        for i in 1u128..=64 {
            let receiver = tys.mk(TyKind::Adt(Def(i), List::EMPTY))?;
            let args = tys.mk_list(&[receiver])?;
            let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(100), args))?;
            let term = if i <= 32 { receiver } else { shared };
            let goal = Goal { env: EnvId(0), pred: Pred::Projection { alias, term }, bound: 0 };
            let input = solver.input_of(&tys, TypingMode::Analysis, goal)?;
            solver.key_words(input, &mut key.0)?;
            let read = Read { question: Question::IsLocal(Def(i)), digest: 0 };
            solver.learn_projection(&world, &key.0, Certainty::Yes, &identity, &[read], 0);
            last = alias;
        }
        assert_eq!(solver.congruence_proofs.len(), 64);
        assert_eq!(solver.congruence_reads.len(), 64);
        assert_eq!(world.asked.get(), 0);

        // A stale exact equality must be replayed even if its predicate node was
        // found verbatim. The replacement evidence belongs to a fresh table.
        let current = solver.congruence_reads[63];
        solver.congruence_reads[63].digest = 1;
        solver.learn_projection(&world, &key.0, Certainty::Yes, &identity, &[current], 0);
        assert!(world.asked.get() > 0);
        assert_eq!(solver.congruence_reads.as_slice(), &[current]);

        // A conflicting output must never union bool and char via a stale alias.
        let term = tys.mk(TyKind::Char)?;
        let goal = Goal { env: EnvId(0), pred: Pred::Projection { alias: last, term }, bound: 0 };
        let input = solver.input_of(&tys, TypingMode::Analysis, goal)?;
        solver.key_words(input, &mut key.0)?;
        let generation = solver.congruence_generation;
        solver.learn_projection(&world, &key.0, Certainty::Yes, &identity, &[current], 0);
        assert_ne!(generation, solver.congruence_generation);
        assert_eq!(solver.congruence_proofs.len(), 1);
        Ok(())
    }

    #[test]
    fn returned_goals_spend_the_root_budget_even_without_frames() {
        let mut solver = Solver::new_in(blaze_own::testing::heap().alloc());
        let tys = TestTys::new();
        solver.returned_goals = super::MAX_STEPS;
        assert!(solver.check_steps(&tys).is_ok());
        solver.returned_goals += 1;
        assert!(matches!(solver.check_steps(&tys), Err(super::Stop::Error(super::SolveError::Steps { .. }))));
        solver.steps_at = solver.steps_now();
        assert!(solver.check_steps(&tys).is_ok());
    }

    #[test]
    fn a_foreign_marker_byte_cannot_replace_the_local_proof() -> Result<(), super::SolveError> {
        use crate::term::{Lang, MarkerTrait, Polarity};
        let mut solver = Solver::new_in(blaze_own::testing::heap().alloc());
        let mut tys = TestTys::new();
        let ty = tys.mk(TyKind::Bool)?;
        let args = tys.mk_list(&[ty])?;
        solver.langs.state[Lang::Copy.index()] = Some(Some(Def(7)));
        let goal = Goal {
            env: EnvId(0), bound: 0,
            pred: Pred::Trait { trait_: Def(7), args, polarity: Polarity::Positive },
        };
        let Some(key) = solver.marker_of(&tys, TypingMode::Analysis, goal) else { panic!("expected ground marker") };
        solver.remember_marker(&mut tys, key, super::Answer::No, 0);
        assert_eq!(solver.fast_path(&tys, TypingMode::Analysis, goal, None), Ok(Some(super::Answer::No)));
        let changed = tys.markers(ty).with(MarkerTrait::Copy, true);
        tys.set_markers(ty, changed);
        assert_eq!(solver.fast_path(&tys, TypingMode::Analysis, goal, None), Ok(None));
        Ok(())
    }

    #[test]
    fn ground_projection_with_fresh_var_hits_plain_memo() {
        let mut tys = TestTys::new();
        let Ok(bool_ty) = tys.mk(TyKind::Bool) else { panic!("mk bool failed") };
        let Ok(args) = tys.mk_list(&[bool_ty]) else { panic!("mk_list failed") };
        let Ok(alias) = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(7), args)) else { panic!("mk alias failed") };
        let Ok(v1) = tys.fresh(VarKind::Ty) else { panic!("fresh v1 failed") };
        let Ok(v2) = tys.fresh(VarKind::Ty) else { panic!("fresh v2 failed") };
        let Ok(vc) = tys.fresh(VarKind::Const) else { panic!("fresh vc failed") };

        let g1 = Goal { env: EnvId(0), pred: Pred::Projection { alias, term: v1 }, bound: 0 };
        let g2 = Goal { env: EnvId(0), pred: Pred::Projection { alias, term: v2 }, bound: 0 };
        let g_const = Goal { env: EnvId(0), pred: Pred::Projection { alias, term: vc }, bound: 0 };
        let g_env1 = Goal { env: EnvId(1), pred: Pred::Projection { alias, term: v2 }, bound: 0 };

        let Ok(Some((k1, o1))) = plain_key(&tys, TypingMode::Analysis, g1) else { panic!("expected ProjectFresh key for g1") };
        let Ok(Some((k2, o2))) = plain_key(&tys, TypingMode::Analysis, g2) else { panic!("expected ProjectFresh key for g2") };
        let Ok(Some((kc, oc))) = plain_key(&tys, TypingMode::Analysis, g_const) else { panic!("expected ProjectFresh key for g_const") };
        let Ok(Some((ke, _))) = plain_key(&tys, TypingMode::Analysis, g_env1) else { panic!("expected ProjectFresh key for g_env1") };

        assert!(k1 == k2);
        assert!(matches!(k1.pred, PlainPred::ProjectFresh(_, VarKind::Ty)));
        assert_eq!(o1, Some(v1));
        assert_eq!(o2, Some(v2));
        assert!(k1 != kc);
        assert_eq!(oc, Some(vc));
        assert!(k1 != ke);

        let alloc = blaze_own::testing::heap().alloc();
        let mut solver = Solver::new_in(alloc);
        let Ok(in1) = solver.input_of(&tys, TypingMode::Analysis, g1) else { panic!("input_of g1 failed") };
        assert_eq!(solver.canon.orig.as_slice(), &[v1]);
        let skipped_before = solver.scratch.stats.canon_skipped;
        let Ok(in2) = solver.input_of(&tys, TypingMode::Analysis, g2) else { panic!("input_of g2 failed") };
        assert_eq!(in1, in2);
        assert_eq!(solver.canon.orig.as_slice(), &[v2]);
        assert_eq!(solver.scratch.stats.canon_skipped, skipped_before + 1);

        // Non-ground alias (contains an infer var) must never enter the plain memo.
        let Ok(v_arg) = tys.fresh(VarKind::Ty) else { panic!("fresh v_arg failed") };
        let Ok(ng_args) = tys.mk_list(&[v_arg]) else { panic!("mk_list ng failed") };
        let Ok(ng_alias) = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, Def(7), ng_args)) else { panic!("mk ng_alias failed") };
        let g_ng = Goal { env: EnvId(0), pred: Pred::Projection { alias: ng_alias, term: v1 }, bound: 0 };
        let Ok(ng_key) = plain_key(&tys, TypingMode::Analysis, g_ng) else { panic!("plain_key ng failed") };
        assert!(ng_key.is_none());
    }
}
