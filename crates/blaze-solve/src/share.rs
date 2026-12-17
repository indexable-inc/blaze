//! Trait goals shared by every body of a request (runtime.md design points 5 and 6, plan row
//! A4): a goal is solved once a request and every other body that asks it reads the answer.
//!
//! THE TABLE is the caller's ([`GoalShare`]): one request-wide concurrent map that this crate
//! never sees (it stays sans-IO and `no_std`); the solver is handed it through its fact source
//! ([`crate::facts::Source::goals`]) and the table hands the solver the request's options
//! ([`GoalShare::opts`]: the audit, and the planted bug of the controls).
//!
//! THE KEY ([`GoalKey`]) is the digest of words that are the goal's whole identity: the
//! solver's code id ([`SOLVER_CODE_ID`]), the recursion limit, the typing mode, the binder's
//! bound count, the canonical words of the goal's elaborated parameter environment (its
//! where-clauses in scope: a goal under `T: Clone` is another key than the goal without it)
//! and the goal's canonical predicate. The words go with the digest, so a table that meets two
//! goals under one digest refuses by type ([`ShareRefused::Collision`], rule 21).
//!
//! WHAT IS SHARED (the exact condition, eval.rs `share_refusal`): a goal finished with no cycle
//! head below it (the search graph's final results, the ones its own global cache keeps: a
//! non-root member of a cycle is provisional and never put), whose canonical input has NO
//! canonical variable, except a projection with a ground alias and environment and one
//! type variable in the output slot. Its response must carry one self-contained ground value
//! and no deferred goals. Applying the canonical response binds the hit's own output variable.
//! Other shared inputs contain no
//! placeholder (its universe numbers are the solver's state), no closure and no coroutine (the
//! body's own items, whose facts are the body's), no error and no canonical term; a nested
//! goal's overflow result (valid only at the depth it met) and a goal that read a `where const`
//! condition (its question names arena terms) are not put either. Each refusal is counted by
//! reason in `Stats`.
//!
//! THE VALUE ([`SharedGoal`]) is the goal's canonical answer (certainty, how a trait goal was
//! proven, the response's words; or no solution), the depth it required, whether it
//! overflowed, and its READ LIST: every fact the solve pulled (impl buckets by trait and shape,
//! trait definitions, headers, ..) with the digest each answered, and that list's digest.
//!
//! THE SCOPE. Which impls exist is part of an answer, and bodies of one request are checked in
//! different crates' scopes. The key does not name the scope; the READER checks the entry's
//! read list against its own facts before it takes the answer (eval.rs `share_replay`): every
//! question asked again of the body's facts, each digest compared. An entry whose list holds a
//! digest the body's facts answer otherwise is not taken (`shared_refused_scope`) and the goal
//! is solved in the body. So a shared answer is a function of its key and of the facts its
//! list names, which is what a record valid by its read list is (rule 77).
//!
//! A HIT IS ONE READ ([`GoalHit`]): the solver lists each goal it took with its key and its
//! read digest, for the body's result to name as one cell. TODAY (this piece) a hit ALSO
//! appends the goal's own reads to the body's list, as solving it in the body would, so the
//! engine's invalidation is unchanged; [`ShareOpts::one_read_only`] (tests only, until the
//! engine keeps goals as records with their own rows) records the one read alone.

use core::hash::{Hash, Hasher};
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_hash::Fnv1a64;
use blaze_hash::cap::{OrderMap, Set};
use blaze_own::cap::{Arc, CompactVec, Vec as CapVec};
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc, Vec};

use crate::DbspSolveStats;
use crate::assembly::{Goal, Via};
use crate::dbsp_impls::{DbspImplIndex, DbspPlant, ImplChange, ZSetError};
use crate::error::{BadPred, Stop};
use crate::eval::{Answer, Solver};
use crate::facts::{
    AdtDef, AssocDef, ConstHolds, Facts, Fetch, FnSigDef, ImplHeader, ImplSet, OpaqueDef, Question,
    Read, Seal, Source, TraitDef,
};
use crate::guarded::{Guarded, guard};
use crate::term::{Certainty, Def, Lang, Shape, Ty, TypingMode};
use crate::tys::Tys;
use crate::witness::Emit;

/// The solver's code id in every shared key: bumped with any change to what a goal answers or
/// to the key's layout, so a table never serves an answer of other rules (rule 52).
pub const SOLVER_CODE_ID: u32 = 3;

/// The most words a shared key holds (rule 18): an environment and a goal of
/// `canon::MAX_WORDS` each.
pub const MOST_KEY_WORDS: usize = 2 * crate::canon::MAX_WORDS + 8;

/// How a shared goal hit's read list is replayed into the asking body (rule 78, rule 85).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ReplayMode {
    /// Cross-scope table: every read of a hit is verified against the asking body's facts and
    /// refused with [`Refuse::Scope`] if any digest differs.
    #[default]
    Standard,
    /// Group-scoped table: every body using the table shares one crate scope and immutable
    /// records; reads are replayed through the body's fact cache and group shared facts with
    /// per-body deduplication.
    SameScope,
}

/// The request's sharing options, the table's to give ([`GoalShare::opts`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShareOpts {
    /// THE AUDIT (runtime.md point 6): every hit is also solved afresh in the body and the two
    /// are compared (the answer's words, the entry's read digest, and the reads the hit would
    /// have recorded); a difference is [`ShareError::Audit`] naming the goal. Off by default.
    pub audit: bool,
    /// A hit records only its one goal read ([`GoalHit`]) and none of the goal's own reads: the
    /// form the engine takes once goals are records with their own rows. Off (and only for
    /// tests) while the engine invalidates a body by its own read list alone.
    pub one_read_only: bool,
    /// How hits replay their read lists into the asking body ([`ReplayMode::Standard`] by
    /// default so cross-crate tables are unchanged).
    pub replay: ReplayMode,
    /// PLANTED BUG, tests only: a hit returns the answer and records NO read, neither the
    /// goal's nor its own. The audit and the read-set controls must catch it.
    #[doc(hidden)]
    pub plant_hit_without_read: bool,
}

/// A shared goal's key: the digest of its words, and the words (module docs, "THE KEY").
#[derive(Clone, Copy, Debug)]
pub struct GoalKey<'k> {
    pub digest: u128,
    pub words: &'k [u32],
}

/// A shared answer: a response's certainty, how a trait goal was proven, and its canonical
/// words (canon.rs `Responses`: `[nvals]` and the values, then the goals handed back).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedAns<'v> {
    pub certainty: Certainty,
    pub via: Via,
    pub words: &'v [u32],
}

/// A shared goal's entry (module docs, "THE VALUE"). `ans` is `None` for no solution.
#[derive(Clone, Copy, Debug)]
pub struct SharedGoal<'v> {
    pub ans: Option<SharedAns<'v>>,
    pub required_depth: u32,
    pub overflow: bool,
    /// The goal's reads, sorted and each once.
    pub reads: &'v [Read],
    /// [`reads_digest`] of `reads`.
    pub reads_digest: u64,
}

/// Why the table did not take or give an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShareRefused {
    /// Two goals' words under one digest (rule 21): a refusal by type, never a wrong answer.
    Collision { digest: u128 },
    /// The table holds its most entries (rule 18): the goal stays the body's.
    Full { most: usize },
}

/// The request's table of shared goals (module docs). Implemented beside the body task
/// (blaze-ladder front2 tables/goals.rs); a test's table in this crate's tests.
pub trait GoalShare: Sync {
    /// The request's sharing options.
    fn opts(&self) -> ShareOpts;
    /// Calls `see` with the entry of `key` when the table holds one: `Ok(true)`. An entry of
    /// other words under `key.digest` is `Err(Collision)`.
    fn get(&self, key: GoalKey<'_>, see: &mut dyn FnMut(SharedGoal<'_>)) -> Result<bool, ShareRefused>;
    /// Whether the table already holds an entry under `key` (fast existence check before
    /// sorting and hashing a finished goal's read list). An entry of other words under
    /// `key.digest` is `Err(Collision)`. Default returns `Ok(false)`.
    fn contains(&self, key: GoalKey<'_>) -> Result<bool, ShareRefused> {
        let _ = key;
        Ok(false)
    }
    /// Puts `goal` under `key` unless an entry is there: `Ok(true)` when this put made it,
    /// `Ok(false)` when one was there (the first put stays: equal by the key, rule 25).
    fn put(&self, key: GoalKey<'_>, goal: SharedGoal<'_>) -> Result<bool, ShareRefused>;
}

/// A goal a body took from the table: the one read its result names (a cell named by the
/// goal's key, its digest the goal's read digest).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GoalHit {
    pub key: u128,
    pub reads_digest: u64,
}

/// Why a goal was not shared, each counted in `Stats` (`shared_refused_*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refuse {
    /// Its canonical input has a canonical variable.
    Vars,
    /// A placeholder, a closure, a coroutine, an error or a canonical term in the goal.
    Local,
    /// It read a `where const` condition.
    ConstHolds,
    /// A nested goal's overflow result.
    Overflow,
    /// An entry's read answered otherwise in this body's facts.
    Scope,
    /// The table was full.
    Full,
}

/// What the audit found unequal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuditMiss {
    /// The answers (certainty, how proven, or the response's words).
    Answer,
    /// The entry's read digest and the fresh solve's.
    EntryReads,
    /// The reads the hit recorded and the fresh solve's (the planted hit without its read).
    HitReads,
}

/// The sharing's own failures (`SolveError::Share`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShareError {
    /// The audit solved a hit afresh and it answered otherwise (`what`): the goal, by its
    /// refusal's shape, and its key's digest.
    Audit { goal: BadPred, key: u128, what: AuditMiss },
    /// Two goals' words under one digest ([`ShareRefused::Collision`]).
    Collision { digest: u128 },
    /// An entry held a read that cannot be asked again (a `where const` condition, whose
    /// question names arena terms): the put refuses such goals, so a table that gives one is
    /// not this crate's.
    Unreplayable,
}

/// The digest of a key's words: two independent 64-bit FNV passes, each finished with a mix.
pub fn key_digest(words: &[u32]) -> u128 {
    let lo = crate::search::hash_words(words);
    let mut h: u64 = 0x6c62_272e_07bb_0142;
    for &x in words {
        h = (h ^ u64::from(x)).wrapping_mul(0x0000_0100_0000_01b3).rotate_left(5);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    (u128::from(h) << 64) | u128::from(lo)
}

/// The digest of a read list, sorted and each once: its length, then each read as its derived
/// `Hash` writes it through blaze-hash's [`Fnv1a64`] (every integer little-endian at a fixed
/// width, so the digest holds nothing of the machine: rule 25), then the final mix.
pub fn reads_digest(reads: &[Read]) -> u64 {
    let mut h = Fnv1a64::new();
    h.write_u64(crate::len64(reads.len()));
    for r in reads {
        r.hash(&mut h);
    }
    crate::search::finish_mix(h.get())
}

/// An entry as the solver copies it out of the table ([`GoalShare::get`]'s `see`), in the
/// solver's allocator.
#[blaze::linear]
pub(crate) struct Taken {
    pub ans: Option<(Certainty, Via)>,
    pub words: CapVec<u32>,
    pub reads: CapVec<Read>,
    pub required_depth: u32,
    pub overflow: bool,
    pub reads_digest: u64,
}

impl<'a> DropWith<Alloc<'a>> for Taken {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { words, reads, .. } = self;
        words.drop_with(alloc);
        reads.drop_with(alloc);
    }
}

impl Taken {
    pub fn new() -> Self {
        Self { ans: None, words: CapVec::new(), reads: CapVec::new(), required_depth: 0, overflow: false, reads_digest: 0 }
    }

    pub fn clear(&mut self) {
        self.ans = None;
        self.words.clear();
        self.reads.clear();
        self.required_depth = 0;
        self.overflow = false;
        self.reads_digest = 0;
    }

    pub fn fill(&mut self, g: SharedGoal<'_>) using alloc: Alloc<'_> {
        self.clear();
        if let Some(a) = g.ans {
            self.ans = Some((a.certainty, a.via));
            self.words.extend_from_slice(a.words);
        }
        self.reads.extend_from_slice(g.reads);
        self.required_depth = g.required_depth;
        self.overflow = g.overflow;
        self.reads_digest = g.reads_digest;
    }
}

/// What the audit keeps of a hit to compare with the fresh solve (eval.rs `share_after`).
pub(crate) struct Audit<'a> {
    pub key: u128,
    pub ans: Option<(Certainty, Via)>,
    pub words: Guarded<'a, CapVec<u32>>,
    pub reads_digest: u64,
    /// [`reads_digest`] of what the hit would have recorded.
    pub hit_reads: u64,
}

/// A goal a root's solve finished with a final result, waiting to be put when the root ends
/// (eval.rs `finish` pushes, `share_after` puts).
#[derive(Clone, Copy, Debug)]
pub(crate) struct NewGoal {
    pub input: u32,
    pub entry: crate::search::Entry,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<NewGoal>() == 36);

/// An impl relation and shared goal cache for one incremental fact scope.
///
/// The caller seeds the index with the scope's impls and supplies the corresponding headers
/// through `facts`. Between solves, apply each header change as a retraction of the old row and
/// an insertion of the new one. Within a solve, both sources describe the same immutable facts.
/// The storage capability supplied at construction owns the index and shared answers.
pub struct DbspSolverState<'a> {
    cache: Guarded<'a, DbspCache<'a>>,
    epoch: Option<Guarded<'a, Arc<AtomicU64>>>,
    stats: DbspSolveStats,
}

#[blaze::linear]
struct DbspCache<'a> {
    index: DbspImplIndex<'a>,
    goals: DbspGoalTable<'a>,
}

impl<'a> DbspSolverState<'a> {
    pub fn new_in(storage: SharedAlloc<'a>) -> Self {
        let cache = DbspCache {
            index: DbspImplIndex::new(),
            goals: DbspGoalTable { entries: OrderMap::new(), storage },
        };
        Self { cache: guard(cache, storage.local()), epoch: None, stats: DbspSolveStats::default() }
    }

    pub fn index(&self) -> &DbspImplIndex<'a> {
        &self.cache.0.index
    }

    pub fn stats(&self) -> DbspSolveStats {
        self.stats
    }

    /// Integrate one batch and evict every shared answer reached through the changed buckets.
    /// Release the returned set with the allocator passed to [`Self::new_in`].
    pub fn apply_impl_delta(&mut self, delta: &[ImplChange]) -> Result<Set<u128>, ZSetError> {
        self.apply_impl_delta_with_plant(delta, DbspPlant::None)
    }

    /// The same transaction with an explicitly selected simulation plant.
    pub fn apply_impl_delta_with_plant(
        &mut self,
        delta: &[ImplChange],
        plant: DbspPlant,
    ) -> Result<Set<u128>, ZSetError> {
        let storage = self.cache.1;
        let before = self.stats.delta_impls_applied;
        let cache = &mut self.cache.0;
        let invalidated = with alloc = storage {
            cache.index.apply_impl_delta_with_plant(delta, plant, &mut self.stats)
        }?;
        if self.stats.delta_impls_applied != before {
            if let Some(epoch) = &self.epoch {
                epoch.0.store(self.stats.delta_impls_applied, Ordering::Relaxed);
            }
        }
        for digest in invalidated.iter() {
            let _ = cache.goals.entries.swap_remove(digest);
        }
        Ok(invalidated)
    }

    /// Run the normal solver with the indexed impl buckets and shared cache of this scope.
    /// Other facts, including impl headers, are read from `facts`.
    pub fn evaluate<'s, T: Tys, F: Facts, E: Emit>(
        &mut self,
        solver: &mut Solver<'s, E>,
        tys: &mut T,
        facts: &F,
        mode: TypingMode,
        goal: Goal,
        reads: &mut Vec<Read, Alloc<'s>>,
    ) -> Result<Answer, Stop>
    where
        'a: 's,
    {
        let storage = self.cache.1;
        let revision = self.stats.delta_impls_applied;
        let epoch = self.epoch.get_or_insert_with(|| {
            let epoch = with alloc = storage { Arc::new(AtomicU64::new(revision)) };
            guard(epoch, storage)
        });
        let mut source = DbspSource { base: facts, cache: &mut self.cache };
        solver.evaluate_dbsp(tys, &mut source, mode, goal, reads, &epoch.0, storage, &mut self.stats)
    }
}

impl<'a> DropWith<Alloc<'a>> for DbspCache<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { index, goals } = self;
        index.drop_with(alloc);
        goals.drop_with(alloc);
    }
}

const DBSP_MAX_GOALS: usize = 1 << 21;

#[blaze::linear]
struct OwnedGoal {
    words: CompactVec<u32>,
    reads: CompactVec<Read>,
    key_len: usize,
    ans: Option<(Certainty, Via)>,
    required_depth: u32,
    overflow: bool,
    reads_digest: u64,
}

impl OwnedGoal {
    fn empty() -> Self {
        Self {
            words: CompactVec::new(),
            reads: CompactVec::new(),
            key_len: 0,
            ans: None,
            required_depth: 0,
            overflow: false,
            reads_digest: 0,
        }
    }

    fn copy(key: GoalKey<'_>, goal: SharedGoal<'_>) -> Self using alloc: Alloc<'_> {
        let mut entry = LinearGuard::new(Self::empty(), move |entry: Self| entry.drop_with(alloc));
        entry.words.extend_from_slice(key.words);
        if let Some(ans) = goal.ans {
            entry.words.extend_from_slice(ans.words);
        }
        entry.reads.extend_from_slice(goal.reads);
        entry.key_len = key.words.len();
        entry.ans = goal.ans.map(|ans| (ans.certainty, ans.via));
        entry.required_depth = goal.required_depth;
        entry.overflow = goal.overflow;
        entry.reads_digest = goal.reads_digest;
        LinearGuard::dismiss(entry)
    }

    fn borrowed(&self, key: GoalKey<'_>) -> Result<SharedGoal<'_>, ShareRefused> {
        if self.words.get(..self.key_len) != Some(key.words) {
            return Err(ShareRefused::Collision { digest: key.digest });
        }
        let words = self.words.get(self.key_len..).ok_or(ShareRefused::Collision { digest: key.digest })?;
        Ok(SharedGoal {
            ans: self.ans.map(|(certainty, via)| SharedAns {
                certainty,
                via,
                words,
            }),
            required_depth: self.required_depth,
            overflow: self.overflow,
            reads: self.reads.as_slice(),
            reads_digest: self.reads_digest,
        })
    }
}

impl<'a> DropWith<Alloc<'a>> for OwnedGoal {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { words, reads, .. } = self;
        words.drop_with(alloc);
        reads.drop_with(alloc);
    }
}

type GuardedGoal<'a> = LinearGuard<
    (OwnedGoal, SharedAlloc<'a>),
    for<'b> fn((OwnedGoal, SharedAlloc<'b>)),
>;

fn release_goal(#[blaze::consumes] (goal, storage): (OwnedGoal, SharedAlloc<'_>)) {
    goal.drop_with(storage.local());
}

#[blaze::linear]
struct DbspGoalTable<'storage> {
    entries: OrderMap<u128, GuardedGoal<'storage>>,
    storage: SharedAlloc<'storage>,
}

impl<'storage> DbspGoalTable<'storage> {
    fn checked(&self, key: GoalKey<'_>) -> Result<Option<SharedGoal<'_>>, ShareRefused> {
        let Some(entry) = self.entries.get(&key.digest) else { return Ok(None) };
        entry.0.borrowed(key).map(Some)
    }

    fn record(
        &mut self,
        index: &mut DbspImplIndex<'storage>,
        key: GoalKey<'_>,
        goal: SharedGoal<'_>,
    ) -> Result<bool, ShareRefused> using alloc: Alloc<'storage> {
        if self.contains(key)? {
            return Ok(false);
        }
        if self.entries.len() >= DBSP_MAX_GOALS {
            return Err(ShareRefused::Full { most: DBSP_MAX_GOALS });
        }
        let owned = with alloc = self.storage.local() { OwnedGoal::copy(key, goal) };
        let release: for<'a> fn((OwnedGoal, SharedAlloc<'a>)) = release_goal;
        let entry = LinearGuard::new((owned, self.storage), release);
        self.entries.reserve(1);
        index.record_goal(key.digest, goal.reads);
        drop(self.entries.insert(key.digest, entry));
        Ok(true)
    }
}

impl GoalShare for DbspGoalTable<'_> {
    fn opts(&self) -> ShareOpts {
        ShareOpts::default()
    }

    fn get(&self, key: GoalKey<'_>, see: &mut dyn FnMut(SharedGoal<'_>)) -> Result<bool, ShareRefused> {
        let Some(entry) = self.checked(key)? else { return Ok(false) };
        see(entry);
        Ok(true)
    }

    fn contains(&self, key: GoalKey<'_>) -> Result<bool, ShareRefused> {
        Ok(self.checked(key)?.is_some())
    }

    fn put(&self, key: GoalKey<'_>, _goal: SharedGoal<'_>) -> Result<bool, ShareRefused> {
        // This view can observe existing entries. The source owns the mutable write path
        // because a write must also register the entry's reverse read dependencies.
        if self.contains(key)? { Ok(false) } else { Err(ShareRefused::Full { most: self.entries.len() }) }
    }
}

impl<'a> DropWith<Alloc<'a>> for DbspGoalTable<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.entries.drop_with(alloc);
    }
}

struct DbspSource<'s, 'a, F> {
    base: &'s F,
    cache: &'s mut Guarded<'a, DbspCache<'a>>,
}

impl<T: Tys, F: Facts> Source<T> for DbspSource<'_, '_, F> {
    type Facts = Self;
    const PULLS: bool = false;

    fn facts(&self) -> &Self::Facts {
        self
    }

    fn fill(&mut self, _tys: &mut T, _question: Question) -> bool {
        false
    }

    fn goals(&self) -> Option<&dyn GoalShare> {
        Some(&self.cache.0.goals)
    }

    fn put_shared_goal(&mut self, key: GoalKey<'_>, goal: SharedGoal<'_>) -> Result<bool, ShareRefused> {
        let storage = self.cache.1;
        let cache = &mut self.cache.0;
        with alloc = storage { cache.goals.record(&mut cache.index, key, goal) }
    }

    fn forget_stale_shared_goal(&mut self, digest: u128) {
        let storage = self.cache.1;
        let cache = &mut self.cache.0;
        if cache.goals.entries.swap_remove(&digest).is_some() {
            with alloc = storage { cache.index.retract_goal(digest) };
        }
    }
}

impl<F: Facts> Facts for DbspSource<'_, '_, F> {
    fn trait_def(&self, seal: Seal, t: Def) -> Fetch<TraitDef<'_>> {
        self.base.trait_def(seal, t)
    }

    fn impls(&self, seal: Seal, t: Def, shape: Shape) -> Fetch<ImplSet<'_>> {
        let index = &self.cache.0.index;
        if !index.has_trait_rows(t) {
            self.base.trait_def(seal, t)?;
        }
        Ok(index.bucket_impls(t, shape))
    }

    fn impl_header(&self, seal: Seal, i: Def) -> Fetch<ImplHeader<'_>> {
        self.base.impl_header(seal, i)
    }

    fn adt(&self, seal: Seal, d: Def) -> Fetch<AdtDef<'_>> {
        self.base.adt(seal, d)
    }

    fn adt_always_sized(&self, seal: Seal, d: Def) -> Fetch<bool> {
        self.base.adt_always_sized(seal, d)
    }

    fn fn_sig(&self, seal: Seal, d: Def) -> Fetch<FnSigDef<'_>> {
        self.base.fn_sig(seal, d)
    }

    fn assoc(&self, seal: Seal, d: Def) -> Fetch<AssocDef> {
        self.base.assoc(seal, d)
    }

    fn opaque(&self, seal: Seal, d: Def) -> Fetch<OpaqueDef<'_>> {
        self.base.opaque(seal, d)
    }

    fn lang(&self, seal: Seal, l: Lang) -> Fetch<Option<Def>> {
        self.base.lang(seal, l)
    }

    fn is_local(&self, seal: Seal, d: Def) -> Fetch<bool> {
        self.base.is_local(seal, d)
    }

    fn const_holds(&self, seal: Seal, cond: Def, args: &[Ty]) -> Fetch<ConstHolds> {
        self.base.const_holds(seal, cond, args)
    }

    fn specializes(&self, seal: Seal, a: Def, b: Def) -> Fetch<bool> {
        self.base.specializes(seal, a, b)
    }
}
