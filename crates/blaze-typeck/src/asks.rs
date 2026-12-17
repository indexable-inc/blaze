//! The ask log and what it decides (typeck.md, "Re-entry, and what decides saved state").
//!
//! A run with the log on records every question the walk asks the world, in order: the
//! question, its record kind (item or body), where in the walk it was asked (the step of the
//! work stack, and the caller's clock in nanoseconds) and the checker's state at that point in
//! bytes. From one complete run's log, [`restarts`] computes what re-entry from the top costs a
//! body under an order of record arrival: the work each restart repeats, the number of entries
//! and the longest chain of serial rounds. That ratio, wasted over total work, decides whether a
//! checker ever saves its state across a missing record: re-entry stays while it is at most
//! [`R_THRESHOLD`].
//!
//! The log is a measurement, not an input: no answer and no record depends on it.

use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec;

use crate::world::{Question, RecordKind};

/// The checker's clock for the log (rule 75: passed in, never ambient).
pub trait Clock {
    fn now_ns(&self) -> u64;
}

/// One question asked during a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    pub question: Question,
    pub kind: RecordKind,
    /// The work-stack step the walk was at (0 before the first frame and in the end sequence's
    /// prologue; the end sequence counts on from the walk's last step).
    pub step: u32,
    /// The clock at the ask, relative to the run's start.
    pub at_ns: u64,
    /// The checker's live state at the ask: its frames and columns, in bytes.
    pub state_bytes: u64,
    /// Whether the world had no answer (the run stopped here).
    pub missing: bool,
    /// Whether the ask came from a solver goal that holds none of the body's inference
    /// variables: one that can become its own goal task (solve.md, "Goal tasks").
    pub ground_goal: bool,
}

/// The log of one run.
#[blaze::linear]
pub struct AskLog {
    pub asks: Vec<Ask>,
    /// The run's total: its last step and clock.
    pub end_step: u32,
    pub end_ns: u64,
}

impl DropWith<Alloc<'_>> for AskLog {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.asks.drop_with(alloc);
    }
}

/// Where the walk is, as the machine last told the recorder.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Cursor {
    pub step: u32,
    pub state_bytes: u64,
    pub ground_goal: bool,
}

/// The question kinds the tally counts apart, in [`Question`]'s declaration order.
pub const QUESTION_KINDS: [&str; 28] = [
    "FnSig",
    "Predicates",
    "Adt",
    "ImplsOf",
    "ImplHeader",
    "Inherent",
    "AssocItem",
    "TraitsInScope",
    "Path",
    "Lang",
    "LangPath",
    "Const",
    "Opaque",
    "Attrs",
    "TraitDef",
    "AssocParent",
    "ConstHolds",
    "ConstParams",
    "Closure",
    "AssocGenerics",
    "Coroutine",
    "TypeAlias",
    "FieldDefaults",
    "MemberVisible",
    "MemberUnstable",
    "AdtHeader",
    "ConstCall",
    "SameCrate",
];

/// The index of `q`'s kind in [`QUESTION_KINDS`].
pub const fn question_kind(q: Question) -> usize {
    match q {
        Question::FnSig(_) => 0,
        Question::Predicates(_) => 1,
        Question::Adt(_) => 2,
        Question::ImplsOf(..) => 3,
        Question::ImplHeader(_) => 4,
        Question::Inherent(..) => 5,
        Question::AssocItem(..) => 6,
        Question::TraitsInScope(_) => 7,
        Question::Path(..) => 8,
        Question::Lang(_) => 9,
        Question::LangPath(_) => 10,
        Question::Const(_) => 11,
        Question::Opaque(_) => 12,
        Question::Attrs(_) => 13,
        Question::TraitDef(_) => 14,
        Question::AssocParent(_) => 15,
        Question::ConstHolds(..) => 16,
        Question::ConstParams(_) => 17,
        Question::Closure(..) => 18,
        Question::AssocGenerics(..) => 19,
        Question::Coroutine(..) => 20,
        Question::TypeAlias(_) => 21,
        Question::FieldDefaults(_) => 22,
        Question::MemberVisible(..) => 23,
        Question::MemberUnstable(..) => 24,
        Question::AdtHeader(_) => 25,
        Question::ConstCall(_) => 26,
        Question::SameCrate(_) => 27,
    }
}

/// The ask log's summary form: the same seam (`Reads::record`) counts what a run asked and
/// what the answers cost instead of listing every ask, so it can stay on for a whole crate.
/// Summed over every check it is passed to (a caller diffs two copies for one body). Times are
/// read from the caller's clock (rule 75); none of this is an input to any answer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    /// Checks run (a body's rounds: each `Outcome::Need` is followed by another check).
    pub checks: u64,
    /// Questions asked of the world, by [`QUESTION_KINDS`].
    pub asks: [u64; QUESTION_KINDS.len()],
    /// Questions the world had no answer for.
    pub missing: u64,
    /// Record tables converted into the solver's facts (one per answer with a table).
    pub conversions: u64,
    /// Table entries converted into solver terms.
    pub entries_converted: u64,
    /// Table entries the answers' own roots reach (each counted once per conversion).
    pub entries_reached: u64,
    /// Table entries offered with the answers (the tables' lengths, summed per conversion).
    pub entries_offered: u64,
    /// Time inside the world's answers.
    pub world_ns: u64,
    /// Time hashing answers into the read list.
    pub hash_ns: u64,
    /// Time converting answers' tables into solver facts.
    pub convert_ns: u64,
    /// Time inside the checks, all of the above included.
    pub check_ns: u64,
    /// Fills of a round's needs that could not be made and were dropped as speculative (the
    /// caller's count: front2 check.rs `make_round`).
    pub dropped: u64,
    /// The solver's work, by its counters (blaze-solve `Stats`, added by the caller from the
    /// context after each check) and the time inside its calls (`Solve`).
    pub solve: Solve,
    /// The holes the second and later runs of a body met, by question kind (`QUESTION_KINDS`):
    /// what makes a body take three rounds or more (a record that names a record). The
    /// caller's count, from each round's `Needs::missing`.
    pub late_holes: [u64; QUESTION_KINDS.len()],
}

/// What the trait solver did in the checks counted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Solve {
    /// Calls into the solver (one goal evaluated, one selection over the pending goals, one
    /// environment built), and the time inside them, fact fills excluded.
    pub calls: u64,
    pub ns: u64,
    /// Solver calls repeated after a fact was filled (`InferCtx::need_rounds`).
    pub refills: u64,
    /// The solver's own counters (blaze-solve `Stats`: goals, frames, cache hits, imports,
    /// canonical forms, ...), summed over the contexts counted.
    pub stats: blaze_solve::eval::Stats,
    /// Calls into the fact cache (`FactCache::fill`), and those that read the world because
    /// the fact was not kept yet.
    pub fills: u64,
    pub fill_misses: u64,
    /// The misses by the solver's question kind (blaze-solve `Question::kind`).
    pub misses_by_kind: [u64; blaze_solve::facts::QUESTION_KIND_NAMES.len()],
    /// The read list's entries recorded (one per answer asked, repeats included) and kept
    /// after its sort and dedup (`Reads::finish`).
    pub entries_recorded: u64,
    pub entries_kept: u64,
}

fn counter_deltas<const N: usize>(mut current: [u64; N], earlier: &[u64; N]) -> [u64; N] {
    for (count, &before) in current.iter_mut().zip(earlier) {
        *count = count.saturating_sub(before);
    }
    current
}

impl Solve {
    /// Adds `o` into `self`.
    pub fn add(&mut self, o: &Solve) {
        self.calls = self.calls.saturating_add(o.calls);
        self.ns = self.ns.saturating_add(o.ns);
        self.refills = self.refills.saturating_add(o.refills);
        self.stats.add(&o.stats);
        self.fills = self.fills.saturating_add(o.fills);
        self.fill_misses = self.fill_misses.saturating_add(o.fill_misses);
        for (a, b) in self.misses_by_kind.iter_mut().zip(o.misses_by_kind.iter()) {
            *a = a.saturating_add(*b);
        }
        self.entries_recorded = self.entries_recorded.saturating_add(o.entries_recorded);
        self.entries_kept = self.entries_kept.saturating_add(o.entries_kept);
    }

    /// `self - e`: what happened between two readings.
    pub fn since(&self, e: &Solve) -> Solve {
        Solve {
            calls: self.calls.saturating_sub(e.calls),
            ns: self.ns.saturating_sub(e.ns),
            refills: self.refills.saturating_sub(e.refills),
            stats: self.stats.since(&e.stats),
            fills: self.fills.saturating_sub(e.fills),
            fill_misses: self.fill_misses.saturating_sub(e.fill_misses),
            misses_by_kind: counter_deltas(self.misses_by_kind, &e.misses_by_kind),
            entries_recorded: self.entries_recorded.saturating_sub(e.entries_recorded),
            entries_kept: self.entries_kept.saturating_sub(e.entries_kept),
        }
    }
}

impl Tally {
    /// Adds `o` into `self`.
    pub fn add(&mut self, o: &Tally) {
        self.checks = self.checks.saturating_add(o.checks);
        for (a, b) in self.asks.iter_mut().zip(o.asks.iter()) {
            *a = a.saturating_add(*b);
        }
        self.missing = self.missing.saturating_add(o.missing);
        self.conversions = self.conversions.saturating_add(o.conversions);
        self.entries_converted = self.entries_converted.saturating_add(o.entries_converted);
        self.entries_reached = self.entries_reached.saturating_add(o.entries_reached);
        self.entries_offered = self.entries_offered.saturating_add(o.entries_offered);
        self.world_ns = self.world_ns.saturating_add(o.world_ns);
        self.hash_ns = self.hash_ns.saturating_add(o.hash_ns);
        self.convert_ns = self.convert_ns.saturating_add(o.convert_ns);
        self.check_ns = self.check_ns.saturating_add(o.check_ns);
        self.dropped = self.dropped.saturating_add(o.dropped);
        self.solve.add(&o.solve);
        for (a, b) in self.late_holes.iter_mut().zip(o.late_holes.iter()) {
            *a = a.saturating_add(*b);
        }
    }

    /// `self - earlier`: what happened between two readings of one tally.
    pub fn since(&self, earlier: &Tally) -> Tally {
        Tally {
            checks: self.checks.saturating_sub(earlier.checks),
            asks: counter_deltas(self.asks, &earlier.asks),
            missing: self.missing.saturating_sub(earlier.missing),
            conversions: self.conversions.saturating_sub(earlier.conversions),
            entries_converted: self.entries_converted.saturating_sub(earlier.entries_converted),
            entries_reached: self.entries_reached.saturating_sub(earlier.entries_reached),
            entries_offered: self.entries_offered.saturating_sub(earlier.entries_offered),
            world_ns: self.world_ns.saturating_sub(earlier.world_ns),
            hash_ns: self.hash_ns.saturating_sub(earlier.hash_ns),
            convert_ns: self.convert_ns.saturating_sub(earlier.convert_ns),
            check_ns: self.check_ns.saturating_sub(earlier.check_ns),
            dropped: self.dropped.saturating_sub(earlier.dropped),
            solve: self.solve.since(&earlier.solve),
            late_holes: counter_deltas(self.late_holes, &earlier.late_holes),
        }
    }
}

/// A tally being kept, with the clock it reads.
pub(crate) struct Tallying<'w> {
    pub tally: &'w mut Tally,
    pub clock: &'w dyn Clock,
}

/// The order in which a cold body's records arrive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// Nothing is there before the body runs: each run fetches what it stopped on, plus every
    /// question it asked before (the hints).
    Pull,
    /// Item records settle before the body is queued: only body records can be missing.
    Kind,
    /// Kind order, and a ground goal's miss is its own goal task: the body waits on it once,
    /// with every other ground goal's facts fetched in the same round.
    KindWithGoals,
}

/// The cost of re-entry for one body under one order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Restarts {
    /// Runs of the body (1: it never stopped).
    pub entries: u32,
    /// Steps of the walk spent in runs that stopped.
    pub wasted_steps: u64,
    /// Steps of the run that finished.
    pub total_steps: u64,
    pub wasted_ns: u64,
    pub total_ns: u64,
    /// The longest chain of serial fetch rounds before the body finished (entries - 1 under
    /// pull and kind order; goal tasks fetch their facts in parallel rounds).
    pub serial_rounds: u32,
}

impl Restarts {
    /// Wasted work over total work, by steps.
    pub fn ratio(&self) -> f64 {
        if self.total_steps == 0 {
            return 0.0;
        }
        // Each limb is exactly representable. Round only once when adding the low limb.
        fn steps(n: u64) -> f64 {
            let [a, b, c, d, e, f, g, h] = n.to_le_bytes();
            f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
                + f64::from(u32::from_le_bytes([a, b, c, d]))
        }
        steps(self.wasted_steps) / steps(self.total_steps)
    }
}

/// The ratio at or below which re-entry from the top stays the design.
pub const R_THRESHOLD: f64 = 0.10;

/// Simulates a cold body under `order` from the log of one run that had every answer.
///
/// A run asks the log's questions in order; it stops at the first one not yet fetched and
/// costs the work up to that ask. A real run goes on past a missing answer (world.rs `Hole`)
/// and fetches every hole in one round, so under `Pull` this is an upper bound on its entries. The questions that run asked (the hints) and the one it
/// missed are fetched before the next run. Each restart repeats the work before its stop.
pub fn restarts(log: &AskLog, order: Order, alloc: Alloc<'_>) -> Restarts {
    let mut have = blaze_hash::HashSet::new_in(alloc);
    let missable = |a: &Ask| match order {
        Order::Pull => true,
        Order::Kind | Order::KindWithGoals => a.kind == RecordKind::Body,
    };
    let mut r = Restarts { total_steps: u64::from(log.end_step), total_ns: log.end_ns, ..Restarts::default() };
    // Restarts cannot miss in an already fetched prefix. Hints become available
    // only when a run stops, so defer inserting them until its first miss.
    let mut pending = log.asks.iter().enumerate();
    r.entries = 1;
    for (i, a) in log.asks.iter().enumerate() {
        if !missable(a) || have.contains(&a.question) {
            continue;
        }
        r.entries = r.entries.saturating_add(1);
        r.wasted_steps = r.wasted_steps.saturating_add(u64::from(a.step));
        r.wasted_ns = r.wasted_ns.saturating_add(a.at_ns);
        r.serial_rounds = r.serial_rounds.saturating_add(1);
        for (j, b) in pending.by_ref() {
            have.insert(b.question);
            if j == i {
                break;
            }
        }
        if order == Order::KindWithGoals && a.ground_goal {
            // This suffix is walked once. All subsequent goal misses are now hits.
            for (_, b) in pending.clone() {
                if b.ground_goal && missable(b) {
                    have.insert(b.question);
                }
            }
        }
    }
    r
}

/// The histogram of entries per body: `counts[n]` bodies ran `n + 1` times (the last bucket
/// takes the rest).
pub fn entries_histogram<const N: usize>(all: &[Restarts]) -> [u32; N] {
    let mut counts = [0u32; N];
    let Some(last) = N.checked_sub(1) else { return counts };
    for r in all {
        let n = idx(r.entries.saturating_sub(1)).min(last);
        if let Some(count) = counts.get_mut(n) {
            *count = count.saturating_add(1);
        }
    }
    counts
}
