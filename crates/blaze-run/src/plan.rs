//! [`Plan`]: one `blaze test` request's tests, from what is asked to each test's outcome
//! (docs/plan/design/test.md, "End state"). It decides which tests are kept, which are looked
//! up at a new address and which run; it starts at most `width` at once, longest last run first;
//! it gives every run a deadline and kills a run past it; it judges each run's exit against the
//! test's `should_panic`; and it says which passes are filed.
//!
//! What a test's kept result covers is its ASKS: the functions its last run entered and the
//! outside reads it made. The driver hands the moved asks (functions whose code identity moved
//! since the suite's head, reads whose digest did) and the suite's [`Postings`]; a test none of
//! whose asks moved keeps its pass by that alone (the coarse proof), and only the candidates the
//! postings name are looked up: their last asks answered now give an address, and a pass there
//! (an undone edit) is kept, else the test runs. Nothing is scanned per function and no graph is
//! held. A failure and a run not kept always run again, saying why ([`Missed`]).
//!
//! The machine reads no clock (time is a [`Nanos`] in each call) and starts no process.
//! The driver computes addresses, looks them up, starts and kills processes and files
//! records, as the [`Effect`]s say.

#![blaze::sans_io]

use core::cmp::Reverse;
use core::fmt;

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts, hash_map::Entry};
use blaze_own::{Alloc, cap::{BTreeSet, Heap4}};

use crate::guarded::{Guard, GuardedVec, guard};
use crate::postings::{Ask, Postings};
use crate::{Hex, Nanos, TestId, UnifiedDispatch, UnifiedSimEvidence, UnifiedSimRejection, UnifiedSimRun};

/// Where a result is filed: H(test id, asks, answers), computed by the driver.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Address(pub [u8; 32]);

/// What a test must do beside returning (the tests record's `ShouldPanic`; becomes
/// `blaze_scope::tests_record::ShouldPanic` when this crate depends on blaze-scope).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShouldPanic<'r> {
    No,
    Yes,
    /// Panics with a message that holds this text.
    WithText(&'r str),
}

/// One test asked, from its unit's tests record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Asked<'r> {
    pub test: TestId,
    /// As printed: `module::name`. Filters read it.
    pub path: &'r str,
    /// `Some` when `#[ignore]`: its reason, empty when none is written.
    pub ignore: Option<&'r str>,
    pub should_panic: ShouldPanic<'r>,
    /// `#[bench]`.
    pub bench: bool,
}

/// One test with its resolved dispatch and the metadata used by the planner.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnifiedAsked<'r> {
    pub dispatch: UnifiedDispatch,
    pub path: &'r str,
    pub ignore: Option<&'r str>,
    pub should_panic: ShouldPanic<'r>,
}

impl<'r> UnifiedAsked<'r> {
    pub const fn to_asked(&self) -> Asked<'r> {
        self.dispatch.to_asked(self.path, self.ignore, self.should_panic)
    }
}

/// Why a run's pass is not kept (test.md, "Not kept, refused, own"), each by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotKept {
    /// It read the real clock.
    Clock,
    /// It reached a peer outside its own loopback.
    Network,
    /// It wrote outside its temporary folder.
    WroteOutside,
    /// It entered code the tracer cannot see (inline assembly, an unbound foreign call).
    Foreign,
    /// It ran outside the sandbox.
    Unsandboxed,
    /// It read through a descriptor the tracer did not see opened.
    Descriptor,
    /// It started a second thread and no reach set was given for it.
    Threads,
    /// Nothing traced it: the run gave no report of what it entered and read (blaze-cli
    /// test_drive.rs until the zygote's descriptor-3 report, test.md pieces 9 and 10).
    Untraced,
}

/// A test's row in the suite's head: its last outcome and how long its last run took.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Kept {
    pub test: TestId,
    pub last: Last,
    pub micros: u64,
}

/// One kept result paired with the unified dispatch policy it passed under.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnifiedKept {
    pub kept: Kept,
    pub dispatch: UnifiedDispatch,
}

trait KeptRows {
    type Row;
    fn split(row: &Self::Row) -> (Kept, Option<UnifiedDispatch>);

    fn row(&self, i: usize) -> Kept
    where
        Self: core::ops::Index<usize, Output = Self::Row>,
    {
        Self::split(&self[i]).0
    }
}

impl KeptRows for [Kept] {
    type Row = Kept;

    fn split(row: &Kept) -> (Kept, Option<UnifiedDispatch>) {
        (*row, None)
    }
}

impl KeptRows for [UnifiedKept] {
    type Row = UnifiedKept;

    fn split(row: &UnifiedKept) -> (Kept, Option<UnifiedDispatch>) {
        (row.kept, Some(row.dispatch))
    }
}

/// A test's last outcome, as the head holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Last {
    /// A kept pass, filed at this address.
    Passed { address: Address },
    /// A kept pass at this address, one of whose asks moved in a request that did not ask the
    /// test (filtered, ignored, a bench): every row of a head is valid at the head's state, so
    /// this one is looked up before it is used again ([`Effect::Unsettle`]).
    Unsettled { address: Address },
    Failed,
    NotKept(NotKept),
}

/// Which tests a filter lets through.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Filter<'r> {
    All,
    /// The path holds this text (libtest's positional filter).
    Substring(&'r str),
    /// The path is this text (`--exact`).
    Exact(&'r str),
}

/// What happens to `#[ignore]` tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ignored {
    /// Reported as ignored, not run (the default).
    Skip,
    /// Only the ignored run (`--ignored`); the rest are filtered out.
    Only,
    /// Both run (`--include-ignored`).
    Include,
}

/// Whether a failing test stops starting remaining queued tests (`--fail-fast` vs
/// `--no-fail-fast`; Rule 20: keep-going is the default).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum FailFast {
    /// Keep going: run every selected test regardless of failures (default, Rule 20).
    #[default]
    Off,
    /// Fail fast: once any test fails, stop starting new queued tests while letting already
    /// in-flight tests finish cleanly.
    On,
}

/// One request's settings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config<'r> {
    /// How many tests run at once: the machine's performance cores, 1 under `--nocapture` or
    /// `BLAZE_TEST_PROCESSES=one`.
    pub width: u32,
    /// Every run's bound, from its start.
    pub deadline: Nanos,
    /// `--run-all`: every test asked runs; nothing kept is used.
    pub run_all: bool,
    pub ignored: Ignored,
    /// `--benches`: each `#[bench]` runs once as a test.
    pub benches: bool,
    pub filter: Filter<'r>,
    /// `--skip`: a path holding any of these is filtered out.
    pub skip: &'r [&'r str],
    /// `--fail-fast` / `--no-fail-fast`: whether a failure stops starting remaining queued tests.
    pub fail_fast: FailFast,
}

impl Config<'_> {
    fn allows_bench(&self, bench: bool) -> bool {
        !bench || self.benches
    }

    /// Prefilter for listings. Pass all entries to [`Plan::decide_unified`] to preserve
    /// [`Outcome::Bench`] and [`Effect::Unsettle`] for disabled benchmarks.
    pub fn matches_unified(
        &self,
        dispatch: &UnifiedDispatch,
        path: &str,
        ignore: Option<&str>,
    ) -> bool {
        self.allows_bench(dispatch.kind().is_bench()) && self.matches_test(path, ignore.is_some())
    }

    /// Select a raw test path before computing its identity or qualifying its display name.
    pub fn matches_test(&self, path: &str, ignored: bool) -> bool {
        let named = match self.filter {
            Filter::All => true,
            Filter::Substring(text) => path.contains(text),
            Filter::Exact(text) => path == text,
        };
        named && (self.ignored != Ignored::Only || ignored)
            && !self.skip.iter().any(|text| path.contains(*text))
    }
}

/// Why a test ran although kept results were asked for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Missed {
    RunAll,
    /// The head has no row for it.
    NoRecord,
    LastFailed,
    LastNotKept(NotKept),
    /// This ask moved and no pass was filed at the address its asks answer now.
    Moved { ask: Ask },
    /// Its row was unsettled by an earlier request and no pass was filed at the address its
    /// asks answer now.
    Unsettled,
}

/// What a kept pass rested on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Basis {
    /// None of its asks moved.
    Unchanged,
    /// Asks moved, and a pass was filed at the address they answer now (an undone edit).
    Answers,
}

/// How a run ended, as the driver saw it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Exit<'e> {
    /// The test's function returned.
    Returned,
    /// It panicked with this message (read from descriptor 3, never from stderr).
    Panicked { text: &'e str },
    /// The process ended by this signal (a crash, a stack overflow, an abort with no panic).
    Signal { number: i32 },
    /// The sandbox refused something it did, and the run was stopped.
    Refused,
    /// The driver killed it, as a [`Effect::Kill`] asked.
    Killed,
    /// The process exited by itself with this code and without a whole report on descriptor
    /// 3 (the test called `exit`, or its report was torn): what it did is unknown, so it failed.
    NoReport { code: i32 },
}

/// One run, ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ran<'e> {
    pub exit: Exit<'e>,
    /// Whether its pass may be kept: what the launcher's wrappers and the sandbox saw.
    pub keep: Result<(), NotKept>,
    pub micros: u64,
}

/// Why a run failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Failure {
    Panicked,
    /// `should_panic`, and it returned.
    DidNotPanic,
    /// `should_panic(expected = ..)`, and the message does not hold the text.
    PanicTextMissing,
    Signal { number: i32 },
    Refused,
    /// Past its deadline: killed this long after its start.
    TimedOut { after: Nanos },
    /// It exited with this code and no whole report ([`Exit::NoReport`]).
    NoReport { code: i32 },
}

/// A test's outcome in this request.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// A kept pass stands; nothing ran.
    Cached(Basis),
    Passed { ran: Missed, kept: Result<(), NotKept> },
    Failed { ran: Missed, why: Failure },
    /// `#[ignore]`, not run.
    Ignored,
    /// `#[bench]`, not run.
    Bench,
}

/// What the driver is to do, in order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    /// Print this outcome. Kept passes come at once; failures as they end.
    Report { test: TestId, outcome: Outcome },
    /// Answer the test's last asks now and look its address up. For a unified request,
    /// pass the filed dispatch to [`Plan::looked_unified`]. Otherwise call [`Plan::looked`].
    Look { test: TestId },
    /// Start the test's process; kill it if it has not ended by `deadline`.
    Start { test: TestId, deadline: Nanos },
    /// The test is past its deadline: write its threads' stacks, kill its process group, then
    /// call [`Plan::ended`] with [`Exit::Killed`].
    Kill { test: TestId },
    /// File this run's pass at the address its asks answer now, and its row in the head.
    File { test: TestId },
    /// The test was not asked this time but one of its asks moved: its head row becomes
    /// [`Last::Unsettled`], so the head stays valid at the new state.
    Unsettle { test: TestId },
}

/// A call the machine refuses: the driver broke the protocol. Each names the test.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlanError {
    /// `width` is zero: nothing could ever start.
    NoWidth,
    /// A test is asked twice.
    TwoAsked { test: TestId },
    /// The head's rows are not sorted by test, each once (row `row`).
    HeadOrder { row: usize },
    /// An answer for a test that is not waiting for it.
    NotLooking { test: TestId },
    /// An end for a test that is not running.
    NotRunning { test: TestId },
    /// A test ended as killed that the machine never asked to kill.
    KilledUnasked { test: TestId },
    /// `decide` was called twice on one plan.
    Decided,
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PlanError::NoWidth => write!(f, "a test plan of width 0 would start nothing (rule 18)"),
            PlanError::TwoAsked { test } => write!(f, "test {} is asked twice", Hex(test.0.first_chunk::<8>().ok_or(fmt::Error)?)),
            PlanError::HeadOrder { row } => write!(f, "the suite head's row {row} is not after the row before it"),
            PlanError::NotLooking { test } => write!(f, "an answer for test {}, which waits for none", Hex(test.0.first_chunk::<8>().ok_or(fmt::Error)?)),
            PlanError::NotRunning { test } => write!(f, "an end for test {}, which is not running", Hex(test.0.first_chunk::<8>().ok_or(fmt::Error)?)),
            PlanError::KilledUnasked { test } => {
                write!(f, "test {} ended killed, but its deadline had not passed (rule 18: only the plan kills)", Hex(test.0.first_chunk::<8>().ok_or(fmt::Error)?))
            }
            PlanError::Decided => write!(f, "a test plan decides once"),
        }
    }
}

impl core::error::Error for PlanError {}

/// A safeguard taken out, for the simulation's planted-bug controls. Always `None` outside tests.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// Only the first moved ask is looked up in the postings.
    FirstMovedOnly,
    /// A last failure is reported as a kept pass.
    KeepFailures,
    /// `tick` never kills a run past its deadline.
    NoDeadline,
    /// `--fail-fast` fails to stop starting remaining queued tests after a failure.
    NoFailFast,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// Waiting for [`Plan::looked`]; `missed` is why it runs if nothing is found.
    Looking { missed: Missed },
    Queued,
    Running { started: Nanos, deadline: Nanos, run_seq: u64 },
    /// Killed past its deadline; its end is awaited.
    Killing { after: Nanos },
    Done,
}

#[derive(Clone, Copy, Debug)]
struct Row<'r> {
    test: TestId,
    dispatch: Option<UnifiedDispatch>,
    sim_rejection: Option<UnifiedSimRejection>,
    should_panic: ShouldPanic<'r>,
    /// Why it runs, once it is queued.
    missed: Missed,
    /// Its last run's micros; unknown runs first.
    priority: u64,
    state: State,
}

impl Row<'_> {
    fn sim_run(&self, plan_id: u64) -> Option<UnifiedSimRun> {
        let State::Running { run_seq, .. } = self.state else { return None };
        let dispatch = self.dispatch.filter(|d| d.fault_sweep().is_enabled())?;
        Some(UnifiedSimRun::new(plan_id, self.test, dispatch, run_seq))
    }
}

static NEXT_PLAN_ID: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(1);

/// One request's tests. See the module's documentation.
pub struct Plan<'a, 'r> {
    plan_id: u64,
    config: Config<'r>,
    /// The tests that passed the filter, in the order asked; `by_test` indexes them by id.
    rows: GuardedVec<'a, Row<'r>>,
    by_test: Map<TestId, usize, FixedState, Alloc<'a>>,
    /// Rows waiting to start, longest estimated duration first.
    /// Equal-priority ties (notably cold runs where every test has `priority == u64::MAX`) break by
    /// `asked` order so tests from the same suite stay grouped instead of scattering randomly by
    /// `TestId` hash across all suites at once.
    queue: Guard<'a, Heap4<(Reverse<u64>, usize)>>,
    /// Outstanding Look effects. Queued rows are counted by the heap itself.
    looking: usize,
    /// Only Running rows have a deadline. Killing rows still occupy width until reaped.
    deadlines: Guard<'a, BTreeSet<(Nanos, usize)>>,
    running: u32,
    run_seq: u64,
    filtered: u32,
    fail_fast_triggered: bool,
    fail_fast_skipped: u32,
    decided: bool,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl<'a, 'r> Plan<'a, 'r> {
    pub fn new(config: Config<'r>, alloc: Alloc<'a>) -> Result<Plan<'a, 'r>, PlanError> {
        if config.width == 0 {
            return Err(PlanError::NoWidth);
        }
        Ok(Plan {
            plan_id: NEXT_PLAN_ID.fetch_add(1, core::sync::atomic::Ordering::Relaxed),
            config,
            rows: GuardedVec::new_in(alloc),
            by_test: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            queue: guard(Heap4::new(), alloc),
            looking: 0,
            deadlines: guard(BTreeSet::new(), alloc),
            running: 0,
            run_seq: 0,
            filtered: 0,
            fail_fast_triggered: false,
            fail_fast_skipped: 0,
            decided: false,
            #[cfg(test)]
            plant: Plant::None,
        })
    }

    /// Plan every entry, including disabled benchmarks whose kept passes may need unsettling.
    /// Answer [`Effect::Look`] with [`Self::looked_unified`]. Even when the head's policy
    /// matches, undoing an edit can lead back to an address filed under a weaker policy.
    pub fn decide_unified<E: Extend<Effect>>(
        &mut self,
        asked: &[UnifiedAsked<'r>],
        kept: &[UnifiedKept],
        moved: &[Ask],
        postings: &Postings<'_>,
        now: Nanos,
        out: &mut E,
    ) -> Result<(), PlanError> {
        let entries = asked.iter().map(|one| (one.to_asked(), Some(one.dispatch)));
        self.decide_iter(entries, kept, moved, postings, now, out)
    }

    /// Decides every asked test: filtered out (counted, not reported), reported now (ignored, a
    /// bench, a kept pass), looked up, or queued to run; then starts what fits.
    ///
    /// `kept` is the suite head's rows, sorted by test; `moved` the asks whose answers moved since
    /// the head (in any order); `postings` the suite's postings record.
    pub fn decide<E: Extend<Effect>>(
        &mut self,
        asked: &[Asked<'r>],
        kept: &[Kept],
        moved: &[Ask],
        postings: &Postings<'_>,
        now: Nanos,
        out: &mut E,
    ) -> Result<(), PlanError> {
        self.decide_iter(asked.iter().map(|&one| (one, None)), kept, moved, postings, now, out)
    }

    fn decide_iter<I, K, E>(
        &mut self,
        asked: I,
        kept: &[K],
        moved: &[Ask],
        postings: &Postings<'_>,
        now: Nanos,
        out: &mut E,
    ) -> Result<(), PlanError>
    where
        I: ExactSizeIterator<Item = (Asked<'r>, Option<UnifiedDispatch>)> + Clone,
        [K]: KeptRows<Row = K>,
        E: Extend<Effect>,
    {
        if self.decided {
            return Err(PlanError::Decided);
        }
        self.decided = true;
        let split = <[K] as KeptRows>::split;
        // The range keeps both adjacent indices in bounds, even for an empty head.
        for i in 1..kept.len() {
            let a = kept.row(i - 1);
            let b = kept.row(i);
            if a.test >= b.test {
                return Err(PlanError::HeadOrder { row: i });
            }
        }
        // Expand each changed ask once, keeping only the least one per affected test for Missed.
        let alloc = self.rows.alloc();
        let mut candidates = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        #[cfg(test)]
        let looked_up = if self.plant == Plant::FirstMovedOnly { moved.len().min(1) } else { moved.len() };
        #[cfg(not(test))]
        let looked_up = moved.len();
        if !postings.is_empty() {
            let mut seen = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
            for &ask in moved.iter().take(looked_up) {
                if seen.insert(ask) {
                    postings.for_each_test(ask, |test| {
                        let least = candidates.entry(test).or_insert(ask);
                        *least = ask.min(*least);
                    });
                }
            }
        }

        let kept_count = asked.clone().filter(|(one, _)| self.lets_through(one)).count();
        self.rows.reserve(kept_count);
        self.by_test.reserve(kept_count);
        for (one, asked_dispatch) in asked {
            let selected = self.lets_through(&one);
            let candidate = candidates.get(&one.test).copied();
            // A filtered test only needs its head when a moved ask might
            // unsettle a previous pass.
            if !selected {
                self.filtered = self.filtered.saturating_add(1);
                if candidate.is_none() {
                    continue;
                }
            }
            let (head, kept_dispatch) = match kept.binary_search_by(|row| split(row).0.test.cmp(&one.test)) {
                Ok(row) => {
                    let (record, dispatch) = split(kept.get(row).ok_or(PlanError::HeadOrder { row })?);
                    (Some(record), dispatch)
                }
                Err(_) => (None, None),
            };
            // A kept pass of a test not decided here, whose asks moved, is unsettled so the head
            // stays valid at the new state.
            let unsettle = matches!((head, candidate), (Some(Kept { last: Last::Passed { .. }, .. }), Some(_)));
            let head = head.filter(|_| !matches!(
                (asked_dispatch, kept_dispatch), (Some(a), Some(b)) if a != b
            ));
            if !selected {
                if unsettle {
                    out.extend([Effect::Unsettle { test: one.test }]);
                }
                continue;
            }
            let at = self.rows.len();
            match self.by_test.entry(one.test) {
                Entry::Occupied(_) => return Err(PlanError::TwoAsked { test: one.test }),
                Entry::Vacant(slot) => {
                    slot.insert(at);
                }
            }
            let priority = head.map_or(u64::MAX, |row| row.micros);
            self.rows.push(Row {
                test: one.test, dispatch: asked_dispatch, should_panic: one.should_panic,
                sim_rejection: None, missed: Missed::NoRecord, priority, state: State::Done,
            });
            let not_run = match (!self.config.allows_bench(one.bench), one.ignore.is_some() && self.config.ignored == Ignored::Skip) {
                (true, _) => Some(Outcome::Bench),
                (false, true) => Some(Outcome::Ignored),
                (false, false) => None,
            };
            if let Some(outcome) = not_run {
                if unsettle {
                    out.extend([Effect::Unsettle { test: one.test }]);
                }
                out.extend([Effect::Report { test: one.test, outcome }]);
                continue;
            }
            let last = match (self.config.run_all, head) {
                (true, _) => Err(Missed::RunAll),
                (false, None) => Err(Missed::NoRecord),
                (false, Some(row)) => Ok(row.last),
            };
            match (last, candidate) {
                (Err(missed), _) => self.enqueue(at, one.test, missed)?,
                #[cfg(test)]
                (Ok(Last::Failed), _) if self.plant == Plant::KeepFailures => {
                    out.extend([Effect::Report { test: one.test, outcome: Outcome::Cached(Basis::Unchanged) }]);
                }
                (Ok(Last::Failed), _) => self.enqueue(at, one.test, Missed::LastFailed)?,
                (Ok(Last::NotKept(why)), _) => self.enqueue(at, one.test, Missed::LastNotKept(why))?,
                (Ok(Last::Passed { .. }), Some(ask)) => self.look(at, one.test, Missed::Moved { ask }, out)?,
                (Ok(Last::Unsettled { .. }), _) => self.look(at, one.test, Missed::Unsettled, out)?,
                (Ok(Last::Passed { .. }), None) => {
                    out.extend([Effect::Report { test: one.test, outcome: Outcome::Cached(Basis::Unchanged) }]);
                }
            }
        }
        self.pump(now, |effect| out.extend([effect]));
        Ok(())
    }

    /// Apply the same selection as the suite prefilter and `blaze test --list`.
    pub fn lets_through(&self, one: &Asked<'_>) -> bool {
        self.config.matches_test(one.path, one.ignore.is_some())
    }

    /// Prefilter for listings. Use [`Self::decide_unified`] on the full request to preserve
    /// [`Outcome::Bench`] and [`Effect::Unsettle`] for disabled benchmarks.
    pub fn lets_through_unified(
        &self,
        dispatch: &UnifiedDispatch,
        path: &str,
        ignore: Option<&str>,
        should_panic: ShouldPanic<'_>,
    ) -> bool {
        let asked = dispatch.to_asked(path, ignore, should_panic);
        self.config.allows_bench(asked.bench) && self.lets_through(&asked)
    }

    fn look(&mut self, at: usize, test: TestId, missed: Missed, out: &mut impl Extend<Effect>) -> Result<(), PlanError> {
        let row = self.rows.get_mut(at).ok_or(PlanError::NotLooking { test })?;
        row.state = State::Looking { missed };
        self.looking += 1;
        out.extend([Effect::Look { test: row.test }]);
        Ok(())
    }

    /// Queues row `at` to run because of `missed`.
    fn enqueue(&mut self, at: usize, test: TestId, missed: Missed) -> Result<(), PlanError> {
        let row = self.rows.get_mut(at).ok_or(PlanError::NotRunning { test })?;
        row.missed = missed;
        row.state = State::Queued;
        with alloc = self.queue.1 { self.queue.0.push((Reverse(row.priority), at)); }
        Ok(())
    }

    /// Drops every unstarted queued row when `--fail-fast` triggers after a failure.
    fn trigger_fail_fast(&mut self) {
        #[cfg(test)]
        let no_fail_fast = self.plant == Plant::NoFailFast;
        #[cfg(not(test))]
        let no_fail_fast = false;
        if self.config.fail_fast != FailFast::On || no_fail_fast || self.fail_fast_triggered {
            return;
        }
        self.fail_fast_triggered = true;
        while let Some((_, at)) = self.queue.0.pop() {
            if let Some(row) = self.rows.get_mut(at).filter(|row| row.state == State::Queued) {
                row.state = State::Done;
                self.fail_fast_skipped = self.fail_fast_skipped.saturating_add(1);
            }
        }
    }

    /// Starts queued runs while fewer than `width` run.
    fn pump(&mut self, now: Nanos, mut emit: impl FnMut(Effect)) {
        if self.fail_fast_triggered {
            return;
        }
        while self.running < self.config.width {
            let Some((_, at)) = self.queue.0.pop() else { break };
            let deadline = now.after(self.config.deadline);
            // Only enqueue inserts indices, after get_mut succeeds. Rows never shrink.
            let row = &mut self.rows[at];
            // Each row starts at most once, so the sequence is bounded by the row count.
            self.run_seq += 1;
            row.sim_rejection = None;
            row.state = State::Running { started: now, deadline, run_seq: self.run_seq };
            with alloc = self.deadlines.1 { self.deadlines.0.insert((deadline, at)); }
            self.running += 1;
            emit(Effect::Start { test: row.test, deadline });
        }
    }

    fn row_of(&self, test: TestId) -> Option<usize> {
        self.by_test.get(&test).copied()
    }

    /// The dispatch requested for a selected unified test.
    pub fn dispatch_of(&self, test: TestId) -> Option<UnifiedDispatch> {
        self.rows.get(self.row_of(test)?)?.dispatch
    }

    /// Issue a token only while the test is running and requires a fault sweep.
    pub fn sim_run(&self, test: TestId) -> Option<UnifiedSimRun> {
        self.rows.get(self.row_of(test)?)?.sim_run(self.plan_id)
    }

    /// The reason the planner rejected this test's sweep, if any.
    pub fn sim_rejection(&self, test: TestId) -> Option<UnifiedSimRejection> {
        self.rows.get(self.row_of(test)?)?.sim_rejection
    }

    /// Reuse a historical pass only if its filed dispatch matches the requested policy.
    pub fn looked_unified(
        &mut self,
        test: TestId,
        found_dispatch: Option<UnifiedDispatch>,
        now: Nanos,
        out: &mut impl Extend<Effect>,
    ) -> Result<(), PlanError> {
        let Some(at) = self.row_of(test) else { return Err(PlanError::NotLooking { test }) };
        let row = self.rows.get(at).ok_or(PlanError::NotLooking { test })?;
        let accepted = match (row.dispatch, found_dispatch) {
            (Some(expected), Some(actual)) => expected == actual,
            (None, Some(_)) | (Some(_), None) | (None, None) => false,
        };
        self.finish_looked(at, test, accepted, now, out)
    }

    /// The answer to [`Effect::Look`]: whether a pass is filed at the address the test's last
    /// asks answer now. Unified rows require dispatch validation via [`Self::looked_unified`].
    pub fn looked(&mut self, test: TestId, found: bool, now: Nanos, out: &mut impl Extend<Effect>) -> Result<(), PlanError> {
        let Some(at) = self.row_of(test) else { return Err(PlanError::NotLooking { test }) };
        let row = self.rows.get(at).ok_or(PlanError::NotLooking { test })?;
        let accepted = found && row.dispatch.is_none();
        self.finish_looked(at, test, accepted, now, out)
    }

    fn finish_looked(
        &mut self,
        at: usize,
        test: TestId,
        accepted: bool,
        now: Nanos,
        out: &mut impl Extend<Effect>,
    ) -> Result<(), PlanError> {
        let row = self.rows.get_mut(at).ok_or(PlanError::NotLooking { test })?;
        let State::Looking { missed } = row.state else { return Err(PlanError::NotLooking { test }) };
        self.looking -= 1;
        if accepted {
            row.state = State::Done;
            out.extend([Effect::Report { test, outcome: Outcome::Cached(Basis::Answers) }]);
        } else if self.fail_fast_triggered {
            row.state = State::Done;
            self.fail_fast_skipped = self.fail_fast_skipped.saturating_add(1);
        } else {
            self.enqueue(at, test, missed)?;
            self.pump(now, |effect| out.extend([effect]));
        }
        Ok(())
    }

    /// End without sweep evidence. A required sweep needs [`Self::ended_unified`] to pass.
    pub fn ended(&mut self, test: TestId, ran: Ran<'_>, now: Nanos, out: &mut impl Extend<Effect>) -> Result<(), PlanError> {
        self.ended_unified(test, ran, None, now, out)
    }

    /// Judge a run and its required sweep before filing a pass or releasing the next run.
    pub fn ended_unified(
        &mut self,
        test: TestId,
        ran: Ran<'_>,
        evidence: Option<UnifiedSimEvidence>,
        now: Nanos,
        out: &mut impl Extend<Effect>,
    ) -> Result<(), PlanError> {
        let Some(at) = self.row_of(test) else { return Err(PlanError::NotRunning { test }) };
        let row = self.rows.get_mut(at).ok_or(PlanError::NotRunning { test })?;
        let judged = match (row.state, ran.exit) {
            (State::Killing { after }, _) => Err(Failure::TimedOut { after }),
            (State::Running { .. }, Exit::Killed) => return Err(PlanError::KilledUnasked { test }),
            (State::Running { .. }, exit) => judge(row.should_panic, exit).and_then(|()| {
                let Some(expected_run) = row.sim_run(self.plan_id) else { return Ok(()) };
                evidence
                    .ok_or(UnifiedSimRejection::MissingEvidence)
                    .and_then(|proof| proof.check_run(expected_run))
                    .map_err(|reason| {
                        row.sim_rejection = Some(reason);
                        Failure::NoReport { code: 0 }
                    })
            }),
            (State::Looking { .. } | State::Queued | State::Done, _) => return Err(PlanError::NotRunning { test }),
        };
        row.priority = ran.micros;
        let missed = row.missed;
        self.release(at, test)?;
        let outcome = match judged {
            Ok(()) => {
                if ran.keep.is_ok() {
                    out.extend([Effect::File { test }]);
                }
                Outcome::Passed { ran: missed, kept: ran.keep }
            }
            Err(why) => {
                self.trigger_fail_fast();
                Outcome::Failed { ran: missed, why }
            }
        };
        out.extend([Effect::Report { test, outcome }]);
        self.pump(now, |effect| out.extend([effect]));
        Ok(())
    }

    /// A run the machine started ([`Effect::Start`]) that the driver could not start at all (no
    /// code for the test's body yet, no runner on this host). Nothing ran, so nothing is judged,
    /// reported or filed here: the caller reports it as not run, and it is never a pass. Its slot
    /// is freed and the next queued run starts.
    pub fn not_run(&mut self, test: TestId, now: Nanos, out: &mut impl Extend<Effect>) -> Result<(), PlanError> {
        let Some(at) = self.row_of(test) else { return Err(PlanError::NotRunning { test }) };
        self.release(at, test)?;
        self.pump(now, |effect| out.extend([effect]));
        Ok(())
    }

    /// Only active runs hold a slot.
    fn release(&mut self, at: usize, test: TestId) -> Result<(), PlanError> {
        let row = self.rows.get_mut(at).ok_or(PlanError::NotRunning { test })?;
        match row.state {
            State::Running { deadline, .. } => {
                with alloc = self.deadlines.1 { self.deadlines.0.remove(&(deadline, at)); }
            }
            State::Killing { .. } => {}
            State::Looking { .. } | State::Queued | State::Done => return Err(PlanError::NotRunning { test }),
        }
        row.state = State::Done;
        self.running -= 1;
        Ok(())
    }

    /// The driver's clock reached `now`: every run past its deadline is killed, in row order.
    pub fn tick(&mut self, now: Nanos, out: &mut impl Extend<Effect>) {
        #[cfg(test)]
        if self.plant == Plant::NoDeadline {
            return;
        }
        // A late tick can cover several start times. Emit in asked order across all of them.
        let mut due = GuardedVec::new_in(self.deadlines.1);
        while let Some(&(deadline, at)) = self.deadlines.0.first() {
            if deadline > now {
                break;
            }
            with alloc = self.deadlines.1 { self.deadlines.0.remove(&(deadline, at)); }
            due.push(at);
        }
        due.sort_unstable();
        for &at in due.as_slice() {
            if let Some(row) = self.rows.get_mut(at) {
                if let State::Running { started, .. } = row.state {
                    row.state = State::Killing { after: Nanos(now.0.saturating_sub(started.0)) };
                    out.extend([Effect::Kill { test: row.test }]);
                }
            }
        }
    }

    /// The earliest deadline of a run not yet killed: when the driver must call [`Plan::tick`].
    pub fn next_deadline(&self) -> Option<Nanos> {
        self.deadlines.0.first().map(|&(deadline, _)| deadline)
    }

    /// Every test let through has its outcome. Polling touches only the three counts,
    /// regardless of how many rows have already finished.
    pub fn done(&self) -> bool {
        self.decided && self.looking == 0 && self.running == 0 && self.queue.0.is_empty()
    }

    /// How many asked tests the filter, `--skip` or `--ignored` left out (libtest's "filtered out").
    pub const fn filtered_out(&self) -> u32 {
        self.filtered
    }

    /// Whether `--fail-fast` triggered after a failing test and halted starting remaining queued rows.
    pub const fn fail_fast_triggered(&self) -> bool {
        self.fail_fast_triggered
    }

    /// How many queued tests were not started because `--fail-fast` triggered.
    pub const fn fail_fast_skipped(&self) -> u32 {
        self.fail_fast_skipped
    }
}

#[cfg(test)]
#[test]
fn duplicate_moves_issue_one_lookup_and_completion_never_needs_the_rows() {
    use crate::test_support::must_ok;
    use crate::postings::{FnName, ReadName, encode};

    let alloc = blaze_own::testing::heap().alloc();
    let config = Config {
        width: 1, deadline: Nanos(100), run_all: false, ignored: Ignored::Skip, benches: false,
        filter: Filter::All, skip: &[], fail_fast: FailFast::Off,
    };
    let test = TestId([1; 32]);
    let asked = [Asked { test, path: "t", ignore: None, should_panic: ShouldPanic::No, bench: false }];
    let kept = [Kept { test, last: Last::Passed { address: Address([2; 32]) }, micros: 1 }];
    let least = Ask::Fn(FnName([3; 32]));
    let other = Ask::Read(ReadName([4; 32]));
    let bytes = must_ok(encode(&[(least, test), (other, test)], alloc), "encode postings");
    let postings = must_ok(Postings::open(bytes.as_slice()), "open postings");
    let mut plan = must_ok(Plan::new(config, alloc), "plan");
    let mut out = GuardedVec::new_in(alloc);
    must_ok(plan.decide(&asked, &kept, &[other, other, least, other], &postings, Nanos(0), &mut out), "decide");
    assert_eq!(out.as_slice(), &[Effect::Look { test }]);

    // An all-rows scan would incorrectly report completion on this empty slice.
    let rows = core::mem::replace(&mut plan.rows, GuardedVec::new_in(alloc));
    assert!(!plan.done());
    plan.rows = rows;
    must_ok(plan.looked(test, false, Nanos(0), &mut out), "miss");
    out.clear();
    must_ok(plan.ended(test, Ran { exit: Exit::Returned, keep: Ok(()), micros: 1 }, Nanos(1), &mut out), "end");
    assert_eq!(out.as_slice(), &[
        Effect::File { test },
        Effect::Report { test, outcome: Outcome::Passed { ran: Missed::Moved { ask: least }, kept: Ok(()) } },
    ]);
    assert!(plan.done());
}

/// The verdict of a run that ended by itself, by the Reference's "Testing attributes": a test
/// passes by returning, or, with `should_panic`, only by panicking, and with an expected text
/// only by a panic whose message holds it.
pub fn judge(should_panic: ShouldPanic<'_>, exit: Exit<'_>) -> Result<(), Failure> {
    match (should_panic, exit) {
        (ShouldPanic::No, Exit::Returned) => Ok(()),
        (ShouldPanic::No, Exit::Panicked { .. }) => Err(Failure::Panicked),
        (ShouldPanic::Yes | ShouldPanic::WithText(_), Exit::Returned) => Err(Failure::DidNotPanic),
        (ShouldPanic::Yes, Exit::Panicked { .. }) => Ok(()),
        (ShouldPanic::WithText(want), Exit::Panicked { text }) => match text.contains(want) {
            true => Ok(()),
            false => Err(Failure::PanicTextMissing),
        },
        (_, Exit::Signal { number }) => Err(Failure::Signal { number }),
        (_, Exit::Refused) => Err(Failure::Refused),
        (_, Exit::Killed) => Err(Failure::TimedOut { after: Nanos(0) }),
        (_, Exit::NoReport { code }) => Err(Failure::NoReport { code }),
    }
}
