//! `blaze test`'s drive loop (docs/plan/design/test.md, "End state", piece 16): one request's
//! test suites, from their records to the command's status, as a sans-IO state machine. Events
//! in ([`Event`]), effects out ([`Effect`]), the form of blaze-drive's request machine
//! (`Request::step`): the loop reads no clock (each step is given `now`), opens no file, starts
//! no process and hashes nothing. Its driver maps a suite to its store keys, answers asks, starts
//! and kills test processes (the zygote and child: blaze-run `zygote`, `child`) and writes what
//! the effects say, in their order.
//!
//! Per suite (a test unit), in the driver's order:
//! 1. [`Effect::Open`]: the suite's tests record (the fifth section of its `CrateScope` payload,
//!    names/sections.rs), each test's id (its `TestRun` base key, computed by the driver), its
//!    head record and its postings record (none: the suite never ran). Answered by
//!    [`Event::Opened`].
//! 2. With a head, [`Effect::Moved`]: the asks whose answers moved since the head (the
//!    functions whose code identity moved, from the check's settled records; the reads through
//!    `Head::moved_reads`). Answered by [`Event::Moved`]. Without a head nothing is kept, so
//!    nothing is asked.
//! 3. The suite's [`Plan`] decides: kept passes are reported at once, candidates are looked up
//!    ([`Effect::Look`], answered by [`Event::Looked`]), the rest run ([`Effect::Run`], answered
//!    by [`Event::Ended`] or [`Event::CannotRun`]), each with a deadline the driver keeps by
//!    calling [`TestLoop::next_deadline`] and stepping [`Event::Tick`]; a run past it is killed
//!    ([`Effect::Kill`]) and fails naming the deadline; the others go on.
//! 4. Each run's result is filed by blaze-run result.rs's rule ([`result::file`]): a kept pass
//!    in its address's pass slot, a failure in the failure slot BESIDE it, never over it; both at
//!    one address is one `Flaky` finding ([`Effect::Flaky`]). Nothing is run twice (rule 3).
//! 5. When a row moved (a run, an unsettled pass), the new head and postings are written
//!    ([`Effect::WriteHead`], [`Effect::WritePostings`]) after every [`Effect::File`] before them.
//!
//! The live driver supplies all selected rows to one bounded plan with [`TestLoop::begin_inventory`].
//! Each row keeps its suite and its position for reporting. A first-call code refusal clears
//! that row's previous pass and leaves the rest eligible. Reports are printed in inventory
//! order. [`Effect::Done`] includes test failures, tests that could not run and check errors.

#![cfg_attr(not(test), allow(dead_code, reason = "wired by the driver's lane: main.rs `command`'s test arm builds a `TestLoop` and performs its effects"))]

use core::fmt::{self, Write as _};

use blaze_own::Alloc;
use blaze_own::cap::String;
use crate::guarded::{Guarded, Scratch, dedup_sorted, guard};
use blaze_run::guarded::GuardedVec;
use blaze_run::head::{self, Head, HeadError, HeadRow, ReadDigest};
use blaze_run::plan::{self, Address, Asked, Config, Exit, Failure, Kept, Last, Outcome, Plan, PlanError, Ran};
use blaze_run::postings::{self, Ask, Postings, PostingsError, ReadName};
use blaze_run::report::{self, Ending, Entry, Format, NotRun, ReportError, Style};
use blaze_run::result::{self, AtAddress, Captured, Ended, Failed, Filing, Finding, Passed, Place, Refusal, ResultError, Slot, Verdict};
use blaze_run::{CheckoutKey, Nanos, TestId};
use blaze_scope::tests_record::{self, TestsRecord, TestsRecordError};

/// A suite, by its place in the request's list of test units (the driver's order).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct SuiteId(pub u32);

/// The request's settings.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LoopConfig<'r> {
    /// From test_args.rs `TestArgs::config`.
    pub plan: Config<'r>,
    pub style: Style,
    pub output: crate::test_args::OutputMode,
    /// `--list`: list what the filters let through; run nothing.
    pub list: bool,
    /// The checkout this request runs on: how a result and a finding name the run.
    pub run: CheckoutKey,
    /// How many suites the request asks.
    pub suites: u32,
}

/// Why a run the plan wanted could not be started at all. Never a pass.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CannotRun {
    /// No code for test bodies: the builder does not build them yet (test.md piece 8).
    BodiesNotBuilt,
    /// No zygote runs tests on this host yet (test.md piece 9).
    NoRunner,
    /// No test sandbox is built for this host, and no test runs unsandboxed (rule 9):
    /// test_run.rs `Runner` answers every run so without starting anything.
    NoSandbox,
    /// blaze refused the test's entry (blaze-ladder run/special/test_roots.rs): its words are
    /// printed on the line before the `NOT RUN` line (test_drive.rs `drive`).
    EntryRefused,
}

impl CannotRun {
    pub(crate) const fn words(self) -> &'static str {
        match self {
            CannotRun::BodiesNotBuilt => "the code builder cannot build test bodies yet (test.md, piece 8)",
            CannotRun::NoRunner => "no zygote runs tests on this host yet (test.md, piece 9)",
            CannotRun::NoSandbox => "no test sandbox is built for this host yet, and blaze runs no test unsandboxed (rule 9; test.md, piece 9)",
            CannotRun::EntryRefused => "blaze refuses its entry: the line before this one says why",
        }
    }
}

/// A test's process ended: what blaze-run's `Plan::ended` needs (`ran`), what the report needs
/// beyond it (`detail`, `output`), and what filing needs (`asks`, `reads`, `address`, `held`).
/// The zygote reads the child's descriptor-3 report (`TestEnded{test, verdict, entered}` on the
/// wire) and the driver answers the entered asks now to compute the address and read what it
/// holds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TestEnded<'e> {
    pub test: TestId,
    /// How it ended (`Exit::Killed` only after an [`Effect::Kill`]), whether its pass may be
    /// kept (the launcher's wrappers and the sandbox), its micros.
    pub ran: Ran<'e>,
    pub detail: Detail<'e>,
    /// Every function it entered (its mark stubs) and every outside read it made, in any order.
    pub asks: &'e [Ask],
    /// Each outside read it made and the digest it answered.
    pub reads: &'e [(ReadName, ReadDigest)],
    /// H(test, asks, answers now); `None` when the run's marks were not read (a kill before its
    /// report): such a failure is reported and not filed.
    pub address: Option<Address>,
    /// What `address` holds now: its pass and failure slots, opened (`AtAddress::EMPTY` when
    /// none).
    pub held: AtAddress<'e>,
    /// Its captured output.
    pub output: Captured<'e>,
}

/// What a failure's report says beyond the exit (plus any not-kept detail for impure passes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Detail<'e> {
    /// A panic's item-relative place (rule 71).
    pub place: Option<Place>,
    /// The same place as printed (`src/lib.rs:3:5`), made by the driver.
    pub at: Option<&'e str>,
    /// With `Exit::Refused`: what the sandbox refused, by kind, and the refused thing.
    pub refusal: Option<(Refusal, &'e str)>,
    /// With `Exit::NoReport`: how many bytes of a report came before it tore.
    pub torn: u64,
    /// Optional finer detail when `ran.keep.is_err()` (e.g. offending foreign C symbol name).
    pub not_kept_detail: Option<&'e str>,
}

impl Detail<'_> {
    pub(crate) const NONE: Detail<'static> = Detail { place: None, at: None, refusal: None, torn: 0, not_kept_detail: None };
}

/// What happened. `'r`: records the driver keeps mapped for the whole command; `'e`: this
/// event's own data.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Event<'r, 'e> {
    /// [`Effect::Open`]'s answer: the tests record's bytes (16-aligned), each test's id in its
    /// row order, the head and postings records (`None`: the store has none).
    Opened { suite: SuiteId, tests: &'r [u8], ids: &'r [TestId], head: Option<&'r [u8]>, postings: Option<&'r [u8]> },
    /// [`Effect::Moved`]'s answer: the asks whose answers moved since the head, in any order.
    Moved { suite: SuiteId, moved: &'e [Ask] },
    /// [`Effect::Look`]'s answer: whether a pass is filed at the address the test's last asks
    /// answer now.
    Looked { test: TestId, found: bool },
    /// [`Effect::Run`]'s answer: the run ended.
    Ended(TestEnded<'e>),
    /// [`Effect::Run`]'s answer: the run could not be started.
    CannotRun { test: TestId, why: CannotRun },
    /// blaze could not finish a run it started (a first call not built, a helper binary not
    /// served): the test's own NOT RUN. The process has been killed and reaped.
    NotRun { suite: SuiteId, test: TestId, why: crate::test_drive::NotRunCause<'e> },
    /// The driver's clock reached a deadline [`TestLoop::next_deadline`] named.
    Tick,
    /// The program's check ended with this many error findings (zero: it passed). Once.
    Checked { errors: u32 },
}

/// What the driver is to do, in order. File, WriteHead and WritePostings carry
/// blaze_run's encoded records intact to avoid copying them into a second buffer.
#[derive(Debug)]
pub(crate) enum Effect<'a> {
    /// Open the suite's records; answer [`Event::Opened`].
    Open { suite: SuiteId },
    /// Answer the head's asks now; answer [`Event::Moved`].
    Moved { suite: SuiteId },
    /// Answer the test's last asks (its head row's) now, look the address up; answer
    /// [`Event::Looked`].
    Look { suite: SuiteId, test: TestId, row: u32 },
    /// Run row `row` of the suite's tests record as its own process. Answer [`Event::Ended`] or
    /// [`Event::CannotRun`]. Runs started in one step may be forked as one batch. `deadline` is
    /// the plan's, absolute: the driver hands the pool (`zygote::Pool::ask`) the per-test
    /// allowance (`Config::deadline`), counted from the fork. On the pool's `TimedOut` the driver
    /// steps [`Event::Tick`] at this `deadline` (never one made from `after`) before the end.
    Run { suite: SuiteId, test: TestId, row: u32, deadline: Nanos },
    /// The run is past its deadline: write its threads' stacks, kill its process group, then
    /// answer [`Event::Ended`] with `Exit::Killed`.
    Kill { suite: SuiteId, test: TestId },
    /// Write `bytes` (a result record) into `slot` of `address`; a slot is written once.
    File { suite: SuiteId, test: TestId, address: Address, slot: Slot, bytes: GuardedVec<'a, u8>, output: Option<Scratch<'a, u8>> },
    /// File this `Flaky` finding (rule 81) on the test's item.
    Flaky { suite: SuiteId, finding: Finding },
    /// Print these bytes on the command's output.
    Print { text: Scratch<'a, u8> },
    /// Replace the suite's head record, after every `File` before it.
    WriteHead { suite: SuiteId, bytes: GuardedVec<'a, u8> },
    /// Replace the suite's postings record, after every `File` before it.
    WritePostings { suite: SuiteId, bytes: GuardedVec<'a, u8> },
    /// The request is answered.
    Done { status: Status },
}

/// The command's verdict.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Status {
    pub execution: crate::jit_test_runner::TestExecutionStats,
    /// Tests that passed (ran or cached).
    pub passed: u32,
    /// Tests that ran and failed.
    pub failed: u32,
    /// Tests ignored or benches skipped.
    pub ignored: u32,
    /// Tests the plan wanted run that could not be.
    pub not_run: u32,
    /// The check's error findings.
    pub check_errors: u32,
    /// The filters left out every test and none was asked (agents/kb/facts.jsonl vac-*): a
    /// request that ran nothing it was asked for is not a pass. A workspace with no test at all
    /// filters nothing out, so it stays a pass.
    pub matched_none: bool,
}

impl Status {
    /// Passed only when nothing failed, nothing was left unrun, the check found no error and
    /// the filters matched a test.
    pub(crate) const fn passed(&self) -> bool {
        self.failed == 0 && self.not_run == 0 && self.check_errors == 0 && !self.matched_none
    }
}

/// A protocol or record error: the loop stops. Each names the suite or the test.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum LoopError {
    /// An event that does not answer what the loop waits for.
    OutOfTurn { got: &'static str, waiting: &'static str },
    Tests { suite: SuiteId, error: TestsRecordError },
    /// The ids given are not one per tests-record row.
    Ids { suite: SuiteId, ids: usize, rows: usize },
    TwoIds { suite: SuiteId, test: TestId },
    Head { suite: SuiteId, error: HeadError },
    Postings { suite: SuiteId, error: PostingsError },
    Plan(PlanError),
    Report(ReportError),
    /// The shared report did not write its documented closing counts line.
    SummaryShape,
    Result { test: TestId, error: ResultError },
    /// An event names a test the current suite does not hold.
    UnknownTest { test: TestId },
    /// A kept pass ended with no address to file it at.
    NoAddress { test: TestId },
    /// `Exit::Refused` with no refusal named.
    RefusedUnnamed { test: TestId },
    /// The plan's verdict does not fit the exit (a panic verdict without a panic).
    Verdict { test: TestId },
    /// [`Event::Checked`] twice.
    CheckedTwice,
}

/// The first eight bytes of an id, in hex: how an error names a test.
struct Short<'b>(&'b [u8; 32]);

impl fmt::Display for Short<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(&self.0[..8]), f)
    }
}

impl fmt::Display for LoopError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoopError::OutOfTurn { got, waiting } => write!(f, "blaze test's loop got {got} while it waits for {waiting} (rule: test_loop.rs)"),
            LoopError::Tests { suite, error } => write!(f, "test suite {}: {error}", suite.0),
            LoopError::Ids { suite, ids, rows } => write!(f, "test suite {}: {ids} test ids for {rows} tests-record rows", suite.0),
            LoopError::TwoIds { suite, test } => write!(f, "test suite {}: two tests have the id {}", suite.0, Short(&test.0)),
            LoopError::Head { suite, error } => write!(f, "test suite {}: its head record: {error}", suite.0),
            LoopError::Postings { suite, error } => write!(f, "test suite {}: its postings record: {error}", suite.0),
            LoopError::Plan(error) => write!(f, "blaze test's plan: {error}"),
            LoopError::Report(error) => write!(f, "blaze test's report: {error}"),
            LoopError::SummaryShape => f.write_str("blaze test: the report is missing its closing test-result counts"),
            LoopError::Result { test, error } => write!(f, "test {}'s result record: {error}", Short(&test.0)),
            LoopError::UnknownTest { test } => write!(f, "an answer names test {}, which the current suite does not hold", Short(&test.0)),
            LoopError::NoAddress { test } => write!(f, "test {} passed and is kept, but its end gave no address to file it at", Short(&test.0)),
            LoopError::RefusedUnnamed { test } => write!(f, "test {} was refused by the sandbox, and its end names no refusal", Short(&test.0)),
            LoopError::Verdict { test } => write!(f, "test {}'s verdict does not fit how it ended", Short(&test.0)),
            LoopError::CheckedTwice => f.write_str("blaze test's loop was told the check's result twice"),
        }
    }
}

impl core::error::Error for LoopError {}

impl From<PlanError> for LoopError {
    fn from(error: PlanError) -> LoopError {
        LoopError::Plan(error)
    }
}

impl From<ReportError> for LoopError {
    fn from(error: ReportError) -> LoopError {
        LoopError::Report(error)
    }
}

/// A safeguard taken out, for the simulation's planted-bug controls. Always `None` outside tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// A head row's last failure is given to the plan as a kept pass.
    KeepFailures,
    /// A run that could not be started is reported as a pass.
    NotRunAsPass,
}

/// A head row moved in this request.
#[derive(Clone, Copy, Debug)]
struct Change {
    suite: SuiteId,
    test: TestId,
    /// None removes a row whose code did not build. Its former pass and asks cannot
    /// validate another run, even if an older pass still occupies the same address.
    last: Option<Last>,
    micros: u64,
    /// Its asks' range in the pool; `None`: the old row's asks stand.
    asks: Option<(usize, usize)>,
}

impl Change {
    fn unsettle(suite: SuiteId, row: head::RowRef) -> Option<Self> {
        let kept = row.kept;
        let last = head::unsettle(kept.last);
        (last != kept.last).then_some(Self {
            suite, test: kept.test, last: Some(last), micros: kept.micros, asks: None,
        })
    }
}

/// The suite being run.
struct Current<'a, 'r> {
    suite: SuiteId,
    /// Reports before this offset belong to earlier plans.
    first_entry: usize,
    /// A live request shares one pool across all suites. Its flat dispatch rows
    /// retain their actual suite for filing results and writing suite heads.
    owners: Option<&'r [SuiteId]>,
    /// Per-suite previous heads when running a shared inventory pool across suites.
    suite_heads: Option<&'r [Head<'r>]>,
    /// The tests record's rows, in row (path) order.
    asked: Scratch<'a, Asked<'r>>,
    /// (test id, row), sorted by id.
    by_id: Scratch<'a, (TestId, u32)>,
    head: Head<'r>,
    postings: Postings<'r>,
    plan: Plan<'a, 'r>,
    changes: Scratch<'a, Change>,
    pool: Scratch<'a, Ask>,
    reads: Scratch<'a, (ReadName, ReadDigest)>,
}

impl<'r> Current<'_, 'r> {
    fn row_of(&self, test: TestId) -> Result<u32, LoopError> {
        match self.by_id.binary_search_by(|(id, _)| id.cmp(&test)) {
            Ok(at) => Ok(self.by_id[at].1),
            Err(_) => Err(LoopError::UnknownTest { test }),
        }
    }

    fn path_of(&self, test: TestId) -> Result<&'r str, LoopError> {
        self.asked.get(bstd::int::idx(self.row_of(test)?)).map(|row| row.path).ok_or(LoopError::UnknownTest { test })
    }

    fn owner(&self, test: TestId) -> Result<SuiteId, LoopError> {
        match self.owners {
            Some(owners) => owners.get(bstd::int::idx(self.row_of(test)?)).copied().ok_or(LoopError::UnknownTest { test }),
            None => Ok(self.suite),
        }
    }

    fn head_of(&self, suite: SuiteId) -> Head<'r> {
        self.suite_heads
            .and_then(|heads| usize::try_from(suite.0).ok().and_then(|i| heads.get(i)).copied())
            .unwrap_or(self.head)
    }

    fn head_row(&self, test: TestId) -> Result<Option<head::RowRef>, LoopError> {
        let suite = self.owner(test)?;
        Ok(self.head_of(suite).row(test))
    }

    fn unsettle(&self, test: TestId) -> Result<Option<Change>, LoopError> {
        let owner = self.owner(test)?;
        Ok(self.head_of(owner).row(test).and_then(|row| Change::unsettle(owner, row)))
    }

    /// The run's asks and reads, kept for the new head.
    fn keep_asks(&mut self, ended: &TestEnded<'_>) -> (usize, usize) using alloc: Alloc<'_> {
        let start = self.pool.len();
        self.pool.extend_from_slice(ended.asks);
        self.reads.extend_from_slice(ended.reads);
        (start, ended.asks.len())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    /// Not begun.
    Idle,
    Opening(SuiteId),
    Moving(SuiteId),
    Running(SuiteId),
    /// Every suite is done; the check's result is awaited.
    Suites,
    Finished,
}

impl Phase {
    const fn says(self) -> &'static str {
        match self {
            Phase::Idle => "`begin`",
            Phase::Opening(_) => "a suite's records (`Opened`)",
            Phase::Moving(_) => "the moved asks (`Moved`)",
            Phase::Running(_) => "a look-up, a run's end or a tick",
            Phase::Suites => "the check's result (`Checked`)",
            Phase::Finished => "nothing: the request is answered",
        }
    }
}

impl Event<'_, '_> {
    const fn says(&self) -> &'static str {
        match self {
            Event::Opened { .. } => "`Opened`",
            Event::Moved { .. } => "`Moved`",
            Event::Looked { .. } => "`Looked`",
            Event::Ended(_) => "`Ended`",
            Event::CannotRun { .. } => "`CannotRun`",
            Event::NotRun { .. } => "`NotRun`",
            Event::Tick => "`Tick`",
            Event::Checked { .. } => "`Checked`",
        }
    }
}

/// Text into bytes in the loop's allocator.
pub(crate) struct Text<'v, 'a>(pub(crate) &'v mut Scratch<'a, u8>, pub(crate) Alloc<'a>);

struct Words<'v, 'a>(&'v mut Guarded<'a, String>);

impl fmt::Write for Words<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let alloc = self.0.1;
        with alloc = alloc { self.0.0.push_str(s); }
        Ok(())
    }
}

enum RefusalReason<'e> {
    BeforeStart(CannotRun),
    /// Started, then stopped by blaze (its code or its helper binary): its kept pass is dropped.
    Stopped(crate::test_drive::NotRunCause<'e>),
}

/// A test blaze started and could not finish ([`Event::NotRun`]), its words printed into the
/// request's frame so the report outlives every child.
struct NotBuilt<'a, 'r> {
    test: TestId,
    path: &'r str,
    /// The whole cause, as its NOT RUN line prints it.
    why: Guarded<'a, String>,
    /// The cause's class ([`crate::test_drive::NotRunCause::group`]), as the closing lines group it.
    group: Guarded<'a, String>,
    /// A helper binary not served, not code not built (counted apart).
    bin: bool,
}

/// How many causes and how many paths of a cause the closing block names, so the counts and
/// the grouped tests stay inside a terminal's last 30 lines whatever the suite's size.
const GROUPS_SHOWN: usize = 8;
const PATHS_SHOWN: usize = 3;

/// The class a failure is grouped under in the closing block.
const fn failure_group(why: Failure) -> &'static str {
    match why {
        Failure::Panicked => "panicked",
        Failure::DidNotPanic => "did not panic (should_panic)",
        Failure::PanicTextMissing => "panicked without the expected text",
        Failure::Signal { number } => match blaze_run::result::signal_name(number) {
            Some(name) => name,
            None => "killed by a signal",
        },
        Failure::Refused => "refused by the sandbox",
        Failure::TimedOut { .. } => "killed past its deadline",
        Failure::NoReport { .. } => "exited with no report",
    }
}

impl fmt::Write for Text<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        with alloc = self.1 { self.0.extend_from_slice(s.as_bytes()); }
        Ok(())
    }
}

/// One `blaze test` request. See the module's documentation.
pub(crate) struct TestLoop<'a, 'r> {
    config: LoopConfig<'r>,
    alloc: Alloc<'a>,
    phase: Phase,
    current: Option<Current<'a, 'r>>,
    /// The finished live plan's (test, inventory ordinal) index. The ordinal orders package,
    /// target and path independently, including when one package name prefixes another.
    inventory_rows: Option<Scratch<'a, (TestId, u32)>>,
    entries: Scratch<'a, Entry<'r>>,
    /// Per-entry owned detail strings for `Outcome::Passed { kept: Err(_), .. }` (indexed by
    /// entry index in `entries`), attached right before calling `report::summary_with`.
    not_kept_details: Scratch<'a, (usize, Guarded<'a, String>)>,
    details: Scratch<'a, (u32, Scratch<'a, u8>)>,
    not_run: Scratch<'a, NotRun<'r>>,
    /// The reason borrows the stopped child's instance only while it is printed into this
    /// request's frame. The report can then outlive every child, even when they finish early.
    not_built: Scratch<'a, NotBuilt<'a, 'r>>,
    flaky: Scratch<'a, Finding>,
    filtered: u32,
    failed: u32,
    fail_fast_skipped: u32,
    /// `--list`: tests and benches listed.
    listed: (u32, u32),
    checked: Option<u32>,
    /// The plan's effects of one call, translated at once.
    scratch: GuardedVec<'a, plan::Effect>,
    pub(crate) plant: Plant,
}

impl<'a, 'r> TestLoop<'a, 'r> {
    /// A request over `config.suites` suites. Refuses a plan of width 0.
    pub(crate) fn new(config: LoopConfig<'r>, alloc: Alloc<'a>) -> Result<TestLoop<'a, 'r>, LoopError> {
        // The plan's own check, once, before any suite: width 0 would start nothing.
        Plan::new(config.plan, alloc)?;
        Ok(TestLoop {
            config,
            alloc,
            phase: Phase::Idle,
            current: None,
            inventory_rows: None,
            entries: with alloc = alloc { Scratch::new() },
            not_kept_details: with alloc = alloc { Scratch::new() },
            details: with alloc = alloc { Scratch::new() },
            not_run: with alloc = alloc { Scratch::new() },
            not_built: with alloc = alloc { Scratch::new() },
            flaky: with alloc = alloc { Scratch::new() },
            filtered: 0,
            failed: 0,
            fail_fast_skipped: 0,
            listed: (0, 0),
            checked: None,
            scratch: GuardedVec::new_in(alloc),
            plant: Plant::None,
        })
    }

    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Starts: opens the first suite (or, with none, waits for the check).
    pub(crate) fn begin(&mut self, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        if self.phase != Phase::Idle {
            return Err(LoopError::OutOfTurn { got: "`begin`", waiting: self.phase.says() });
        }
        self.open(SuiteId(0), out)
    }

    /// Select each raw test path before qualifying its display name, then schedule all selected
    /// rows at one width using any previously persisted suite heads, postings, and moved asks.
    #[expect(clippy::too_many_arguments, reason = "inventory rows, suite heads, postings, and moved asks")]
    pub(crate) fn begin_inventory(
        &mut self,
        asked: Scratch<'a, Asked<'r>>,
        owners: &'r [SuiteId],
        suite_heads: &'r [Head<'r>],
        postings: Postings<'r>,
        moved: &[Ask],
        filtered: u32,
        now: Nanos,
        out: &mut Scratch<'a, Effect<'a>>,
    ) -> Result<(), LoopError> {
        if self.phase != Phase::Idle {
            return Err(LoopError::OutOfTurn { got: "`begin_inventory`", waiting: self.phase.says() });
        }
        let pool = SuiteId(u32::MAX);
        if asked.len() != owners.len() {
            return Err(LoopError::Ids { suite: pool, ids: owners.len(), rows: asked.len() });
        }
        let mut by_id = with alloc = self.alloc { Scratch::with_capacity(asked.len()) };
        for (row, one) in asked.iter().enumerate() {
            let row = u32::try_from(row).map_err(|_| ReportError::TooMany { count: asked.len() })?;
            with alloc = self.alloc {
                by_id.push((one.test, row));
            }
        }
        by_id.sort_unstable();
        for pair in by_id.windows(2) {
            if pair[0].0 == pair[1].0 {
                let (test, row) = pair[0];
                let suite = *owners.get(bstd::int::idx(row)).ok_or(LoopError::UnknownTest { test })?;
                return Err(LoopError::TwoIds { suite, test });
            }
        }
        let mut config = self.config.plan;
        config.filter = plan::Filter::All;
        config.skip = &[];
        if config.ignored == plan::Ignored::Only {
            config.ignored = plan::Ignored::Include;
        }
        self.filtered = filtered;
        self.current = Some(Current {
            first_entry: self.entries.len(),
            suite: pool, owners: Some(owners), suite_heads: Some(suite_heads), asked, by_id,
            plan: Plan::new(config, self.alloc)?, head: Head::EMPTY, postings,
            changes: with alloc = self.alloc { Scratch::new() },
            pool: with alloc = self.alloc { Scratch::new() },
            reads: with alloc = self.alloc { Scratch::new() },
        });
        self.decide(moved, now, out)
    }

    pub(crate) fn row_detail(&mut self, row: u32, text: Scratch<'a, u8>) {
        with alloc = self.alloc { self.details.push((row, text)); }
    }

    /// When the driver must step [`Event::Tick`]: the earliest deadline of a run not yet killed.
    /// A killed run still occupies its slot until reaped, even when this returns `None`.
    pub(crate) fn next_deadline(&self) -> Option<Nanos> {
        self.current.as_ref().and_then(|current| current.plan.next_deadline())
    }

    /// The request is answered ([`Effect::Done`] was given).
    pub(crate) fn finished(&self) -> bool {
        self.phase == Phase::Finished
    }

    /// One event at the driver's clock `now`.
    pub(crate) fn step(&mut self, event: Event<'r, '_>, now: Nanos, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let out_of_turn = |phase: Phase| LoopError::OutOfTurn { got: event.says(), waiting: phase.says() };
        match (event, self.phase) {
            (Event::Checked { errors }, _) => {
                if self.checked.is_some() {
                    return Err(LoopError::CheckedTwice);
                }
                self.checked = Some(errors);
                self.try_finish(out)
            }
            (Event::Opened { suite, tests, ids, head, postings }, Phase::Opening(want)) if suite == want => {
                self.opened(suite, tests, ids, head, postings, now, out)
            }
            (Event::Moved { suite, moved }, Phase::Moving(want)) if suite == want => self.decide(moved, now, out),
            (Event::Looked { test, found }, Phase::Running(_)) => {
                let current = current_of(&mut self.current, self.phase)?;
                current.plan.looked(test, found, now, &mut self.scratch)?;
                self.apply(None, out)?;
                self.after_run_step(out)
            }
            (Event::Ended(ended), Phase::Running(_)) => {
                let current = current_of(&mut self.current, self.phase)?;
                current.row_of(ended.test)?;
                current.plan.ended(ended.test, ended.ran, now, &mut self.scratch)?;
                self.apply(Some(&ended), out)?;
                self.after_run_step(out)
            }
            (Event::CannotRun { test, why }, Phase::Running(_)) => {
                self.cannot_run(test, RefusalReason::BeforeStart(why), now, out)?;
                self.after_run_step(out)
            }
            (Event::NotRun { suite, test, why }, Phase::Running(want)) if suite == want => {
                self.cannot_run(test, RefusalReason::Stopped(why), now, out)?;
                self.after_run_step(out)
            }
            (Event::Tick, Phase::Running(_)) => {
                let current = current_of(&mut self.current, self.phase)?;
                current.plan.tick(now, &mut self.scratch);
                self.apply(None, out)?;
                self.after_run_step(out)
            }
            (_, phase) => Err(out_of_turn(phase)),
        }
    }

    /// Opens `suite`, or ends the suites when it is past the last.
    fn open(&mut self, suite: SuiteId, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        if suite.0 >= self.config.suites {
            self.phase = Phase::Suites;
            return self.try_finish(out);
        }
        self.phase = Phase::Opening(suite);
        with alloc = self.alloc { out.push(Effect::Open { suite }); }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "one event's fields, each read once")]
    fn opened(
        &mut self,
        suite: SuiteId,
        tests: &'r [u8],
        ids: &'r [TestId],
        head: Option<&'r [u8]>,
        postings: Option<&'r [u8]>,
        now: Nanos,
        out: &mut Scratch<'a, Effect<'a>>,
    ) -> Result<(), LoopError> {
        let record = TestsRecord::open(tests).map_err(|error| LoopError::Tests { suite, error })?;
        if ids.len() != record.len() {
            return Err(LoopError::Ids { suite, ids: ids.len(), rows: record.len() });
        }
        let mut asked: Scratch<'a, Asked<'r>> = with alloc = self.alloc { Scratch::with_capacity(record.len()) };
        let mut by_id = with alloc = self.alloc { Scratch::with_capacity(record.len()) };
        for (at, id) in ids.iter().enumerate() {
            let Some(row) = record.row(at).map_err(|error| LoopError::Tests { suite, error })? else {
                return Err(LoopError::Ids { suite, ids: ids.len(), rows: at });
            };
            let should_panic = match row.should_panic {
                tests_record::ShouldPanic::No => plan::ShouldPanic::No,
                tests_record::ShouldPanic::Yes => plan::ShouldPanic::Yes,
                tests_record::ShouldPanic::WithMessage(text) => plan::ShouldPanic::WithText(text),
            };
            with alloc = self.alloc { asked.push(Asked { test: *id, path: row.path, ignore: row.ignore, should_panic, bench: row.bench }); }
            with alloc = self.alloc {
                let row = u32::try_from(at).map_err(|_| ReportError::TooMany { count: ids.len() })?;
                by_id.push((*id, row));
            }
        }
        by_id.sort_unstable();
        for pair in by_id.windows(2) {
            if pair[0].0 == pair[1].0 {
                return Err(LoopError::TwoIds { suite, test: pair[0].0 });
            }
        }
        let plan = Plan::new(self.config.plan, self.alloc)?;
        if self.config.list {
            return self.list(suite, &asked, &plan, out);
        }
        let head = match head {
            Some(bytes) => Head::open(bytes).map_err(|error| LoopError::Head { suite, error })?,
            None => Head::EMPTY,
        };
        let postings = match postings {
            Some(bytes) => Postings::open(bytes).map_err(|error| LoopError::Postings { suite, error })?,
            None => Postings::EMPTY,
        };
        let has_head = !head.is_empty();
        self.current = Some(Current {
            suite,
            first_entry: self.entries.len(),
            owners: None,
            suite_heads: None,
            asked,
            by_id,
            head,
            postings,
            plan,
            changes: with alloc = self.alloc { Scratch::new() },
            pool: with alloc = self.alloc { Scratch::new() },
            reads: with alloc = self.alloc { Scratch::new() },
        });
        if has_head {
            self.phase = Phase::Moving(suite);
            with alloc = self.alloc { out.push(Effect::Moved { suite }); }
            return Ok(());
        }
        // Nothing kept: nothing moved that matters.
        self.decide(&[], now, out)
    }

    /// `--list`: each test the filters let through, in path order; nothing runs.
    fn list(&mut self, suite: SuiteId, asked: &[Asked<'r>], plan: &Plan<'_, '_>, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let mut text = with alloc = self.alloc { Scratch::new() };
        let mut sink = Text(&mut text, self.alloc);
        for one in asked {
            if !plan.lets_through(one) {
                continue;
            }
            let kind = if one.bench { "bench" } else { "test" };
            match one.bench {
                true => self.listed.1 += 1,
                false => self.listed.0 += 1,
            }
            // A path is identifiers joined by `::`: nothing in it needs a JSON escape.
            let written = match self.config.style.format {
                Format::Text => fmt::write(&mut sink, format_args!("{}: {kind}\n", one.path)),
                Format::Json => fmt::write(&mut sink, format_args!("{{\"event\":\"listed\",\"path\":\"{}\",\"kind\":\"{kind}\"}}\n", one.path)),
            };
            written.map_err(|_| LoopError::Report(ReportError::Write))?;
        }
        if !text.is_empty() {
            with alloc = self.alloc { out.push(Effect::Print { text }); }
        }
        self.open(SuiteId(suite.0 + 1), out)
    }

    /// Hands the plan the asked tests, the head's rows and what moved.
    fn decide(&mut self, moved: &[Ask], now: Nanos, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let plant = self.plant;
        let alloc = self.alloc;
        let current = current_of(&mut self.current, self.phase)?;
        let mut kept: Scratch<'_, Kept> = with alloc = alloc { Scratch::new() };
        if let Some(heads) = current.suite_heads {
            for head in heads {
                with alloc = alloc { kept.extend_from_iter(head.rows().map(|row| row.kept)); }
            }
            kept.sort_unstable_by_key(|row| row.test);
        } else {
            with alloc = alloc { kept.extend_from_iter(current.head.rows().map(|row| row.kept)); }
        }
        // A remote receipt can carry the head alone for a local output-bearing pass.
        // An output request needs the result record before the plan can serve a hit.
        // Only force lookups for runnable rows. Plan needs the original Passed state
        // to emit Unsettle for a moved pass it filters, ignores or skips as a bench.
        if self.config.output != crate::test_args::OutputMode::Quiet && !self.config.plan.run_all {
            for one in current.asked.iter() {
                if current.plan.lets_through(one)
                    && (!one.bench || self.config.plan.benches)
                    && (one.ignore.is_none() || self.config.plan.ignored != plan::Ignored::Skip)
                {
                    if let Ok(at) = kept.binary_search_by_key(&one.test, |row| row.test) {
                        let row = &mut kept[at];
                        row.last = head::unsettle(row.last);
                    }
                }
            }
        }
        if plant == Plant::KeepFailures {
            for row in kept.iter_mut() {
                if row.last == Last::Failed {
                    row.last = Last::Passed { address: Address([0; 32]) };
                }
            }
        }
        let suite = current.suite;
        current.plan.decide(&current.asked, &kept, moved, &current.postings, now, &mut self.scratch)?;
        // Any previously passed test excluded from `current.asked` (e.g. filtered out by a raw-path
        // filter / `--skip` / `--ignored` before `begin_inventory`, or absent from today's tests
        // record) whose asks moved MUST be marked `Last::Unsettled` before `SuiteState` advances
        // `old_key` to `now_key`; otherwise a later unfiltered run would falsely report
        // `Cached(Unchanged)` (rule 21).
        if !moved.is_empty() {
            let mut named = GuardedVec::new_in(alloc);
            let mut unasked: Scratch<'_, TestId> = with alloc = alloc { Scratch::new() };
            for ask in moved {
                named.clear();
                current.postings.tests_of(*ask, &mut named);
                for &test in named.iter() {
                    if current.by_id.binary_search_by(|(id, _)| id.cmp(&test)).is_err() {
                        with alloc = self.alloc { unasked.push(test); }
                    }
                }
            }
            unasked.sort_unstable();
            dedup_sorted(&mut unasked);
            // Probe the smaller side of each intersection. Total probes are bounded
            // by the number of head rows, even for many tiny suites.
            let heads = current.suite_heads.unwrap_or_else(|| core::slice::from_ref(&current.head));
            for (idx, head) in heads.iter().enumerate() {
                let owner = if current.suite_heads.is_some() {
                    SuiteId(u32::try_from(idx).map_err(|_| ReportError::TooMany { count: heads.len() })?)
                } else {
                    current.suite
                };
                let mut invalidate = |row: head::RowRef| {
                    if let Some(change) = Change::unsettle(owner, row) {
                        with alloc = alloc { current.changes.push(change); }
                    }
                };
                if unasked.len() < head.len() {
                    for &test in unasked.iter() {
                        if let Some(row) = head.row(test) {
                            invalidate(row);
                        }
                    }
                } else {
                    for row in head.rows() {
                        if unasked.binary_search(&row.kept.test).is_ok() {
                            invalidate(row);
                        }
                    }
                }
            }
        }
        self.phase = Phase::Running(suite);
        self.apply(None, out)?;
        self.after_run_step(out)
    }

    /// A run that could not be started: reported as not run, never as a pass; its kept pass,
    /// if any, is unsettled (its asks moved and no pass stands at their new answers).
    fn cannot_run(&mut self, test: TestId, why: RefusalReason<'_>, now: Nanos, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let plant = self.plant;
        let current = current_of(&mut self.current, self.phase)?;
        let path = current.path_of(test)?;
        current.plan.not_run(test, now, &mut self.scratch)?;
        if let Some(row) = current.head_row(test)? {
            let last = match why {
                RefusalReason::BeforeStart(_) => Some(head::unsettle(row.kept.last)),
                RefusalReason::Stopped(_) => None,
            };
            if last != Some(row.kept.last) {
                let owner = current.owner(test)?;
                with alloc = self.alloc {
                    current.changes.push(Change { suite: owner, test, last, micros: row.kept.micros, asks: None });
                }
            }
        }
        match plant {
            Plant::NotRunAsPass => with alloc = self.alloc {
                self.entries.push(Entry {
                    test, path, outcome: Outcome::Passed { ran: plan::Missed::NoRecord, kept: Ok(()) }, not_kept_detail: None,
                });
            },
            Plant::None | Plant::KeepFailures => match why {
                RefusalReason::BeforeStart(why) => with alloc = self.alloc { self.not_run.push(NotRun { test, path, why: why.words() }); },
                RefusalReason::Stopped(cause) => {
                    let mut why = guard(String::new(), self.alloc);
                    write!(Words(&mut why), "{cause}").map_err(|_| LoopError::Report(ReportError::Write))?;
                    let mut group = guard(String::new(), self.alloc);
                    cause.group(&mut Words(&mut group)).map_err(|_| LoopError::Report(ReportError::Write))?;
                    let bin = matches!(cause, crate::test_drive::NotRunCause::Bin(_));
                    with alloc = self.alloc { self.not_built.push(NotBuilt { test, path, why, group, bin }); }
                }
            },
        }
        self.apply(None, out)
    }

    /// Translates the plan's effects of one call. `ended` is the run whose end the plan judged.
    fn apply(&mut self, ended: Option<&TestEnded<'_>>, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let mut effects = core::mem::replace(&mut self.scratch, GuardedVec::new_in(self.alloc));
        let mut result = Ok(());
        for effect in effects.iter() {
            result = self.one(*effect, ended, out);
            if result.is_err() {
                break;
            }
        }
        effects.clear();
        self.scratch = effects;
        result
    }

    fn one(&mut self, effect: plan::Effect, ended: Option<&TestEnded<'_>>, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let alloc = self.alloc;
        let run = self.config.run;
        let style = self.config.style;
        let current = current_of(&mut self.current, self.phase)?;
        let suite = current.suite;
        match effect {
            plan::Effect::Look { test } => {
                let row = current.row_of(test)?;
                let owner = current.owner(test)?;
                with alloc = self.alloc { out.push(Effect::Look { suite: owner, test, row }); }
            }
            plan::Effect::Start { test, deadline } => {
                let row = current.row_of(test)?;
                with alloc = self.alloc { out.push(Effect::Run { suite, test, row, deadline }); }
            }
            plan::Effect::Kill { test } => with alloc = self.alloc { out.push(Effect::Kill { suite, test }); },
            plan::Effect::Unsettle { test } => {
                if let Some(change) = current.unsettle(test)? {
                    with alloc = alloc { current.changes.push(change); }
                }
            }
            plan::Effect::File { test } => {
                // A kept pass: filed in its address's pass slot.
                let Some(ended) = ended.filter(|ended| ended.test == test) else { return Err(LoopError::NoAddress { test }) };
                let Some(address) = ended.address else { return Err(LoopError::NoAddress { test }) };
                let output = (self.config.output != crate::test_args::OutputMode::Quiet && ended.output.total != 0)
                    .then(|| crate::test_cache::encode_pass_output(ended.output, alloc));
                let pass = Verdict::Pass(Passed {
                    run,
                    micros: ended.ran.micros,
                    kept: Ok(()),
                    output: output.as_ref().map(|bytes| crate::test_cache::pass_output_key(bytes).0.0),
                });
                let asks = with alloc = alloc { current.keep_asks(ended) };
                let owner = current.owner(test)?;
                with alloc = alloc {
                    current.changes.push(Change { suite: owner, test, last: Some(Last::Passed { address }), micros: ended.ran.micros, asks: Some(asks) });
                }
                file(owner, test, address, &ended.held, &pass, output, alloc, out, &mut self.flaky)?;
            }
            plan::Effect::Report { test, outcome } => {
                let path = current.path_of(test)?;
                let ended = ended.filter(|ended| ended.test == test);
                if let Some(ended) = ended.filter(|end| {
                    self.config.output != crate::test_args::OutputMode::Quiet
                        && matches!(outcome, Outcome::Passed { .. })
                        && end.output.total != 0
                }) {
                    let mut text = with alloc = alloc { Scratch::new() };
                    report::passed_output(&mut Text(&mut text, self.alloc), style.format, path, ended.output).map_err(ReportError::from)?;
                    with alloc = self.alloc { out.push(Effect::Print { text }); }
                }
                match (outcome, ended) {
                    (Outcome::Failed { why, .. }, Some(ended)) => {
                        let failed = failed_of(ended, why, run)?;
                        let mut text = with alloc = alloc { Scratch::new() };
                        report::failure(&mut Text(&mut text, self.alloc), style, &Ending { test, path, failed, at: ended.detail.at })?;
                        if current.owners.is_some() {
                            with alloc = self.alloc { self.details.push((current.row_of(test)?, text)); }
                        } else {
                            with alloc = self.alloc { out.push(Effect::Print { text }); }
                        }
                        let asks = with alloc = alloc { current.keep_asks(ended) };
                        let owner = current.owner(test)?;
                        with alloc = alloc {
                            current.changes.push(Change { suite: owner, test, last: Some(Last::Failed), micros: ended.ran.micros, asks: Some(asks) });
                        }
                        // Filed BESIDE any pass at its address; a kill before the marks were read
                        // has no address and is reported only.
                        if let Some(address) = ended.address {
                            file(owner, test, address, &ended.held, &Verdict::Fail(failed), None, alloc, out, &mut self.flaky)?;
                        }
                        self.failed += 1;
                    }
                    (Outcome::Failed { .. }, None) => return Err(LoopError::Verdict { test }),
                    (Outcome::Passed { kept: Err(why), .. }, Some(ended)) => {
                        let asks = with alloc = alloc { current.keep_asks(ended) };
                        let owner = current.owner(test)?;
                        with alloc = alloc {
                            current.changes.push(Change { suite: owner, test, last: Some(Last::NotKept(why)), micros: ended.ran.micros, asks: Some(asks) });
                        }
                        if let Some(detail) = ended.detail.not_kept_detail.filter(|detail| !detail.is_empty()) {
                            with alloc = self.alloc { self.not_kept_details.push((self.entries.len(), guard(String::from_str(detail), alloc))); }
                        }
                    }
                    (Outcome::Passed { .. }, _) | (Outcome::Cached(_) | Outcome::Ignored | Outcome::Bench, _) => {}
                }
                with alloc = self.alloc { self.entries.push(Entry { test, path, outcome, not_kept_detail: None }); }
            }
        }
        Ok(())
    }

    /// After a step of the running suite: when every test has its outcome, the suite's records
    /// are written and the next suite is opened.
    fn after_run_step(&mut self, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let done = matches!(&self.current, Some(current) if current.plan.done());
        if !done {
            return Ok(());
        }
        let Some(mut current) = self.current.take() else { return Ok(()) };
        self.filtered += current.plan.filtered_out();
        let skipped = current.plan.fail_fast_skipped();
        self.fail_fast_skipped = self.fail_fast_skipped.saturating_add(skipped);
        if skipped != 0 {
            // Fail-fast drops queued rows and late lookup misses without a report.
            // A cache hit has a report but no change, and a refusal can have a
            // change but no report. Preserve both before grouping by owner so
            // even a suite with only abandoned passes gets a replacement head.
            let mut decided = with alloc = self.alloc {
                let mut ids = Scratch::new();
                let entries = self.entries.get(current.first_entry..).ok_or(LoopError::SummaryShape)?;
                ids.extend_from_iter(entries.iter().map(|entry| entry.test));
                ids.extend_from_iter(current.changes.iter().map(|change| change.test));
                ids
            };
            decided.sort_unstable();
            for one in current.asked.iter() {
                let test = one.test;
                if !current.plan.lets_through(one) || decided.binary_search(&test).is_ok() {
                    continue;
                }
                if let Some(change) = current.unsettle(test)? {
                    with alloc = self.alloc { current.changes.push(change); }
                }
            }
        }
        if current.owners.is_some() {
            let mut changes = with alloc = self.alloc {
                let mut changes = Scratch::with_capacity(current.changes.len());
                changes.extend_from_iter(current.changes.iter().map(|change| (change.suite, *change)));
                changes
            };
            changes.sort_unstable_by_key(|(suite, change)| (*suite, change.test));
            for group in crate::adjacent_runs(changes.as_slice(), |a, b| a.0 == b.0) {
                let Some(&(owner, _)) = group.first() else { continue };
                current.suite = owner;
                current.head = current.head_of(owner);
                current.changes.clear();
                with alloc = self.alloc {
                    current.changes.extend_from_iter(group.iter().map(|(_, change)| *change));
                }
                write_records(&mut current, self.alloc, out)?;
            }
            self.details.sort_unstable_by_key(|(row, _)| core::cmp::Reverse(*row));
            while let Some((_, text)) = self.details.pop() {
                with alloc = self.alloc { out.push(Effect::Print { text }); }
            }
            self.inventory_rows = Some(current.by_id);
            self.phase = Phase::Suites;
            return self.try_finish(out);
        } else if !current.changes.is_empty() {
            write_records(&mut current, self.alloc, out)?;
        }
        self.open(SuiteId(current.suite.0 + 1), out)
    }

    pub(crate) fn path_of_row(&self, row: u32) -> Option<&'r str> {
        let current = self.current.as_ref()?;
        current.asked.get(usize::try_from(row).ok()?).map(|a| a.path)
    }

    pub(crate) fn entries(&self) -> &[Entry<'r>] {
        self.entries.as_slice()
    }

    pub(crate) fn pass_output_format(&self) -> Option<Format> {
        (self.config.output != crate::test_args::OutputMode::Quiet).then_some(self.config.style.format)
    }

    pub(crate) fn not_run(&self) -> &[NotRun<'r>] {
        self.not_run.as_slice()
    }

    pub(crate) fn not_built_len(&self) -> usize {
        self.not_built.len()
    }

    pub(crate) fn not_built_at(&self, idx: usize) -> Option<(TestId, &'r str, &str)> {
        self.not_built.get(idx).map(|row| (row.test, row.path, row.group.0.as_str()))
    }

    pub(crate) fn owner_of_test(&self, test: TestId) -> Option<SuiteId> {
        self.current.as_ref()?.owner(test).ok()
    }

    pub(crate) const fn fail_fast_skipped(&self) -> u32 {
        self.fail_fast_skipped
    }

    /// Builds a slice of [`Entry`] values with any recorded `not_kept_detail` strings attached
    /// (borrowing from `self.not_kept_details`).
    fn report_entries<'s>(&'s self) -> Scratch<'a, Entry<'s>> {
        let mut out: Scratch<'a, Entry<'s>> = with alloc = self.alloc { Scratch::with_capacity(self.entries.len()) };
        with alloc = self.alloc { out.extend_from_slice(self.entries.as_slice()); }
        for (idx, detail) in self.not_kept_details.iter() {
            if let Some(entry) = out.get_mut(*idx) {
                entry.not_kept_detail = Some(detail.0.as_str());
            }
        }
        out
    }

    /// Interleave the shared reporter's ordinary results with first-call refusals in
    /// identity order. The ordinary result lines and accounting fields stay verbatim.
    fn ordered_summary(&self, out: &mut Scratch<'a, u8>) -> Result<(), LoopError> {
        let style = self.config.style;
        let json = style.format == Format::Json;
        let mut refused = with alloc = self.alloc { Scratch::with_capacity(self.not_run.len() + self.not_built.len()) };
        let mut order = with alloc = self.alloc { Scratch::with_capacity(refused.capacity() + self.entries.len()) };
        for &row in self.not_run.iter() {
            with alloc = self.alloc { refused.push(row); }
            with alloc = self.alloc { order.push((row.path, row.test, Some(false), "")); }
        }
        for NotBuilt { test, path, why, .. } in self.not_built.iter() {
            // In the text form the driver prints this typed cause itself, which may contain
            // several lines. In JSON the report escapes it into one event.
            with alloc = self.alloc { refused.push(NotRun { test: *test, path, why: if json { why.0.as_str() } else { "" } }); }
            with alloc = self.alloc { order.push((*path, *test, Some(true), why.0.as_str())); }
        }
        let mut has_not_kept = false;
        for entry in self.entries.iter() {
            let is_not_kept = matches!(entry.outcome, Outcome::Passed { kept: Err(_), .. });
            if is_not_kept {
                has_not_kept = true;
            }
            if json || matches!(entry.outcome, Outcome::Failed { .. }) || (style.verbose && is_not_kept) {
                with alloc = self.alloc { order.push((entry.path, entry.test, None, "")); }
            }
        }
        let mut rendered = guard(String::new(), self.alloc);
        let entries = self.report_entries();
        report::summary_with(&mut Words(&mut rendered), style, &entries, self.filtered, &self.flaky, &refused, self.alloc)?;
        // summary_with emits the refusals first and the ordinary rows second, each sorted
        // by (path, test), then flaky findings and one closing line (plus an optional collapsed
        // `note` footer when `!json && !style.verbose && has_not_kept`). Both iterators borrow
        // the same buffer. Consume one line per typed row without inspecting child output.
        let mut refusals = rendered.0.as_str().split_inclusive('\n');
        let mut ordinary = refusals.clone().skip(refused.len());
        order.sort_unstable_by_key(|&(path, test, _, _)| (path, test));
        let mut lines = with alloc = self.alloc { Scratch::with_capacity(order.len()) };
        for (path, test, refusal, why) in order.iter().copied() {
            let line = match refusal {
                Some(_) => refusals.next(),
                None => ordinary.next(),
            }.ok_or(LoopError::SummaryShape)?;
            with alloc = self.alloc { lines.push((self.ordinal(test)?, path, test, line, if !json && refusal == Some(true) { Some(why) } else { None })); }
        }
        lines.sort_unstable_by_key(|&(ordinal, path, test, _, _)| (ordinal, path, test));
        for (_, path, _, line, why) in lines.iter().copied() {
            if let Some(why) = why {
                let label = if style.colour { "\x1b[1;31mNOT RUN\x1b[0m" } else { "NOT RUN" };
                writeln!(Text(out, self.alloc), "{label} {path}: {why}").map_err(ReportError::from)?;
            } else {
                with alloc = self.alloc { out.extend_from_slice(line.as_bytes()); }
            }
        }
        let mut findings = with alloc = self.alloc { Scratch::with_capacity(self.flaky.len()) };
        with alloc = self.alloc { findings.extend_from_iter(self.flaky.iter().map(|finding| finding.flaky.test)); }
        findings.sort_unstable();
        let mut flaky_lines = with alloc = self.alloc { Scratch::with_capacity(findings.len()) };
        for test in findings.iter().copied() {
            let line = ordinary.next().ok_or(LoopError::SummaryShape)?;
            with alloc = self.alloc { flaky_lines.push((self.ordinal(test)?, test, line)); }
        }
        flaky_lines.sort_by_key(|&(ordinal, test, _)| (ordinal, test));
        for (_, _, line) in flaky_lines.iter().copied() {
            with alloc = self.alloc { out.extend_from_slice(line.as_bytes()); }
        }
        let counts = ordinary.next().ok_or(LoopError::SummaryShape)?;
        let count = self.not_built.len();
        let bins = self.not_built.iter().filter(|row| row.bin).count();
        let code = count - bins;
        if count == 0 {
            with alloc = self.alloc { out.extend_from_slice(counts.as_bytes()); }
        } else if json {
            let counts = counts.strip_suffix("}\n").ok_or(LoopError::SummaryShape)?;
            writeln!(Text(out, self.alloc), "{counts},\"not_built\":{code},\"not_served\":{bins}}}").map_err(ReportError::from)?;
        } else {
            let (ran, accounting) = counts.split_once("; ").ok_or(LoopError::SummaryShape)?;
            let (accounting, _) = accounting.rsplit_once("; ").ok_or(LoopError::SummaryShape)?;
            write!(Text(out, self.alloc), "{ran}").map_err(ReportError::from)?;
            if code > 0 {
                write!(Text(out, self.alloc), ", {code} not run (code not built)").map_err(ReportError::from)?;
            }
            if bins > 0 {
                write!(Text(out, self.alloc), ", {bins} not run (helper binary not served)").map_err(ReportError::from)?;
            }
            write!(Text(out, self.alloc), "; {accounting}").map_err(ReportError::from)?;
            if !self.not_run.is_empty() {
                write!(Text(out, self.alloc), "; {} could not be run yet", self.not_run.len()).map_err(ReportError::from)?;
            }
            with alloc = self.alloc { out.push(b'\n'); }
        }
        if !json && !style.verbose && has_not_kept {
            let note = ordinary.next().ok_or(LoopError::SummaryShape)?;
            with alloc = self.alloc { out.extend_from_slice(note.as_bytes()); }
        }
        if ordinary.next().is_some() {
            return Err(LoopError::SummaryShape);
        }
        Ok(())
    }

    pub(crate) fn ordinal(&self, test: TestId) -> Result<u32, LoopError> {
        let Some(rows) = &self.inventory_rows else { return Ok(0) };
        rows.binary_search_by_key(&test, |&(id, _)| id)
            .map(|index| rows[index].1)
            .map_err(|_| LoopError::UnknownTest { test })
    }

    /// Closes the summary in `text` (whose last line is the counts line, optionally followed by
    /// one collapsed `note  ... not cached (...) · pass --verbose to list` footer line): in the
    /// text form the failed and not-run tests grouped by cause go just above the counts line, so
    /// a whole run's verdict sits in its last lines (at most 2 + 2 * ([`GROUPS_SHOWN`] + 1)
    /// before the counts); when the filters matched no test or the check found errors, the counts
    /// line says FAILED and why (never green `test result: ok`).
    fn close(&self, text: &mut Scratch<'a, u8>, matched_none: bool, check_errors: u32) -> Result<(), LoopError> {
        let style = self.config.style;
        let json = style.format == Format::Json;
        let mut last = with alloc = self.alloc { pop_last_line(text)? };
        let trailing_note = if !json && is_not_kept_note(last.as_slice()) {
            let note = last;
            last = with alloc = self.alloc { pop_last_line(text)? };
            Some(note)
        } else {
            None
        };
        if !json {
            self.groups(text)?;
        }
        if matched_none || check_errors > 0 {
            let (from, to): (&str, &str) = match (json, style.colour) {
                (true, _) => ("\"result\":\"ok\"", "\"result\":\"FAILED\""),
                (false, true) => ("test result: \x1b[32mok\x1b[0m", "test result: \x1b[1;31mFAILED\x1b[0m"),
                (false, false) => ("test result: ok", "test result: FAILED"),
            };
            let from = from.as_bytes();
            if let Some(found) = last.windows(from.len()).position(|w| w == from) {
                // `from` replaced by `to` in place: the tail after it kept, the two joined around `to`.
                with alloc = self.alloc { replace_marker(&mut last, found, from.len(), to.as_bytes()); }
            } else if matched_none {
                return Err(LoopError::SummaryShape);
            }
            // Drop the line's end ("}\n" in JSON, "\n" in text) and close it with the reason(s).
            let suffix = if json { 2 } else { 1 };
            let keep = last.len().checked_sub(suffix).ok_or(LoopError::SummaryShape)?;
            last.truncate(keep);
            if matched_none {
                let filtered = self.filtered;
                let part = if json {
                    fmt::write(&mut Text(&mut last, self.alloc), format_args!(",\"matched_none\":true"))
                } else {
                    fmt::write(&mut Text(&mut last, self.alloc), format_args!("; the filters matched no test of the {filtered} there (nothing asked was run: not a pass)"))
                };
                part.map_err(|_| LoopError::Report(ReportError::Write))?;
            }
            if check_errors > 0 {
                let noun = if check_errors == 1 { "error" } else { "errors" };
                let part = if json {
                    fmt::write(&mut Text(&mut last, self.alloc), format_args!(",\"check_errors\":{check_errors}"))
                } else {
                    fmt::write(&mut Text(&mut last, self.alloc), format_args!("; the check found {check_errors} {noun}"))
                };
                part.map_err(|_| LoopError::Report(ReportError::Write))?;
            }
            let end: &[u8] = if json { b"}\n" } else { b"\n" };
            with alloc = self.alloc { last.extend_from_slice(end); }
        }
        with alloc = self.alloc { text.extend_from_slice(last.as_slice()); }
        if let Some(note) = trailing_note {
            with alloc = self.alloc { text.extend_from_slice(note.as_slice()); }
        }
        if !json && self.fail_fast_skipped > 0 {
            let skipped = self.fail_fast_skipped;
            let noun = if skipped == 1 { "test" } else { "tests" };
            fmt::write(&mut Text(text, self.alloc), format_args!("note  {skipped} queued {noun} not started (--fail-fast)\n"))
                .map_err(|_| LoopError::Report(ReportError::Write))?;
        }
        Ok(())
    }

    /// The failed and not-run tests grouped by cause, the largest group first: one line per
    /// cause with its count and its first [`PATHS_SHOWN`] paths, at most [`GROUPS_SHOWN`] causes.
    fn groups(&self, out: &mut Scratch<'a, u8>) -> Result<(), LoopError> {
        with alloc = self.alloc {
            let colour = self.config.style.colour;
            let mut not_run = Scratch::with_capacity(self.not_run.len() + self.not_built.len());
            for row in self.not_run.iter() {
                not_run.push((row.why, row.path));
            }
            for row in self.not_built.iter() {
                not_run.push((row.group.0.as_str(), row.path));
            }
            let mut failed = Scratch::new();
            for entry in self.entries.iter() {
                if let Outcome::Failed { why, .. } = entry.outcome {
                    failed.push((failure_group(why), entry.path));
                }
            }
            for (label, mut rows) in [("NOT RUN", not_run), ("FAILED", failed)] {
                if rows.is_empty() {
                    continue;
                }
                rows.sort_unstable();
                let mut causes = Scratch::new();
                for group in crate::adjacent_runs(rows.as_slice(), |a, b| a.0 == b.0) {
                    let Some(&(cause, _)) = group.first() else { continue };
                    causes.push((group.len(), cause, group));
                }
                // Causes are distinct, so the order is total.
                causes.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(b.1)));
                write_groups(&mut Text(&mut *out, self.alloc), label, colour, rows.len(), &causes).map_err(|_| LoopError::Report(ReportError::Write))?;
            }
        }
        Ok(())
    }

    /// The summary of a request blaze stopped before every test had an outcome (a fault of
    /// the suite's, test_drive.rs `DriveError::OneStopped` or `Ctrl-C`): NEVER emits green
    /// `test result: ok.`; prints amber/red `test result: INCOMPLETE (N passed before abort)`
    /// (plus any failure/not-run groupings and optional collapsed `note` footer) so the run's
    /// aborted verdict is unmistakable right above the single crisp error line.
    pub(crate) fn stopped_summary(&self) -> Result<Scratch<'a, u8>, LoopError> {
        let mut text = with alloc = self.alloc { Scratch::new() };
        if self.config.list {
            return Ok(text);
        }
        let style = self.config.style;
        let mut refused = with alloc = self.alloc { Scratch::with_capacity(self.not_run.len() + self.not_built.len()) };
        with alloc = self.alloc {
            for &row in self.not_run.iter() {
                refused.push(row);
            }
        }
        for row in self.not_built.iter() {
            with alloc = self.alloc { refused.push(NotRun { test: row.test, path: row.path, why: row.why.0.as_str() }); }
        }
        let entries = self.report_entries();
        report::summary_with(&mut Text(&mut text, self.alloc), style, &entries, self.filtered, &self.flaky, &refused, self.alloc)?;
        self.close(&mut text, false, 0)?;
        let had = self.entries.len() + refused.len();
        let mut passed = 0u32;
        let mut failed = 0u32;
        for entry in self.entries.iter() {
            match entry.outcome {
                Outcome::Passed { .. } | Outcome::Cached(_) => passed = passed.saturating_add(1),
                Outcome::Failed { .. } => failed = failed.saturating_add(1),
                Outcome::Ignored | Outcome::Bench => {}
            }
        }
        let not_run = refused.len();
        match style.format {
            Format::Text => {
                let last = with alloc = self.alloc { pop_last_line(&mut text)? };
                let trailing_note = if is_not_kept_note(last.as_slice()) {
                    let _ = with alloc = self.alloc { pop_last_line(&mut text)? };
                    Some(last)
                } else {
                    None
                };
                let label = match (style.colour, failed > 0 || not_run > 0) {
                    (true, false) => "\x1b[1;33mINCOMPLETE\x1b[0m",
                    (true, true) => "\x1b[1;31mINCOMPLETE\x1b[0m",
                    (false, _) => "INCOMPLETE",
                };
                let written = match (failed, not_run) {
                    (0, 0) => fmt::write(
                        &mut Text(&mut text, self.alloc),
                        format_args!("test result: {label} ({passed} passed before abort)\n"),
                    ),
                    (f, 0) => fmt::write(
                        &mut Text(&mut text, self.alloc),
                        format_args!("test result: {label} ({passed} passed, {f} failed before abort)\n"),
                    ),
                    (0, nr) => fmt::write(
                        &mut Text(&mut text, self.alloc),
                        format_args!("test result: {label} ({passed} passed, {nr} not run before abort)\n"),
                    ),
                    (f, nr) => fmt::write(
                        &mut Text(&mut text, self.alloc),
                        format_args!("test result: {label} ({passed} passed, {f} failed, {nr} not run before abort)\n"),
                    ),
                };
                written.map_err(|_| LoopError::Report(ReportError::Write))?;
                if let Some(note) = trailing_note {
                    with alloc = self.alloc { text.extend_from_slice(note.as_slice()); }
                }
            }
            Format::Json => {
                let mut last = with alloc = self.alloc { pop_last_line(&mut text)? };
                let from = b"\"result\":\"ok\"";
                if let Some(found) = last.windows(from.len()).position(|w| w == from) {
                    with alloc = self.alloc { replace_marker(&mut last, found, from.len(), b"\"result\":\"incomplete\""); }
                }
                with alloc = self.alloc { text.extend_from_slice(last.as_slice()); }
                fmt::write(&mut Text(&mut text, self.alloc), format_args!("{{\"event\":\"stopped\",\"had_outcome\":{had}}}\n"))
                    .map_err(|_| LoopError::Report(ReportError::Write))?;
            }
        }
        Ok(text)
    }

    /// After the last suite and the check: the summary and the status.
    fn try_finish(&mut self, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
        let (Phase::Suites, Some(check_errors)) = (self.phase, self.checked) else { return Ok(()) };
        let mut text = with alloc = self.alloc { Scratch::new() };
        if self.config.list {
            let (tests, benches) = self.listed;
            let written = match self.config.style.format {
                Format::Text => fmt::write(&mut Text(&mut text, self.alloc), format_args!("{tests} tests, {benches} benchmarks\n")),
                Format::Json => fmt::write(&mut Text(&mut text, self.alloc), format_args!("{{\"event\":\"listed_summary\",\"tests\":{tests},\"benches\":{benches}}}\n")),
            };
            written.map_err(|_| LoopError::Report(ReportError::Write))?;
        } else if self.inventory_rows.is_none() && self.not_built.is_empty() {
            let entries = self.report_entries();
            report::summary_with(&mut Text(&mut text, self.alloc), self.config.style, &entries, self.filtered, &self.flaky, &self.not_run, self.alloc)?;
        } else {
            self.ordered_summary(&mut text)?;
        }
        let matched_none = !self.config.list
            && self.filtered > 0
            && self.entries.is_empty()
            && self.not_run.is_empty()
            && self.not_built.is_empty();
        if !self.config.list {
            self.close(&mut text, matched_none, check_errors)?;
        }
        with alloc = self.alloc { out.push(Effect::Print { text }); }
        let mut passed = 0u32;
        let mut ignored = 0u32;
        let mut execution = crate::jit_test_runner::TestExecutionStats::default();
        for entry in self.entries.iter() {
            if crate::affected_tests::skipped_unaffected(entry.outcome) {
                execution.tests_skipped_unaffected += 1;
            }
            match entry.outcome {
                Outcome::Cached(_) => passed = passed.saturating_add(1),
                Outcome::Passed { .. } => {
                    passed = passed.saturating_add(1);
                    execution.tests_passed += 1;
                }
                Outcome::Ignored | Outcome::Bench => ignored = ignored.saturating_add(1),
                Outcome::Failed { .. } => execution.tests_failed += 1,
            }
        }
        execution.tests_executed = execution.tests_passed + execution.tests_failed;
        // The current driver runs every executed row through the process runner.
        execution.tests_isolated_fallback = execution.tests_executed;
        let not_run = self.not_run.len() + self.not_built.len();
        let status = Status {
            execution,
            passed,
            failed: self.failed,
            ignored,
            not_run: u32::try_from(not_run).map_err(|_| ReportError::TooMany { count: not_run })?,
            check_errors,
            matched_none,
        };
        self.phase = Phase::Finished;
        with alloc = self.alloc { out.push(Effect::Done { status }); }
        Ok(())
    }
}

// Both status replacements lengthen the marker, so move the suffix once in place.
fn replace_marker(line: &mut blaze_own::cap::Vec<u8>, at: usize, old: usize, marker: &[u8]) using alloc: Alloc<'_> {
    let end = line.len();
    line.resize(end + (marker.len() - old), 0);
    line.copy_within(at + old..end, at + marker.len());
    line[at..at + marker.len()].copy_from_slice(marker);
}

/// Pops the final `\n`-terminated line from `text`.
fn pop_last_line<'a>(text: &mut Scratch<'a, u8>) -> Result<Scratch<'a, u8>, LoopError> using alloc: Alloc<'a> {
    let body = text.len().checked_sub(1).filter(|&end| text.get(end) == Some(&b'\n')).ok_or(LoopError::SummaryShape)?;
    let at = text.get(..body).and_then(|head| head.iter().rposition(|&b| b == b'\n')).map_or(0, |at| at + 1);
    let mut line = Scratch::with_capacity(text.len() - at);
    line.extend_from_slice(&text[at..]);
    text.truncate(at);
    Ok(line)
}

/// Whether `line` is the collapsed `note  <N> tests not cached (...) · pass --verbose to list`
/// footer line emitted by `blaze_run::report` when `!style.verbose`.
fn is_not_kept_note(line: &[u8]) -> bool {
    let a = b"not cached (";
    let b = b"--verbose to list";
    line.windows(a.len()).any(|w| w == a) && line.windows(b.len()).any(|w| w == b)
}

/// One kind's block of [`TestLoop::groups`]: a header, then one line per cause (count, cause,
/// first paths), the causes past [`GROUPS_SHOWN`] folded into one line.
fn write_groups(w: &mut Text<'_, '_>, label: &str, colour: bool, tests: usize, causes: &[(usize, &str, &[(&str, &str)])]) -> fmt::Result {
    let (on, off) = if colour { ("\x1b[1;31m", "\x1b[0m") } else { ("", "") };
    writeln!(w, "{on}{label}{off} by cause: {tests} tests, {} causes", causes.len())?;
    for &(count, cause, group) in causes.iter().take(GROUPS_SHOWN) {
        write!(w, "  {count} {cause}:")?;
        for (at, &(_, path)) in group.iter().take(PATHS_SHOWN).enumerate() {
            write!(w, "{} {path}", if at == 0 { "" } else { "," })?;
        }
        if count > PATHS_SHOWN {
            write!(w, ", and {} more", count - PATHS_SHOWN)?;
        }
        w.write_char('\n')?;
    }
    if causes.len() > GROUPS_SHOWN {
        let rest: usize = causes.iter().skip(GROUPS_SHOWN).map(|cause| cause.0).sum();
        writeln!(w, "  and {} more causes ({rest} tests): their lines above say which", causes.len() - GROUPS_SHOWN)?;
    }
    Ok(())
}

/// The suite being run, borrowing only that field (so the loop's other fields stay free).
fn current_of<'c, 'a, 'r>(current: &'c mut Option<Current<'a, 'r>>, phase: Phase) -> Result<&'c mut Current<'a, 'r>, LoopError> {
    current.as_mut().ok_or(LoopError::OutOfTurn { got: "a run's answer", waiting: phase.says() })
}

/// The failure value of a run the plan judged failed: its ending from the verdict and the exit.
fn failed_of<'e>(ended: &TestEnded<'e>, why: Failure, run: CheckoutKey) -> Result<Failed<'e>, LoopError> {
    let test = ended.test;
    let detail = ended.detail;
    let ending = match (why, ended.ran.exit) {
        (Failure::Panicked, Exit::Panicked { text }) => Ended::Panicked { message: result::capped(text), at: detail.place },
        (Failure::PanicTextMissing, Exit::Panicked { text }) => Ended::PanicTextMissing { message: result::capped(text), at: detail.place },
        (Failure::Panicked | Failure::PanicTextMissing, _) => return Err(LoopError::Verdict { test }),
        (Failure::DidNotPanic, _) => Ended::DidNotPanic,
        (Failure::Signal { number }, _) => Ended::Signal { number },
        (Failure::TimedOut { after }, _) => Ended::TimedOut { after },
        (Failure::Refused, _) => match detail.refusal {
            Some((refusal, what)) => Ended::Refused { refusal, what: result::capped(what) },
            None => return Err(LoopError::RefusedUnnamed { test }),
        },
        (Failure::NoReport { code }, _) => Ended::NoReport { code, torn: detail.torn },
    };
    Ok(Failed { run, micros: ended.ran.micros, ended: ending, output: ended.output })
}

/// Files `verdict` at `address` by result.rs's rule; a new `Flaky` finding is kept and filed.
#[expect(clippy::too_many_arguments, reason = "the filing's parts, each read once")]
fn file<'a>(
    suite: SuiteId,
    test: TestId,
    address: Address,
    held: &AtAddress<'_>,
    verdict: &Verdict<'_>,
    output: Option<Scratch<'a, u8>>,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, Effect<'a>>,
    flaky: &mut Scratch<'a, Finding>,
) -> Result<(), LoopError> {
    let filed = match result::file(test, address, held, verdict) {
        Ok(filed) => filed,
        // A pass not kept never reaches here: the plan files only kept passes.
        Err(result::FileError::NotKept { .. }) => return Err(LoopError::Verdict { test }),
    };
    if let Filing::Write(slot) = filed.filing {
        let bytes = verdict.encode(alloc).map_err(|error| LoopError::Result { test, error })?;
        with alloc = alloc { out.push(Effect::File { suite, test, address, slot, bytes, output }); }
    }
    if let Some(finding) = filed.flaky {
        with alloc = alloc { flaky.push(finding); }
        with alloc = alloc { out.push(Effect::Flaky { suite, finding }); }
    }
    Ok(())
}

/// Writes the suite's new head and postings: every old row that did not move, every row that
/// did, and the reads they ask (a read's newest digest wins).
fn write_records<'a>(current: &mut Current<'_, '_>, alloc: Alloc<'a>, out: &mut Scratch<'a, Effect<'a>>) -> Result<(), LoopError> {
    with alloc = alloc {
        let suite = current.suite;
        current.changes.sort_by_key(|change| change.test);
        let mut all = Scratch::new();
        let mut spec = Scratch::new();
        let mut olds = current.head.rows().peekable();
        let mut next_change = 0;
        loop {
            let old = olds.peek().copied();
            let change = current.changes.get(next_change).copied();
            let (row, change) = match (old, change) {
                (None, None) => break,
                (Some(row), Some(change)) if row.kept.test == change.test => {
                    olds.next();
                    next_change += 1;
                    (Some(row), Some(change))
                }
                (Some(row), Some(change)) if row.kept.test < change.test => {
                    olds.next();
                    (Some(row), None)
                }
                (Some(row), None) => {
                    olds.next();
                    (Some(row), None)
                }
                (_, Some(change)) => {
                    next_change += 1;
                    (None, Some(change))
                }
            };
            let start = all.len();
            let (test, last, micros) = match (row, change) {
                (_, Some(Change { last: None, .. })) => continue,
                (_, Some(Change { test, last: Some(last), micros, .. })) => (test, last, micros),
                (Some(row), None) => (row.kept.test, row.kept.last, row.kept.micros),
                (None, None) => break,
            };
            match (change.and_then(|change| change.asks), row) {
                (Some((from, len)), _) => {
                    let asks = current.pool.get(from..).and_then(|tail| tail.get(..len))
                        .ok_or(LoopError::UnknownTest { test })?;
                    all.extend_from_slice(asks);
                }
                (None, Some(row)) => {
                    for ask in current.head.asks(row) {
                        all.push(ask);
                    }
                }
                // An unsettled row with no old row cannot be: an unsettle names a head row.
                (None, None) => return Err(LoopError::UnknownTest { test }),
            }
            spec.push((test, last, micros, start, all.len() - start));
        }
        let mut rows = Scratch::with_capacity(spec.len());
        let mut pairs = Scratch::with_capacity(all.len());
        for (test, last, micros, start, len) in spec.iter().copied() {
            let asks = all.get(start..).and_then(|tail| tail.get(..len)).ok_or(LoopError::UnknownTest { test })?;
            rows.push(HeadRow { test, last, micros, asks });
            for ask in asks {
                pairs.push((*ask, test));
            }
        }
        // The reads: this request's first (newest), then the head's; one per name; only those asked.
        let mut reads = Scratch::new();
        for (name, digest) in current.reads.iter() {
            reads.push((*name, 0u8, *digest));
        }
        for (name, digest) in current.head.reads() {
            reads.push((name, 1, digest));
        }
        reads.sort_unstable();
        let mut asked_reads = Scratch::new();
        for ask in all.iter() {
            if let Ask::Read(name) = ask {
                asked_reads.push(*name);
            }
        }
        asked_reads.sort_unstable();
        dedup_sorted(&mut asked_reads);
        let mut kept_reads = Scratch::with_capacity(reads.len());
        let mut previous = None;
        for (name, _, digest) in reads.iter() {
            if previous != Some(*name) && asked_reads.binary_search(name).is_ok() {
                kept_reads.push((*name, *digest));
            }
            previous = Some(*name);
        }
        let head_bytes = head::encode(&rows, &kept_reads, alloc).map_err(|error| LoopError::Head { suite, error })?;
        let postings_bytes = postings::encode(&pairs, alloc).map_err(|error| LoopError::Postings { suite, error })?;
        out.push(Effect::WriteHead { suite, bytes: head_bytes });
        out.push(Effect::WritePostings { suite, bytes: postings_bytes });
    }
    Ok(())
}

#[cfg(test)]
#[path = "tests/test_loop_tests.rs"]
mod tests;

#[cfg(test)]
mod filtered_cache_tests {
    use super::{
        Address, Ask, Asked, AtAddress, Captured, CheckoutKey, Config, Detail, Effect, Event, Exit, Head,
        HeadRow, Last, LoopConfig, LoopError, Nanos, PlanError, Postings, Ran, Scratch, Status, Style,
        SuiteId, TestEnded, TestId, TestLoop, head, plan, postings,
    };
    use blaze_run::plan::{Filter, Ignored, ShouldPanic};
    use blaze_run::postings::FnName;

    fn mk_config() -> LoopConfig<'static> {
        LoopConfig {
            plan: Config {
                width: 2,
                deadline: Nanos(50_000_000),
                run_all: false,
                ignored: Ignored::Skip,
                benches: false,
                filter: Filter::All,
                skip: &[],
                fail_fast: plan::FailFast::Off,
            },
            style: Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: CheckoutKey([1; 32]),
            suites: 1,
        }
    }

    fn mk_asked(id: u8, path: &'static str) -> Asked<'static> {
        Asked {
            test: TestId([id; 32]),
            path,
            ignore: None,
            should_panic: ShouldPanic::No,
            bench: false,
        }
    }

    #[test]
    fn killing_keeps_the_slot_until_reaped_and_reentry_cannot_orphan_it() {
        let alloc = blaze_own::testing::heap().alloc();
        let one = mk_asked(1, "hang");
        let owners = [SuiteId(0)];
        let heads = [Head::EMPTY];
        let mut asked = with alloc = alloc { Scratch::new() };
        with alloc = alloc { asked.push(one); }
        let mut out = with alloc = alloc { Scratch::new() };
        let cfg = mk_config();
        let deadline = cfg.plan.deadline;
        let mut machine = TestLoop::new(cfg, alloc).expect("new loop");
        machine.begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out).expect("begin");
        machine.step(Event::Checked { errors: 1 }, Nanos(0), &mut out).expect("checked");
        let ended = TestEnded {
            test: one.test,
            ran: Ran { exit: Exit::Killed, keep: Ok(()), micros: deadline.0 / 1_000 },
            detail: Detail::NONE,
            asks: &[],
            reads: &[],
            address: None,
            held: AtAddress::EMPTY,
            output: Captured::NONE,
        };
        assert_eq!(
            machine.step(Event::Ended(ended), Nanos(1), &mut out),
            Err(LoopError::Plan(PlanError::KilledUnasked { test: one.test })),
        );
        assert_eq!(machine.next_deadline(), Some(deadline));
        out.clear();
        machine.step(Event::Tick, deadline, &mut out).expect("deadline");
        assert!(matches!(out.as_slice(), [Effect::Kill { test, .. }] if *test == one.test));
        assert_eq!(machine.next_deadline(), None);
        let empty = with alloc = alloc { Scratch::new() };
        assert!(matches!(
            machine.begin_inventory(empty, &[], &heads, Postings::EMPTY, &[], 0, deadline, &mut out),
            Err(LoopError::OutOfTurn { .. })
        ));
        assert!(!machine.finished());
        machine.step(Event::Ended(ended), deadline, &mut out).expect("reaped");
        assert!(machine.finished());
        assert!(matches!(out.last(), Some(Effect::Done { status }) if status.failed == 1 && status.check_errors == 1 && !status.passed()));
    }

    #[test]
    fn output_replay_still_invalidates_moved_ignored_and_bench_passes() {
        let alloc = blaze_own::testing::heap().alloc();
        let ignored = Asked { ignore: Some(""), ..mk_asked(1, "ignored") };
        let bench = Asked { bench: true, ..mk_asked(2, "bench") };
        let moved = [Ask::Fn(FnName([1; 32]))];
        let address = Address([2; 32]);
        let last = Last::Passed { address };
        let old = head::encode(&[
            HeadRow { test: ignored.test, last, micros: 1, asks: &moved },
            HeadRow { test: bench.test, last, micros: 2, asks: &moved },
        ], &[], alloc).expect("encode head");
        let posts = postings::encode(&[(moved[0], ignored.test), (moved[0], bench.test)], alloc).expect("encode postings");
        let heads = [Head::open(old.as_slice()).expect("open head")];
        let owners = [SuiteId(0), SuiteId(0)];
        let mut cfg = mk_config();
        cfg.output = crate::test_args::OutputMode::Show;
        let mut asked = with alloc = alloc { Scratch::new() };
        with alloc = alloc { asked.extend_from_slice(&[ignored, bench]); }
        let mut out = with alloc = alloc { Scratch::new() };
        let mut machine = TestLoop::new(cfg, alloc).expect("new loop");
        let postings = Postings::open(posts.as_slice()).expect("open postings");
        machine.begin_inventory(asked, &owners, &heads, postings, &moved, 0, Nanos(0), &mut out).expect("begin");
        assert!(!machine.finished());
        machine.step(Event::Checked { errors: 0 }, Nanos(1), &mut out).expect("checked");
        assert!(machine.finished());
        let mut written = false;
        for effect in out.iter() {
            if let Effect::WriteHead { suite: SuiteId(0), bytes } = effect {
                let head = Head::open(bytes.as_slice()).expect("updated head");
                for test in [ignored.test, bench.test] {
                    assert_eq!(head.row(test).expect("skipped row").kept.last, Last::Unsettled { address });
                }
                written = true;
            }
        }
        assert!(written, "the next run must revalidate the skipped passes");
    }

    #[test]
    fn fail_fast_unsettles_queued_and_late_misses_in_a_skipped_suite() {
        let alloc = blaze_own::testing::heap().alloc();
        let failing = mk_asked(1, "a::fails");
        let queued = mk_asked(2, "b::queued");
        let late = mk_asked(3, "b::late");
        let hit = mk_asked(4, "b::hit");
        let moved = [Ask::Fn(FnName([1; 32]))];
        let stable = [Ask::Fn(FnName([2; 32]))];
        let address = Address([3; 32]);
        let last = Last::Passed { address };
        let old = head::encode(&[
            HeadRow { test: queued.test, last, micros: 2, asks: &moved },
            HeadRow { test: late.test, last, micros: 3, asks: &moved },
            HeadRow { test: hit.test, last, micros: 4, asks: &stable },
        ], &[], alloc).expect("encode head");
        let pairs = [(moved[0], queued.test), (moved[0], late.test), (stable[0], hit.test)];
        let posts = postings::encode(&pairs, alloc).expect("encode postings");
        let heads = [Head::EMPTY, Head::open(old.as_slice()).expect("open head")];
        let owners = [SuiteId(0), SuiteId(1), SuiteId(1), SuiteId(1)];
        let mut cfg = mk_config();
        cfg.suites = 2;
        cfg.plan.width = 1;
        cfg.plan.fail_fast = plan::FailFast::On;
        let mut asked = with alloc = alloc { Scratch::new() };
        with alloc = alloc { asked.extend_from_slice(&[failing, queued, late, hit]); }
        let mut out = with alloc = alloc { Scratch::new() };
        let mut machine = TestLoop::new(cfg, alloc).expect("new loop");
        let postings = Postings::open(posts.as_slice()).expect("open postings");
        machine.begin_inventory(asked, &owners, &heads, postings, &moved, 0, Nanos(0), &mut out).expect("begin");
        machine.step(Event::Looked { test: queued.test, found: false }, Nanos(1), &mut out).expect("queue miss");
        let ended = TestEnded {
            test: failing.test,
            ran: Ran { exit: Exit::Panicked { text: "boom" }, keep: Ok(()), micros: 1 },
            detail: Detail::NONE,
            asks: &moved,
            reads: &[],
            address: Some(Address([4; 32])),
            held: AtAddress::EMPTY,
            output: Captured::NONE,
        };
        machine.step(Event::Ended(ended), Nanos(2), &mut out).expect("fail fast");
        machine.step(Event::Checked { errors: 0 }, Nanos(3), &mut out).expect("checked");
        assert_eq!(machine.next_deadline(), None);
        assert!(!machine.finished(), "the late lookup is still owed");
        machine.step(Event::Looked { test: late.test, found: false }, Nanos(4), &mut out).expect("late miss");
        assert!(machine.finished());
        assert_eq!(machine.fail_fast_skipped(), 2);
        let mut written = false;
        for effect in out.iter() {
            if let Effect::WriteHead { suite: SuiteId(1), bytes } = effect {
                let head = Head::open(bytes.as_slice()).expect("updated head");
                for test in [queued.test, late.test] {
                    let row = head.row(test).expect("abandoned row");
                    assert_eq!(row.kept.last, Last::Unsettled { address });
                    assert!(head.asks(row).eq(moved.iter().copied()));
                }
                assert_eq!(head.row(hit.test).expect("cached row").kept.last, last);
                written = true;
            }
        }
        assert!(written, "abandoned passes alone require a new suite head");
    }

    /// Regression for the P0 filtered-test cache corruption bug (rule 21):
    /// 1. Unfiltered run passes `test_a` (calls `helper`) and `test_b` (calls `helper`).
    /// 2. Edit `helper()` (`v1 -> v2`), then run filtered `test_a` (so `test_b` is excluded
    ///    before `begin_inventory`). `WriteHead` MUST mark `test_b` as `Last::Unsettled` before
    ///    `SuiteState` advances `helper` from `v1` to `v2`.
    /// 3. Subsequent unfiltered run with `moved = []` MUST NOT falsely cache `test_b` as
    ///    `Cached(Unchanged)`: it must `Look` and rerun `test_b` while keeping `test_a` cached.
    #[test]
    fn filtered_run_unsettles_excluded_tests_whose_asks_moved() {
        let res = (|| -> Result<(), &'static str> {
            let alloc = blaze_own::testing::heap().alloc();
            let test_a = mk_asked(0x11, "m::test_a");
            let test_b = mk_asked(0x22, "m::test_b");
            let fn_a = FnName([0xa1; 32]);
            let fn_b = FnName([0xb2; 32]);
            let helper = FnName([0xcc; 32]);
            let addr_a1 = Address([0x10; 32]);
            let addr_b1 = Address([0x20; 32]);
            let addr_a2 = Address([0x12; 32]);
            let addr_b2 = Address([0x22; 32]);

            // Run 1: unfiltered, both tests run and pass cleanly.
            let mut head_1_bytes = None;
            let mut postings_1_bytes = None;
            {
                let mut asked = with alloc = alloc { Scratch::new() };
                with alloc = alloc { asked.push(test_a); }
                with alloc = alloc { asked.push(test_b); }
                let owners = [SuiteId(0), SuiteId(0)];
                let heads = [Head::EMPTY];
                let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
                let mut machine = TestLoop::new(mk_config(), alloc).map_err(|_| "TestLoop::new failed (run 1)")?;
                machine
                    .begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out)
                    .map_err(|_| "begin_inventory failed (run 1)")?;
                machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).map_err(|_| "Checked failed (run 1)")?;

                let mut ran_a = false;
                let mut ran_b = false;
                let mut done = false;
                while !out.is_empty() {
                    let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                    effects.reverse();
                    while let Some(effect) = effects.pop() {
                        match effect {
                            Effect::Run { test, .. } if test == test_a.test => {
                                ran_a = true;
                                let asks = [Ask::Fn(fn_a), Ask::Fn(helper)];
                                let ended = TestEnded {
                                    test,
                                    ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 10 },
                                    detail: Detail::NONE,
                                    asks: &asks,
                                    reads: &[],
                                    address: Some(addr_a1),
                                    held: AtAddress::EMPTY,
                                    output: Captured::NONE,
                                };
                                machine.step(Event::Ended(ended), Nanos(10), &mut out).map_err(|_| "Ended test_a failed (run 1)")?;
                            }
                            Effect::Run { test, .. } if test == test_b.test => {
                                ran_b = true;
                                let asks = [Ask::Fn(fn_b), Ask::Fn(helper)];
                                let ended = TestEnded {
                                    test,
                                    ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 20 },
                                    detail: Detail::NONE,
                                    asks: &asks,
                                    reads: &[],
                                    address: Some(addr_b1),
                                    held: AtAddress::EMPTY,
                                    output: Captured::NONE,
                                };
                                machine.step(Event::Ended(ended), Nanos(20), &mut out).map_err(|_| "Ended test_b failed (run 1)")?;
                            }
                            Effect::WriteHead { bytes, .. } => head_1_bytes = Some(bytes),
                            Effect::WritePostings { bytes, .. } => postings_1_bytes = Some(bytes),
                            Effect::Done { status } => {
                                assert_eq!(status.passed, 2);
                                assert_eq!(status.failed, 0);
                                done = true;
                            }
                            Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. } | Effect::Run { .. }
                            | Effect::Kill { .. } | Effect::File { .. } | Effect::Flaky { .. } | Effect::Print { .. } => {}
                        }
                    }
                }
                assert!(ran_a && ran_b && done, "Run 1 must run both tests and finish");
            }
            let h1_buf = head_1_bytes.ok_or("Run 1 missing WriteHead")?;
            let p1_buf = postings_1_bytes.ok_or("Run 1 missing WritePostings")?;
            let head_1 = Head::open(h1_buf.as_slice()).map_err(|_| "Head::open failed (run 1)")?;
            let postings_1 = Postings::open(p1_buf.as_slice()).map_err(|_| "Postings::open failed (run 1)")?;
            assert_eq!(head_1.row(test_a.test).map(|r| r.kept.last), Some(Last::Passed { address: addr_a1 }));
            assert_eq!(head_1.row(test_b.test).map(|r| r.kept.last), Some(Last::Passed { address: addr_b1 }));

            // Run 2: edit `helper()` -> `moved = [Ask::Fn(helper)]`, run FILTERED `test_a` only
            // (`test_b` excluded before `begin_inventory`, matching `test_drive.rs`).
            let mut head_2_bytes = None;
            let mut postings_2_bytes = None;
            {
                let mut asked = with alloc = alloc { Scratch::new() };
                with alloc = alloc { asked.push(test_a); }
                let owners = [SuiteId(0)];
                let heads = [head_1];
                let moved = [Ask::Fn(helper)];
                let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
                let mut machine = TestLoop::new(mk_config(), alloc).map_err(|_| "TestLoop::new failed (run 2)")?;
                machine
                    .begin_inventory(asked, &owners, &heads, postings_1, &moved, 1, Nanos(100), &mut out)
                    .map_err(|_| "begin_inventory failed (run 2)")?;
                machine.step(Event::Checked { errors: 0 }, Nanos(100), &mut out).map_err(|_| "Checked failed (run 2)")?;

                let mut ran_a = false;
                let mut done = false;
                while !out.is_empty() {
                    let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                    effects.reverse();
                    while let Some(effect) = effects.pop() {
                        match effect {
                            Effect::Look { test, .. } => {
                                assert_eq!(test, test_a.test);
                                machine.step(Event::Looked { test, found: false }, Nanos(105), &mut out).map_err(|_| "Looked failed (run 2)")?;
                            }
                            Effect::Run { test, .. } => {
                                assert_eq!(test, test_a.test);
                                ran_a = true;
                                let asks = [Ask::Fn(fn_a), Ask::Fn(helper)];
                                let ended = TestEnded {
                                    test,
                                    ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 11 },
                                    detail: Detail::NONE,
                                    asks: &asks,
                                    reads: &[],
                                    address: Some(addr_a2),
                                    held: AtAddress::EMPTY,
                                    output: Captured::NONE,
                                };
                                machine.step(Event::Ended(ended), Nanos(111), &mut out).map_err(|_| "Ended failed (run 2)")?;
                            }
                            Effect::WriteHead { bytes, .. } => head_2_bytes = Some(bytes),
                            Effect::WritePostings { bytes, .. } => postings_2_bytes = Some(bytes),
                            Effect::Done { status } => {
                                assert_eq!(status.passed, 1);
                                assert_eq!(status.failed, 0);
                                done = true;
                            }
                            Effect::Open { .. } | Effect::Moved { .. } | Effect::Kill { .. } | Effect::File { .. }
                            | Effect::Flaky { .. } | Effect::Print { .. } => {}
                        }
                    }
                }
                assert!(ran_a && done, "Run 2 must run test_a and finish");
            }
            let h2_buf = head_2_bytes.ok_or("Run 2 missing WriteHead")?;
            let p2_buf = postings_2_bytes.ok_or("Run 2 missing WritePostings")?;
            let head_2 = Head::open(h2_buf.as_slice()).map_err(|_| "Head::open failed (run 2)")?;
            let postings_2 = Postings::open(p2_buf.as_slice()).map_err(|_| "Postings::open failed (run 2)")?;
            assert_eq!(head_2.row(test_a.test).map(|r| r.kept.last), Some(Last::Passed { address: addr_a2 }));
            assert_eq!(
                head_2.row(test_b.test).map(|r| r.kept.last),
                Some(Last::Unsettled { address: addr_b1 }),
                "filtered-out test_b MUST be marked Last::Unsettled when helper() moved"
            );

            // Run 3: unfiltered run AFTER SuiteState advanced `helper` to v2 (`moved = []`).
            // `test_a` stays Cached(Unchanged); `test_b` MUST be Looked and then Run!
            {
                let mut asked = with alloc = alloc { Scratch::new() };
                with alloc = alloc { asked.push(test_a); }
                with alloc = alloc { asked.push(test_b); }
                let owners = [SuiteId(0), SuiteId(0)];
                let heads = [head_2];
                let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
                let mut machine = TestLoop::new(mk_config(), alloc).map_err(|_| "TestLoop::new failed (run 3)")?;
                machine
                    .begin_inventory(asked, &owners, &heads, postings_2, &[], 0, Nanos(200), &mut out)
                    .map_err(|_| "begin_inventory failed (run 3)")?;
                machine.step(Event::Checked { errors: 0 }, Nanos(200), &mut out).map_err(|_| "Checked failed (run 3)")?;

                let mut looked_b = false;
                let mut ran_a = false;
                let mut ran_b = false;
                let mut done = false;
                while !out.is_empty() {
                    let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                    effects.reverse();
                    while let Some(effect) = effects.pop() {
                        match effect {
                            Effect::Look { test, .. } => {
                                assert_eq!(test, test_b.test);
                                looked_b = true;
                                machine.step(Event::Looked { test, found: false }, Nanos(205), &mut out).map_err(|_| "Looked failed (run 3)")?;
                            }
                            Effect::Run { test, .. } => {
                                if test == test_a.test {
                                    ran_a = true;
                                } else if test == test_b.test {
                                    ran_b = true;
                                }
                                let asks = [Ask::Fn(fn_b), Ask::Fn(helper)];
                                let ended = TestEnded {
                                    test,
                                    ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 15 },
                                    detail: Detail::NONE,
                                    asks: &asks,
                                    reads: &[],
                                    address: Some(addr_b2),
                                    held: AtAddress::EMPTY,
                                    output: Captured::NONE,
                                };
                                machine.step(Event::Ended(ended), Nanos(220), &mut out).map_err(|_| "Ended failed (run 3)")?;
                            }
                            Effect::Done { status } => {
                                assert_eq!(status.passed, 2);
                                assert_eq!(status.failed, 0);
                                done = true;
                            }
                            Effect::Open { .. } | Effect::Moved { .. } | Effect::Kill { .. } | Effect::File { .. }
                            | Effect::Flaky { .. } | Effect::Print { .. } | Effect::WriteHead { .. } | Effect::WritePostings { .. } => {}
                        }
                    }
                }
                assert!(!ran_a, "unchanged test_a must stay Cached(Unchanged)");
                assert!(looked_b && ran_b && done, "filtered-out test_b MUST look and rerun after helper() changed");
            }
            Ok(())
        })();
        assert_eq!(res, Ok(()));
    }

    /// Variant: even when the filtered-in test (`test_a`) does NOT depend on `helper()` and hits
    /// `Cached(Unchanged)` immediately (0 tests run in Run 2), `test_b` (filtered out, depends on
    /// `helper()`) must STILL trigger `WriteHead` with `Last::Unsettled`.
    #[test]
    fn filtered_cached_run_still_writes_unsettled_head_for_excluded_test() {
        let res = (|| -> Result<(), &'static str> {
            let alloc = blaze_own::testing::heap().alloc();
            let test_a = mk_asked(0x31, "m::test_a");
            let test_b = mk_asked(0x32, "m::test_b");
            let fn_a = FnName([0xd1; 32]);
            let helper = FnName([0xd2; 32]);
            let addr_a1 = Address([0x31; 32]);
            let addr_b1 = Address([0x32; 32]);

            let asks_a = [Ask::Fn(fn_a)];
            let asks_b = [Ask::Fn(helper)];
            let head_rows = [
                HeadRow { test: test_a.test, last: Last::Passed { address: addr_a1 }, micros: 5, asks: &asks_a },
                HeadRow { test: test_b.test, last: Last::Passed { address: addr_b1 }, micros: 7, asks: &asks_b },
            ];
            let h1_buf = head::encode(&head_rows, &[], alloc).map_err(|_| "encode head")?;
            let pairs = [(Ask::Fn(fn_a), test_a.test), (Ask::Fn(helper), test_b.test)];
            let p1_buf = postings::encode(&pairs, alloc).map_err(|_| "encode postings")?;
            let head_1 = Head::open(h1_buf.as_slice()).map_err(|_| "open head")?;
            let postings_1 = Postings::open(p1_buf.as_slice()).map_err(|_| "open postings")?;

            let mut asked = with alloc = alloc { Scratch::new() };
            with alloc = alloc { asked.push(test_a); }
            let owners = [SuiteId(0)];
            let heads = [head_1];
            let moved = [Ask::Fn(helper)];
            let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
            let mut machine = TestLoop::new(mk_config(), alloc).map_err(|_| "TestLoop::new failed")?;
            machine
                .begin_inventory(asked, &owners, &heads, postings_1, &moved, 1, Nanos(0), &mut out)
                .map_err(|_| "begin_inventory failed")?;
            machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).map_err(|_| "Checked failed")?;

            let mut head_2_bytes = None;
            let mut ran_any = false;
            let mut done = false;
            out.reverse();
            while let Some(effect) = out.pop() {
                match effect {
                    Effect::Run { .. } => ran_any = true,
                    Effect::WriteHead { bytes, .. } => head_2_bytes = Some(bytes),
                    Effect::Done { status } => {
                        assert_eq!(status.passed, 1);
                        done = true;
                    }
                    Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. } | Effect::Kill { .. }
                    | Effect::File { .. } | Effect::Flaky { .. } | Effect::Print { .. } | Effect::WritePostings { .. } => {}
                }
            }
            assert!(!ran_any && done, "test_a should hit Cached(Unchanged) with zero runs");
            let h2_buf = head_2_bytes.ok_or("WriteHead must still be emitted to unsettle filtered-out test_b")?;
            let head_2 = Head::open(h2_buf.as_slice()).map_err(|_| "open updated head")?;
            assert_eq!(head_2.row(test_a.test).map(|r| r.kept.last), Some(Last::Passed { address: addr_a1 }));
            assert_eq!(head_2.row(test_b.test).map(|r| r.kept.last), Some(Last::Unsettled { address: addr_b1 }));
            Ok(())
        })();
        assert_eq!(res, Ok(()));
    }

    #[test]
    fn not_kept_entries_collapse_into_single_footer_note_by_default_and_list_individually_with_verbose() {
        let alloc = blaze_own::testing::heap().alloc();
        let tests = [
            mk_asked(0x41, "ripgrep::flags::t0"),
            mk_asked(0x42, "ripgrep::flags::t1"),
            mk_asked(0x43, "ripgrep::flags::t2"),
            mk_asked(0x44, "ripgrep::flags::t3"),
            mk_asked(0x45, "ripgrep::flags::t4"),
        ];
        let run_with_style = |style: Style| -> std::string::String {
            let cfg = LoopConfig { style, ..mk_config() };
            let mut asked = with alloc = alloc { Scratch::new() };
            for t in tests {
                with alloc = alloc { asked.push(t); }
            }
            let owners = [SuiteId(0); 5];
            let heads = [Head::EMPTY];
            let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
            let mut machine = TestLoop::new(cfg, alloc).expect("TestLoop::new");
            machine.begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out).expect("begin");
            machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).expect("checked");
            let mut printed = std::string::String::new();
            while !out.is_empty() {
                let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                effects.reverse();
                while let Some(effect) = effects.pop() {
                    match effect {
                        Effect::Run { test, .. } => {
                            let ended = TestEnded {
                                test,
                                ran: Ran { exit: Exit::Returned, keep: Err(blaze_run::plan::NotKept::Foreign), micros: 15 },
                                detail: Detail::NONE,
                                asks: &[],
                                reads: &[],
                                address: None,
                                held: AtAddress::EMPTY,
                                output: Captured::NONE,
                            };
                            machine.step(Event::Ended(ended), Nanos(15), &mut out).expect("ended");
                        }
                        Effect::Print { text } => {
                            printed.push_str(core::str::from_utf8(text.as_slice()).expect("utf8"));
                        }
                        Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. } | Effect::Kill { .. }
                        | Effect::File { .. } | Effect::Flaky { .. } | Effect::WriteHead { .. } | Effect::WritePostings { .. }
                        | Effect::Done { .. } => {}
                    }
                }
            }
            printed
        };

        // Default (`verbose: false`): zero individual `not kept` spam lines, one crisp footer note.
        let collapsed = run_with_style(Style::text(100, false));
        assert!(!collapsed.contains("not kept ripgrep::"), "default must collapse not kept spam:\n{collapsed}");
        assert!(
            collapsed.contains("note  5 tests not cached (entered foreign code) · pass --verbose to list\n"),
            "missing collapsed footer note:\n{collapsed}"
        );
        assert!(collapsed.contains("test result: ok. ran 5: 5 passed, 0 failed;"), "{collapsed}");

        // Verbose (`--verbose` / `-v`): lists every individual `not kept` line, no footer hint.
        let verbose = run_with_style(Style::text_verbose(100, false));
        for idx in 0..5 {
            let line = std::format!("not kept ripgrep::flags::t{idx}: entered foreign code\n");
            assert!(verbose.contains(&line), "verbose missing {line:?}:\n{verbose}");
        }
        assert!(!verbose.contains("pass --verbose to list"), "verbose must not print collapse hint:\n{verbose}");
    }

    #[test]
    fn stopped_summary_emits_incomplete_never_green_ok() {
        let alloc = blaze_own::testing::heap().alloc();
        let t0 = mk_asked(0x51, "ripgrep::t0");
        let t1 = mk_asked(0x52, "ripgrep::t1");
        let t2 = mk_asked(0x53, "ripgrep::t2");

        // Case 1: 2 passed (1 not kept) before abort — colored and plain must BOTH emit INCOMPLETE
        // and NEVER emit green `test result: ok.`.
        for (colour, want_line) in [
            (true, "test result: \x1b[1;33mINCOMPLETE\x1b[0m (2 passed before abort)\n"),
            (false, "test result: INCOMPLETE (2 passed before abort)\n"),
        ] {
            let cfg = LoopConfig { style: Style::text(100, colour), ..mk_config() };
            let mut asked = with alloc = alloc { Scratch::new() };
            with alloc = alloc { asked.push(t0); }
            with alloc = alloc { asked.push(t1); }
            with alloc = alloc { asked.push(t2); }
            let owners = [SuiteId(0); 3];
            let heads = [Head::EMPTY];
            let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
            let mut machine = TestLoop::new(cfg, alloc).expect("TestLoop::new");
            machine.begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out).expect("begin");
            machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).expect("checked");
            // Complete t0 (kept) and t1 (not kept), leave t2 unfinished -> abort!
            machine
                .step(
                    Event::Ended(TestEnded {
                        test: t0.test,
                        ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 10 },
                        detail: Detail::NONE,
                        asks: &[],
                        reads: &[],
                        address: Some(Address([0x11; 32])),
                        held: AtAddress::EMPTY,
                        output: Captured::NONE,
                    }),
                    Nanos(10),
                    &mut out,
                )
                .expect("t0 ended");
            machine
                .step(
                    Event::Ended(TestEnded {
                        test: t1.test,
                        ran: Ran { exit: Exit::Returned, keep: Err(blaze_run::plan::NotKept::Foreign), micros: 12 },
                        detail: Detail::NONE,
                        asks: &[],
                        reads: &[],
                        address: None,
                        held: AtAddress::EMPTY,
                        output: Captured::NONE,
                    }),
                    Nanos(22),
                    &mut out,
                )
                .expect("t1 ended");

            let bytes = machine.stopped_summary().expect("stopped_summary");
            let text = core::str::from_utf8(bytes.as_slice()).expect("utf8");
            assert!(!text.contains("test result: ok"), "must NEVER print test result: ok on abort:\n{text}");
            assert!(!text.contains("\x1b[32mok"), "must NEVER print green ok on abort:\n{text}");
            assert!(text.contains(want_line), "missing expected INCOMPLETE line {want_line:?}:\n{text}");
            assert!(text.contains("1 test not cached (entered foreign code)"), "collapsed note preserved:\n{text}");
            if !colour {
                assert!(!text.contains('\x1b'), "plain mode must emit zero ANSI escapes:\n{text}");
            }
        }

        // Case 2: 1 passed + 1 failed before abort -> red INCOMPLETE with both counts.
        let cfg = LoopConfig { style: Style::text(100, true), ..mk_config() };
        let mut asked = with alloc = alloc { Scratch::new() };
        with alloc = alloc { asked.push(t0); }
        with alloc = alloc { asked.push(t1); }
        with alloc = alloc { asked.push(t2); }
        let owners = [SuiteId(0); 3];
        let heads = [Head::EMPTY];
        let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
        let mut machine = TestLoop::new(cfg, alloc).expect("TestLoop::new");
        machine.begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out).expect("begin");
        machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).expect("checked");
        machine
            .step(
                Event::Ended(TestEnded {
                    test: t0.test,
                    ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 10 },
                    detail: Detail::NONE,
                    asks: &[],
                    reads: &[],
                    address: Some(Address([0x11; 32])),
                    held: AtAddress::EMPTY,
                    output: Captured::NONE,
                }),
                Nanos(10),
                &mut out,
            )
            .expect("t0 ended");
        machine
            .step(
                Event::Ended(TestEnded {
                    test: t1.test,
                    ran: Ran { exit: Exit::Panicked { text: "boom" }, keep: Ok(()), micros: 12 },
                    detail: Detail::NONE,
                    asks: &[],
                    reads: &[],
                    address: Some(Address([0x22; 32])),
                    held: AtAddress::EMPTY,
                    output: Captured::NONE,
                }),
                Nanos(22),
                &mut out,
            )
            .expect("t1 ended");
        let bytes = machine.stopped_summary().expect("stopped_summary");
        let text = core::str::from_utf8(bytes.as_slice()).expect("utf8");
        assert!(
            text.contains("test result: \x1b[1;31mINCOMPLETE\x1b[0m (1 passed, 1 failed before abort)\n"),
            "expected red INCOMPLETE with pass+fail counts:\n{text}"
        );
    }

    #[test]
    fn not_kept_detail_flows_through_test_loop_summary() {
        let run_case = |style: Style| -> Result<std::string::String, &'static str> {
            let alloc = blaze_own::testing::heap().alloc();
            let test_foreign = mk_asked(0x41, "rg::pcre2_test");
            let test_pure = mk_asked(0x42, "rg::pure_test");
            let cfg = LoopConfig { style, ..mk_config() };
            let mut asked = with alloc = alloc { Scratch::new() };
            with alloc = alloc { asked.push(test_foreign); }
            with alloc = alloc { asked.push(test_pure); }
            let owners = [SuiteId(0), SuiteId(0)];
            let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
            let p_buf = postings::encode(&[], alloc).map_err(|_| "encode empty postings")?;
            let empty_postings = Postings::open(p_buf.as_slice()).map_err(|_| "open empty postings")?;
            let mut machine = TestLoop::new(cfg, alloc).map_err(|_| "TestLoop::new failed")?;
            machine
                .begin_inventory(asked, &owners, &[], empty_postings, &[], 0, Nanos(0), &mut out)
                .map_err(|_| "begin_inventory failed")?;
            machine.step(Event::Checked { errors: 0 }, Nanos(0), &mut out).map_err(|_| "Checked failed")?;

            let mut printed = std::string::String::new();
            let mut done = false;
            while !out.is_empty() {
                let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                effects.reverse();
                while let Some(effect) = effects.pop() {
                    match effect {
                        Effect::Run { test, .. } if test == test_foreign.test => {
                            let ended = TestEnded {
                                test,
                                ran: Ran { exit: Exit::Returned, keep: Err(blaze_run::plan::NotKept::Foreign), micros: 15 },
                                detail: Detail { not_kept_detail: Some("pcre2_compile_8"), ..Detail::NONE },
                                asks: &[],
                                reads: &[],
                                address: None,
                                held: AtAddress::EMPTY,
                                output: Captured::NONE,
                            };
                            machine.step(Event::Ended(ended), Nanos(15), &mut out).map_err(|_| "Ended foreign failed")?;
                        }
                        Effect::Run { test, .. } if test == test_pure.test => {
                            let asks = [Ask::Fn(FnName([0xe2; 32]))];
                            let ended = TestEnded {
                                test,
                                ran: Ran { exit: Exit::Returned, keep: Ok(()), micros: 10 },
                                detail: Detail::NONE,
                                asks: &asks,
                                reads: &[],
                                address: Some(Address([0x42; 32])),
                                held: AtAddress::EMPTY,
                                output: Captured::NONE,
                            };
                            machine.step(Event::Ended(ended), Nanos(25), &mut out).map_err(|_| "Ended pure failed")?;
                        }
                        Effect::Print { text } => {
                            if let Ok(s) = core::str::from_utf8(text.as_slice()) {
                                printed.push_str(s);
                            }
                        }
                        Effect::Done { status } => {
                            assert_eq!(status.passed, 2);
                            assert_eq!(status.failed, 0);
                            done = true;
                        }
                        Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. } | Effect::Run { .. }
                        | Effect::Kill { .. } | Effect::File { .. } | Effect::Flaky { .. } | Effect::WriteHead { .. }
                        | Effect::WritePostings { .. } => {}
                    }
                }
            }
            assert!(done, "loop must complete");
            Ok(printed)
        };

        // Default collapsed footer names the exact foreign symbol.
        let collapsed = run_case(Style::text(100, false)).expect("collapsed run");
        assert!(
            collapsed.contains("note  1 test not cached (entered foreign code: pcre2_compile_8) · pass --verbose to list\n"),
            "collapsed footer must name the exact offending foreign symbol, got:\n{collapsed}"
        );
        assert!(!collapsed.contains("not kept rg::"), "collapsed mode must not emit per-test lines:\n{collapsed}");

        // Verbose lists the individual test with the exact offending foreign symbol.
        let verbose = run_case(Style::text_verbose(100, false)).expect("verbose run");
        assert!(
            verbose.contains("not kept rg::pcre2_test: entered foreign code: pcre2_compile_8\n"),
            "verbose summary must name the exact offending foreign symbol, got:\n{verbose}"
        );
        assert!(
            !verbose.contains("not kept rg::pure_test"),
            "pure test must stay kept, got:\n{verbose}"
        );
    }

    #[test]
    fn check_errors_fail_status_and_never_print_ok_summary() {
        let alloc = blaze_own::testing::heap().alloc();
        let t0 = mk_asked(0x61, "pkg::passes");

        let run_case = |style: Style, check_errors: u32, fail_test: bool| -> (Status, std::string::String) {
            let cfg = LoopConfig { style, ..mk_config() };
            let mut asked = with alloc = alloc { Scratch::new() };
            with alloc = alloc { asked.push(t0); }
            let owners = [SuiteId(0)];
            let heads = [Head::EMPTY];
            let mut out: Scratch<'static, Effect<'static>> = with alloc = alloc { Scratch::new() };
            let mut machine = TestLoop::new(cfg, alloc).expect("TestLoop::new");
            machine.begin_inventory(asked, &owners, &heads, Postings::EMPTY, &[], 0, Nanos(0), &mut out).expect("begin");
            machine.step(Event::Checked { errors: check_errors }, Nanos(0), &mut out).expect("checked");
            let mut printed = std::string::String::new();
            let mut done = None;
            while !out.is_empty() {
                let mut effects = core::mem::replace(&mut out, with alloc = alloc { Scratch::new() });
                effects.reverse();
                while let Some(effect) = effects.pop() {
                    match effect {
                        Effect::Run { test, .. } => {
                            let exit = if fail_test { Exit::Panicked { text: "boom" } } else { Exit::Returned };
                            let ended = TestEnded {
                                test,
                                ran: Ran { exit, keep: Ok(()), micros: 10 },
                                detail: Detail::NONE,
                                asks: &[],
                                reads: &[],
                                address: Some(Address([0x61; 32])),
                                held: AtAddress::EMPTY,
                                output: Captured::NONE,
                            };
                            machine.step(Event::Ended(ended), Nanos(10), &mut out).expect("ended");
                        }
                        Effect::Print { text } => {
                            printed.push_str(core::str::from_utf8(text.as_slice()).expect("utf8"));
                        }
                        Effect::Done { status } => done = Some(status),
                        Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. } | Effect::Kill { .. }
                        | Effect::File { .. } | Effect::Flaky { .. } | Effect::WriteHead { .. } | Effect::WritePostings { .. } => {}
                    }
                }
            }
            (done.expect("loop must emit Done"), printed)
        };

        // Plain text with 1 check error and all tests passing: must fail and NEVER print `test result: ok`.
        let (st_plain, out_plain) = run_case(Style::text(100, false), 1, false);
        assert_eq!(st_plain.check_errors, 1);
        assert!(!st_plain.passed(), "check errors must fail Status::passed()");
        assert!(!out_plain.contains("test result: ok"), "must never print ok:\n{out_plain}");
        assert!(out_plain.contains("test result: FAILED. ran 1: 1 passed, 0 failed;"), "{out_plain}");
        assert!(out_plain.contains("; the check found 1 error\n"), "{out_plain}");

        // Colored text with 2 check errors: red FAILED and plural "errors".
        let (st_color, out_color) = run_case(Style::text(100, true), 2, false);
        assert_eq!(st_color.check_errors, 2);
        assert!(!st_color.passed());
        assert!(!out_color.contains("\x1b[32mok\x1b[0m"), "must never print green ok:\n{out_color}");
        assert!(out_color.contains("test result: \x1b[1;31mFAILED\x1b[0m. ran 1:"), "{out_color}");
        assert!(out_color.contains("; the check found 2 errors\n"), "{out_color}");

        // JSON format with 1 check error.
        let (st_json, out_json) = run_case(Style::json(), 1, false);
        assert_eq!(st_json.check_errors, 1);
        assert!(!st_json.passed());
        assert!(!out_json.contains("\"result\":\"ok\""), "must never emit ok in JSON:\n{out_json}");
        assert!(out_json.contains("\"result\":\"FAILED\""), "{out_json}");
        assert!(out_json.contains(",\"check_errors\":1}\n"), "{out_json}");

        // Combined test failure + check error: stays FAILED without SummaryShape error.
        let (st_both, out_both) = run_case(Style::text(100, false), 2, true);
        assert_eq!((st_both.failed, st_both.check_errors), (1, 2));
        assert!(!st_both.passed());
        assert!(out_both.contains("test result: FAILED. ran 1: 0 passed, 1 failed;"), "{out_both}");
        assert!(out_both.contains("; the check found 2 errors\n"), "{out_both}");

        // Control: 0 check errors and passing test -> ok.
        let (st_ok, out_ok) = run_case(Style::text(100, false), 0, false);
        assert_eq!(st_ok.check_errors, 0);
        assert!(st_ok.passed());
        assert!(out_ok.contains("test result: ok. ran 1: 1 passed, 0 failed;"), "{out_ok}");
        assert!(!out_ok.contains("the check found"), "{out_ok}");
    }
}
