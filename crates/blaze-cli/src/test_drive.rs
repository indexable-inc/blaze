//! THE DRIVER OF `blaze test` (docs/plan/design/test.md, "End state"): test_loop.rs's
//! `TestLoop` (the sans-IO loop) driven on the command's edge, every `Effect::Run` and
//! `Effect::Kill` handed to test_run.rs's `Runner` (deadlines, kills, verdicts, filing), and the
//! runner's `Zygotes` seam answered by [`OneEach`]: EACH TEST IN A PROCESS OF ITS OWN, started
//! the way `blaze run` starts a program (rule 30): the lazy parent (run_parent.rs `Lazy`, its
//! first calls answered over descriptor 3 by `Needs::serve`), the launcher beside this
//! binary, the records folder of own_process.rs, the code store the command holds. Only the
//! roots differ: row n's test fn as a `fn()` entry ([`TestFront`] over blaze-ladder
//! run/special/test_roots.rs).
//!
//! Per test, in order: its roots are checked first ([`EntryCheck`]: a test whose entry blaze
//! refuses, one returning a value among them, is `NOT RUN` with its reason printed, never a pass
//! and never retried, rule 3); then a temporary folder of its own, the Seatbelt profile (blaze-run
//! child.rs `seatbelt`, the one test profile) applied by `/usr/bin/sandbox-exec` to the launcher,
//! its own process group, standard output and error piped and kept ([`Output`]: the last
//! `2 * OUTPUT_CAP` bytes, all of it hashed and counted; [`StderrCapture`] also keeps fd 2
//! in full for a signal report), and a deadline (rule 18: the plan's
//! allowance, `--deadline`; past it the group is killed and the run is `TimedOut`).
//! Windows ARM64 requires a matching final report from the single-use launcher.
//!
//! What this cannot say yet, and says: the launcher's run mode writes no descriptor-3 REPORT
//! (test.md piece 10's tracer and report, and the zygote of piece 9, are the next pieces). For
//! harnessed tests, the launcher writes a per-row marker on unwind and exits 101. Only legacy
//! panics without a structured payload use the panic hook text from captured stderr
//! (`#[should_panic]` and `#[should_panic(expected = "...")]` are judged by the plan's own rule)
//! while genuine `SIGABRT`s (C `abort()`, double-panic, allocator abort) remain `How::Signal`. With
//! no tracer there is no head: every suite is opened with no head and no postings, so nothing kept
//! is reused, and the records the loop files ([`Filed`]) are counted and named in one closing line
//! on the error stream ([`Unkept`]), not written (NOT DONE: the store's test records and roots).
//!
//! On Linux each test child runs confined via `test_sandbox.rs` (`sandbox::LinuxSandboxPlan`)
//! and `Spawner::start_served_test`, with `blaze-launcher` entering
//! `blaze_sys::linux::confine::enter_test_sandbox` (user/net/ipc/mount namespaces, read-only `/`,
//! Landlock ABI >= 6, seccomp, capability drop, `RLIMIT_CORE = 0`) while keeping fd-3 code
//! serving, checked read tracking, and the launcher-owned fd-4 unwind channel intact.
//! Windows ARM64 uses the restricted test spawner with a fresh working directory and only an
//! entry token. All code arrives over the private channel. Without read tracing its test
//! results are never cached.
//! On unsupported hosts (`Host::Other`) the runner answers every run `CannotRun::NoSandbox`
//! (test_run.rs `Host::has_sandbox`) before this file starts anything.
//!
//! Up to the plan's width of children run at once. Their parents take turns serving first
//! calls on the command's thread. The floor of one test's run is a fork of a warm zygote plus its first
//! calls' answers found in the store; today's cost is an exec of the launcher per test, which
//! the zygote (piece 9) removes. The time of each failing test is in its failure line.

use core::cell::{Cell, RefCell};
use core::fmt::{self, Write as _};
use core::future::{Future, poll_fn};
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use core::time::Duration;

use blaze_id::ItemKey as LibKey;
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::code_records::Builder;
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::Roots;
use blaze_ladder::run::special::test_roots::test_roots;
#[cfg(any(not(any(target_os = "linux", all(windows, target_arch = "aarch64"))), test))]
use blaze_launch::wire::run::COMPLETION_FRAME_MAX;
use blaze_launch::wire::run::{Symbol, TestCompletion};
use blaze_ladder::Covariant;
use blaze_own::{Alloc, SharedAlloc, String, Vec, cap};
use blaze_run::guarded::GuardedVec;
use blaze_run::head::{Head, ReadDigest};
use blaze_run::plan::{Address, NotKept};
use blaze_run::postings::{FnName, ReadName};
#[cfg(test)]
use blaze_run::postings::Postings;
use blaze_run::result::{AtAddress, Captured, OUTPUT_CAP, Slot};
use blaze_run::zygote::{How, Said, Status as ZygoteExit};
use blaze_run::{Nanos, TestId};
use blaze_scope::tests_record::TestsRecordError;
use blaze_screen::Watch;
use blaze_typeck::ItemKey;
use bstd::int::Int as _;
use bstd::Cx;
use bstd::Deadline;
use bstd::fs::{Dir, Durable, FsError, FsKind, ReadWrite};
use bstd::io::Missing;
use bstd::mem::Frame;
use bstd::path::{Path, PathError};
use bstd::procs::{By, CancelToken, ChannelError, Exit, GRACE, Message, OutPipe, ParentDeath, Read as Piped, Relay, RelayAct, RunChild, RunError as ProcError, RunFault, RunSpec, RunStep, SignalError, Spawner, Started, Streams, Waited, Write as ChannelWrite};

use blaze_engine::code_pool::Child;
use blaze_engine::code_pool::relay::{RelayError, Reply};

use crate::code_pool::{
    CodePool, MultiSuiteConfig, MultiSuiteError, MultiSuitePool, PoolClock, SuiteFront,
    ReachableWave, SuiteAsker, SuiteSource,
};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::guarded::Scratch;
use crate::jit_test_runner::TestExecOutcome;
use crate::run_names::{Found, TestRows, TestUnit};
use crate::run_ids::{ReadableRunIds, RunIds};
use crate::run_loop::LoopError as RunLoopError;
use crate::run_parent::{self, CodeRefusal, Codes, Needs, ParentError, RECORDS, WRITE_BOUND};
use crate::store::CommandLent;
use crate::test_loop::{CannotRun, Effect, Event, LoopConfig, LoopError, Status, SuiteId, TestLoop};
use crate::test_run::{Answers, ChildEnd, Heard, Host as TestHost, RunError, Runner, Start, Zygotes};

#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::test_sandbox as sandbox;
#[path = "test_suite_cache.rs"]
pub(crate) mod suite_cache;

/// The system's launcher of `sandbox_init` (blaze-proc-macro native_sandbox.rs uses the same):
/// it applies the profile, then executes the launcher in its place, so the launcher's process is
/// the test's and its end is the test's end.
#[cfg(target_os = "macos")]
const SANDBOX_EXEC: &str = "/usr/bin/sandbox-exec";
/// How often a running test's pipes are emptied while its channel is quiet: a writer blocks on
/// a full pipe (64 KiB) for at most this long.
const DRAIN_EVERY: Duration = Duration::from_millis(5);
/// After a test's process ended, how long its pipes may stay open (a child it left holds them)
/// before the rest is not read: a bound, not a wait for anything owed.
const DRAIN_AFTER: Duration = Duration::from_secs(2);
/// The loop's steps per test, plus a fixed allowance: past it the command stops naming the
/// bound (rule 18; a step is one batch of effects).
const STEPS_PER_TEST: usize = 64;
const STEPS_FIXED: usize = 256;
/// The domain of a test output's digest.
const OUTPUT_DOMAIN: &str = "blaze test output 1";
/// Beneath `<HOME>`: the parent of each command's suite and row folders (layout.rs's row).
const TEMPS_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("test/tmp");
pub(crate) const TEMPS: &str = TEMPS_PATH.as_str();

/// Why test_drive.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    SpeculativeRetry,
    /// The home lookup error is reported to the caller in `OneError::HomeEnvironment`.
    HomeEnvironment,
    /// The guard has no return channel. The event and stderr report the failure.
    CleanupReported,
    /// A refusal met after the run had already stopped with its own error ([`stopped`]).
    AfterStop,
    /// A second cause of the pool's stop, met after the first was kept (`OneEach::keep_stop`).
    SecondStop,
    /// A spilled stderr file not removed after the test's run had already failed (`Launched::run`).
    CaptureAfterFailure,
    /// A child's stop refused after its test had already failed in blaze ([`stop_after`]).
    StopAfterFailure,
    /// A closing step's failure met after an earlier one's was kept ([`first_close`]).
    SecondClose,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SpeculativeRetry => "speculative-retry: demand can retry failed speculative verification or publication",
            Ignore::HomeEnvironment => "home-environment: the test drive error retains the full home lookup diagnostic",
            Ignore::CleanupReported => "cleanup-reported: the guard reported the failed code flush during cleanup",
            Ignore::AfterStop => "after-stop: the run already stopped and its own error is the one returned; saying the stop, its summary or saving verified binary pairs failed after it",
            Ignore::SecondStop => "second-stop: the pool already stopped on its first cause, which is kept and said; a cause met after it is not the stop's",
            Ignore::CaptureAfterFailure => "capture-after-failure: the test's run already failed and that error is returned; its spilled stderr file is in the command's own temp folder, removed whole at the command's end (`MineCleanup`)",
            Ignore::StopAfterFailure => "stop-after-failure: the test already failed in blaze and that error is returned; a child whose explicit stop was refused is still killed and reaped when its run is dropped",
            Ignore::SecondClose => "second-close: the command already returns the first failure from running or closing the test suite",
        }
    }
}

/// Why the driver stopped the command: each names the step and the thing (rule 19).
#[derive(Debug)]
pub(crate) enum DriveError {
    Loop(LoopError),
    Run(RunError),
    /// A test's run failed in blaze (not in the test), or the run's setup did.
    One(OneError),
    /// A test's own process could not be run, in blaze: the line above names the test and the
    /// cause ([`run_suites`] prints it). `run` is the runner's own stop that came of it.
    OneStopped { run: RunError },
    /// A capability the command needs is not in its `Io`.
    Missing(Missing),
    /// The loop asked for a head's answers, but every suite is opened without a head.
    NoHead { effect: &'static str },
    /// The loop asked to open a suite this request does not have.
    NoSuite { suite: SuiteId },
    TooManyRows { count: usize },
    /// The tests record could not be read.
    Record(TestsRecordError),
    /// Nothing runs, nothing is owed and no status came.
    Stalled,
    /// More steps than [`STEPS_PER_TEST`] per test.
    Steps { most: usize },
    /// The output stream refused a write.
    Print,
    /// A pinned child's storage must come from the caller's process heap.
    ChildHeap,
    /// [`CODES`] is `Pooled` and the command's pool gave no code worker (D194): one worker, or
    /// none idle at the start. Refused by name, never made serially in its place (rule 3).
    NoCodeWorkers { have: u32 },
    /// The code relay could not be made (its own words, D194).
    Relay(RelayError),
    /// A code worker failed, or did not end by [`END_WAIT`] after the run (D194).
    CodeWorkers(bstd::task::TaskError),
    /// The CAS store refused reading or writing incremental test cache records.
    CacheStore { what: &'static str, why: crate::test_cache::CacheError },
    PolyCodeSnapshot(blaze_cas::plain::SnapshotError),
    /// The command received a termination signal (SIGINT/SIGTERM), stopped only the already-running
    /// children, and exited without starting remaining tests.
    Interrupted { by: By, stopped: u32 },
}

impl fmt::Display for DriveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriveError::Loop(error) => write!(f, "blaze test: {error}"),
            DriveError::Run(error) => write!(f, "blaze test: {error}"),
            DriveError::One(error) => write!(f, "blaze test: {error}"),
            DriveError::OneStopped { run } => write!(f, "blaze test: the suite stopped: blaze could not go on serving the tests' processes (the `could not be run` line above the summary names the test and why; a failure that is one test's is its NOT RUN instead): {run}"),
            DriveError::Missing(missing) => write!(f, "blaze test: {missing}"),
            DriveError::NoHead { effect } => write!(f, "blaze test: the loop asked {effect}, but no suite has a head yet (test_drive.rs opens every suite without one)"),
            DriveError::NoSuite { suite } => write!(f, "blaze test: suite {} is outside the selected inventory", suite.0),
            DriveError::TooManyRows { count } => write!(f, "blaze test: {count} test rows exceed the runner's u32 row limit"),
            DriveError::Record(error) => write!(f, "blaze test: {error}"),
            DriveError::Stalled => f.write_str("blaze test: the loop waits for nothing, runs nothing and gave no status (rule 18)"),
            DriveError::Steps { most } => write!(f, "blaze test: the loop took more than {most} steps (rule 18)"),
            DriveError::Print => f.write_str("blaze test: the output stream refused a write"),
            DriveError::ChildHeap => f.write_str("blaze test: the child pool needs the process heap to pin its lazy parents"),
            DriveError::NoCodeWorkers { have } => write!(f, "blaze test: code made by the command's workers (test_drive.rs `CODES` = `Pooled`, D194) needs at least one worker beside the command thread, and the command's pool of {have} gave none (bstd task.rs `must_overlap`)"),
            DriveError::Relay(error) => write!(f, "blaze test: {error}"),
            DriveError::CodeWorkers(error) => write!(f, "blaze test: the command's code workers (D194): {error}"),
            DriveError::CacheStore { what, why } => write!(f, "blaze test: {what}: {why}"),
            DriveError::PolyCodeSnapshot(why) => write!(f, "blaze test: canonical code: {why}"),
            DriveError::Interrupted { by, stopped } => write!(f, "blaze test: stopped by {} ({stopped} running test(s) stopped; remaining tests not started)", by.name()),
        }
    }
}

impl From<LoopError> for DriveError {
    fn from(error: LoopError) -> DriveError {
        DriveError::Loop(error)
    }
}

impl From<RunError> for DriveError {
    fn from(error: RunError) -> DriveError {
        DriveError::Run(error)
    }
}

/// Why one test's run failed in blaze, by step.
#[derive(Debug)]
pub(crate) enum OneError {
    NoRow { row: u32 },
    Record(TestsRecordError),
    Frame(blaze_mem::MemError),
    Path(PathError),
    Temp(FsError),
    Home(bstd::fs::HomeError),
    NoHome,
    /// Home resolution failed, e.g. because the environment capability was narrowed.
    HomeEnvironment(Box<str>),
    Parent(ParentError),
    CodeKeys(core::cell::BorrowMutError),
    PrefetchState { suite: SuiteId, missing: &'static str },
    BootImage(crate::boot_image::BootImageError),
    CannotBuild(InstanceRefusal),
    Launcher(crate::own_process::OwnError),
    /// No file at `launcher`, the launcher's path beside this binary `exe`
    /// (own_process.rs `launcher_beside`): no test can start.
    NoLauncher { launcher: Box<str>, exe: Box<str> },
    /// Whether the launcher is at `launcher` could not be looked at: the refusal's words.
    LauncherNotLooked { launcher: Box<str>, why: Box<str> },
    /// The sandbox cannot represent the requested test or one of its paths.
    Profile { why: Box<str> },
    #[cfg(any(test, all(windows, target_arch = "aarch64")))]
    WindowsReport,
    Start(ProcError),
    Pipe(ProcError),
    MissingPipe { stream: &'static str },
    Capture(FsError),
    CaptureBounds,
    ShortCapture { read: u64, written: u64 },
    Diagnostic(bstd::out::OutError),
    Loop(RunLoopError),
    Signals(SignalError),
    /// The code relay refused a step (D194: its own words name the child, worker or key).
    Relay(RelayError),
    /// The test's code for `instance` was asked of the command's workers and did not come
    /// within `waited` nanoseconds ([`CODE_WAIT`], D194): the test is stopped, never waited out.
    CodeLate { instance: crate::run_fault::Named, symbol: [u8; 32], waited: u64 },
    /// A make, or a worker's ask for the proc-macro runner, could not be handed over the code
    /// workers' channel `chan` (D194): the worker `worker` is gone, or the hand-over stopped so.
    CodeHandOff { chan: &'static str, worker: usize, why: &'static str },
    /// Preparing `CARGO_BIN_EXE_*` launcher stubs or their Unix code-server socket failed.
    Bins(crate::test_bins::BinStubError),
    /// Host-side code serving for a spawned `CARGO_BIN_EXE_*` workspace binary failed.
    BinServe(crate::test_bins::BinServeError),
}

impl fmt::Display for OneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OneError::NoRow { row } => write!(f, "the tests record has no row {row}"),
            OneError::Record(error) => write!(f, "{error}"),
            OneError::Frame(error) => write!(f, "a test's frame: {error:?}"),
            OneError::Path(error) => write!(f, "a test's folder name: {error:?}"),
            OneError::Temp(error) => write!(f, "a test's temporary folder: {error}"),
            OneError::Home(error) => write!(f, "the home's folders: {error}"),
            OneError::NoHome => f.write_str("the command's environment names no Blaze or user home"),
            OneError::HomeEnvironment(why) => write!(f, "the command's environment: {why}"),
            OneError::Parent(error) => write!(f, "a test's run parent: {error}"),
            OneError::CodeKeys(error) => write!(f, "recording persisted code keys in the test suite: {error}"),
            OneError::PrefetchState { suite, missing } => write!(f, "prefetching test suite {}: missing {missing}", suite.0),
            OneError::BootImage(error) => write!(f, "a test's warm boot image: {error}"),
            OneError::CannotBuild(refusal) => refusal.fmt(f),
            OneError::Launcher(error) => write!(f, "the launcher: {error}"),
            OneError::NoLauncher { launcher, exe } => write!(
                f,
                "no `{}` beside `{exe}` (looked for at `{launcher}`): every test starts in it; it is built with blaze and installed next to it",
                crate::own_process::LAUNCHER
            ),
            OneError::LauncherNotLooked { launcher, why } => write!(f, "whether the launcher is at `{launcher}` could not be looked at: {why}"),
            OneError::Profile { why } => write!(f, "a test's sandbox profile: {why}"),
            #[cfg(any(test, all(windows, target_arch = "aarch64")))]
            OneError::WindowsReport => f.write_str("unexpected data after the Windows test launcher finished"),
            #[cfg(target_os = "macos")]
            OneError::Start(error) => write!(f, "a test's launcher did not start under {SANDBOX_EXEC}: {error}"),
            #[cfg(target_os = "linux")]
            OneError::Start(error) => write!(f, "a test's launcher did not start confined: {error}"),
            #[cfg(not(any(target_os = "macos", target_os = "linux")))]
            OneError::Start(error) => write!(f, "a test's launcher did not start in its sandbox: {error}"),
            OneError::Pipe(error) => write!(f, "a test's output: {error}"),
            OneError::MissingPipe { stream } => write!(f, "the test launcher was started with piped {stream} but supplied no read end"),
            OneError::Capture(error) => write!(f, "the test's stderr capture: {error}"),
            OneError::CaptureBounds => f.write_str("a test capture length or offset exceeded its bounds"),
            OneError::ShortCapture { read, written } => write!(f, "the test's stderr capture ended after {read} of {written} recorded bytes"),
            OneError::Diagnostic(error) => write!(f, "writing the test's signal report: {error}"),
            OneError::Loop(error) => write!(f, "a test's run: {error}"),
            OneError::Signals(error) => write!(f, "a test's run: the parent's signals: {error}"),
            OneError::Relay(error) => write!(f, "a test's code: {error}"),
            OneError::CodeHandOff { chan, worker, why } => write!(f, "a test's code: code worker {worker}'s channel `{chan}` {why} (test_drive.rs `CodePool`, D194)"),
            OneError::CodeLate { instance, symbol, waited } => write!(
                f,
                "a test's code: {} was asked of the command's workers and did not come in {}.{} s (test_drive.rs `CODE_WAIT`, D194; rule 18)",
                InstanceName(instance, *symbol),
                waited / 1_000_000_000,
                waited % 1_000_000_000 / 100_000_000,
            ),
            OneError::Bins(error) => write!(f, "{error}"),
            OneError::BinServe(error) => write!(f, "{error}"),
        }
    }
}

/// A particular first call for which the parent could not produce code. Kept typed until
/// the plan has matched the answer to the flight for this suite and tests-record row.
#[derive(Debug)]
pub(crate) struct InstanceRefusal {
    instance: crate::run_fault::Named,
    symbol: [u8; 32],
    site: Option<InstanceSite>,
    cause: RefusalCause,
}

#[derive(Debug)]
enum RefusalCause {
    Build(ParentError),
    Unresolved,
}

/// Why blaze could not finish a test it started: that test's NOT RUN (rule 20), never a pass
/// and never the suite's stop. Its process was stopped and reaped before this is heard.
#[derive(Clone, Copy, Debug)]
pub(crate) enum NotRunCause<'e> {
    /// A first call whose instance blaze could not make.
    Code(&'e InstanceRefusal),
    /// A workspace binary (`CARGO_BIN_EXE_*`) the test started that blaze could not serve
    /// ([`crate::test_bins::BinServeError::is_tests`]): the first test that needed it carries the
    /// whole cause, each later one [`crate::test_bins::BinServeWhy::Unservable`].
    Bin(&'e crate::test_bins::BinServeError),
}

impl NotRunCause<'_> {
    /// The cause's class, as the closing lines group the tests not run (test_loop.rs
    /// `TestLoop::groups`): one group for code not built, one per binary not served.
    pub(crate) fn group(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        match self {
            NotRunCause::Code(_) => out.write_str("its code could not be built"),
            NotRunCause::Bin(why) => write!(out, "its helper binary `{}/{}` could not be served", why.package, why.bin),
        }
    }
}

impl fmt::Display for NotRunCause<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotRunCause::Code(refusal) => fmt::Display::fmt(refusal, f),
            NotRunCause::Bin(why) => write!(f, "its helper {why}"),
        }
    }
}

#[derive(Debug)]
enum InstanceSite {
    Source(crate::run_fault::SiteShown),
    Item { item: ItemKey, byte: u32 },
}

struct InstanceName<'n>(&'n crate::run_fault::Named, [u8; 32]);

impl fmt::Display for InstanceName<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use crate::run_fault::Named;
        match self.0 {
            Named::Shown { item, args } => {
                write!(f, "{item}")?;
                if let Some(args) = args {
                    write!(f, " {args}")?;
                }
            }
            Named::Path(path) => f.write_str(path)?,
            Named::Item(item) => write!(f, "fn {:#x}", item.0)?,
            Named::NoRow => {
                write!(f, "symbol {}", blaze_hex::Hex(&self.1))?;
            }
        }
        Ok(())
    }
}

impl fmt::Display for InstanceRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // A refusal made on a code worker is named and placed by that worker's maker (D194): the
        // command thread's walk has no program of its own to show or place it by.
        let crossed = if let RefusalCause::Build(ParentError::CodeRefused { why, .. }) = &self.cause {
            Some(why)
        } else {
            None
        };
        match crossed.and_then(|why| why.instance.as_ref()) {
            Some(shown) => f.write_str(shown.as_str())?,
            None => write!(f, "{}", InstanceName(&self.instance, self.symbol))?,
        }
        match (crossed.and_then(|why| why.site.as_ref()), &self.site) {
            (Some(site), _) => write!(f, " at {}:{}:{}", site.file.as_str(), site.line, site.column)?,
            (None, Some(InstanceSite::Source(site))) => write!(f, " at {}:{}:{}", site.file, site.line, site.column)?,
            (None, Some(InstanceSite::Item { item, byte })) => write!(f, " at byte {byte} of item {:#x}", item.0)?,
            (None, None) => {}
        }
        let cause = match &self.cause {
            RefusalCause::Build(cause) => cause,
            RefusalCause::Unresolved => return f.write_str(": the first-call stub requested this symbol, but the program has no callable record for it"),
        };
        match cause {
            ParentError::Walk {
                why: blaze_ladder::body_ids::WalkError::Make { why: blaze_ladder::run::RunError::Build { error, .. }, .. }, ..
            } => write!(f, ": {error}"),
            ParentError::Walk { why: blaze_ladder::body_ids::WalkError::Make { why, .. }, .. } => write!(f, ": {why}"),
            // The two arms above, as the refusal's worker printed them (`code_pool::cross_walk_error`).
            ParentError::CodeRefused { why: CodeRefusal { cause: Some(cause), whole, .. }, .. } => {
                write!(f, ": {cause}")?;
                if !whole {
                    f.write_str(run_parent::WORDS_CUT)?;
                }
                Ok(())
            }
            ParentError::Special { why, .. } => write!(f, ": {why}"),
            cause => write!(f, ": {cause}"),
        }
    }
}

/// Only a refusal of the requested instance belongs to its test. A broken shared record, a
/// wire error, or an invariant of the parent stops the command; a names-record read that did
/// not answer while one instance was made (`LazyRefusal::RecordsVoid`) is that test's. Keep the walk alive until the instance and item-relative site have been named.
fn test_parent_error_places(places: &mut impl crate::run_fault::Places<std::boxed::Box<str>>, cause: ParentError) -> OneError {
    let Some((symbol, location)) = instance_site(&cause) else { return OneError::Parent(cause) };
    let site = location.map(|(item, byte)| match places.site(item, byte) {
        Some(shown) => InstanceSite::Source(shown),
        None => InstanceSite::Item { item, byte },
    });
    OneError::CannotBuild(InstanceRefusal { instance: places.named(symbol), symbol, site, cause: RefusalCause::Build(cause) })
}

/// The test whose instance could not be made, and where (its tabled fn and [`refused_byte`]),
/// or `None` for a fault that is the suite's own: whose it is is [`ParentError::scope`]'s
/// answer alone (blaze-ladder scope.rs, the one home of that sorting); this says only where.
/// INVERTED (wave-1119, handoff c8): every failure of making ONE instance is that test's NOT RUN
/// (rule 20), and only the classes scope.rs names stop the suite (rule 19). Before, the test's
/// classes were listed and every class not on the list stopped the suite: three new front-end
/// classes stopped whole suites in one day that way (`LazyRefusal::RecordsVoid` at tempo a1425;
/// `LazyRefusal::NotFound` at tempo-primitives 15:06, "the suite stopped" with 165 tests passing
/// at 14:41).
fn instance_site(cause: &ParentError) -> Option<([u8; 32], Option<(ItemKey, u32)>)> {
    use blaze_ladder::body_ids::WalkError;
    use blaze_ladder::scope::Scope;

    if cause.scope() == Scope::Suite {
        return None;
    }
    if let ParentError::Walk { symbol, why } = cause {
        let location = match why {
            // A stored read list that could not be asked again is the instance's own
            // failure as much as a failed make is (scope.rs rates both by `why`).
            WalkError::Make { tabled, why } | WalkError::Verify { tabled, why } => (*tabled, refused_byte(why)),
            WalkError::NoBody { tabled }
            | WalkError::NoCrateFact { tabled, .. }
            | WalkError::Name { tabled, .. }
            | WalkError::NameTooLarge { tabled, .. }
            | WalkError::ArenaFull { tabled, .. }
            | WalkError::RecursionLimit { tabled, .. } => (*tabled, 0),
            WalkError::Making { .. } | WalkError::NotBegun { .. } | WalkError::TwoTabled { .. }
            | WalkError::Store(_) | WalkError::Entry { .. } | WalkError::Unverified { .. } | WalkError::Cap { .. } => return None,
        };
        return Some((*symbol, Some(location)));
    }
    if let ParentError::CodeRefused { symbol, why } = cause {
        return Some((*symbol, why.at));
    }
    if let ParentError::Special { symbol, .. } = cause {
        return Some((*symbol, None));
    }
    if let ParentError::NotChecked { function, symbol, .. } = cause {
        return Some((*symbol, Some((*function, 0))));
    }
    if let ParentError::NoPersonality { function, symbol, .. } = cause {
        return Some((*symbol, function.map(|item| (item, 0))));
    }
    None
}

/// The byte of the body where making one instance refused (`0`: the body, no place). A refusal
/// a later instance carried (`NotBuilt`) is placed by the refusal it holds. Whose it is is
/// `RunError::scope`'s.
fn refused_byte(why: &blaze_ladder::run::RunError) -> u32 {
    use blaze_ladder::front2::program::Front2Refusal;
    use blaze_ladder::run::RunError;
    if let RunError::NotBuilt { refusal, .. } = why {
        return refused_byte(refusal);
    }
    if let RunError::Build { range: Some(range), .. } | RunError::Front2(Front2Refusal::Literal { range, .. }) = why {
        return range.start;
    }
    0
}

#[cfg(test)]
pub(crate) mod refusal_tests {
    use super::{
        ContentId, Duration, Exit, InstanceRefusal, InstanceSite, ItemKey, ParentError, ProcError,
        RefusalCause, RunFault, RunStep, Stopped, classify_kill, instance_site, stop_child,
    };
    #[cfg(target_os = "macos")]
    use super::{Deadline, ParentDeath, Piped, RunChild, RunSpec, Started, Streams};
    use blaze_ladder::body_ids::WalkError;
    use blaze_ladder::code_records::{CodeKey, CodeRecordError, StoreError};
    use blaze_ladder::run::{Named, RunError};

    /// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
    #[derive(Clone, Copy)]
    enum TestIgnore {
        /// A cause the test made only to ask [`instance_site`] where it belongs.
        Sorted,
    }

    impl bstd::error::Why for TestIgnore {
        fn id(self) -> &'static str {
            match self {
                TestIgnore::Sorted => "sorted: a cause the test made only to ask `instance_site` whose it is; the assertion reads the answer and nothing else holds the cause",
            }
        }
    }

    /// [`instance_site`] of a cause the test made, the cause ended once its answer is read.
    fn site_of(cause: ParentError) -> Option<([u8; 32], Option<(ItemKey, u32)>)> {
        let site = instance_site(&cause);
        bstd::error::ignored(cause, TestIgnore::Sorted);
        site
    }

    pub(crate) fn missing_code() -> InstanceRefusal {
        let symbol = [17; 32];
        let item = ItemKey(3);
        InstanceRefusal {
            instance: crate::run_fault::Named::Path("lib::callee".into()),
            symbol, site: Some(InstanceSite::Item { item, byte: 15 }),
            cause: RefusalCause::Build(ParentError::NotChecked { function: item, path: Some("lib::callee".into()), symbol, why: crate::run_ids::NotRunnable::Checked(crate::run_ids::Checked::Absent(crate::run_ids::Missing::NoRecord)) }),
        }
    }

    #[test]
    fn a_store_or_wire_error_is_never_a_test_refusal() {
        let symbol = [17; 32];
        let item = ItemKey(3);
        let named = || Named { path: "lib::callee".into(), at: blaze_ladder::front_words::At { file: 0, place: 80 } };
        let make = |why| ParentError::Walk { symbol, why: WalkError::Make { tabled: item, why } };
        let store = || StoreError::TwoValues { key: CodeKey(ContentId([7; 32])) };
        assert_eq!(site_of(ParentError::Walk { symbol, why: WalkError::Store(store()) }), None);
        assert_eq!(site_of(make(RunError::CodeRecord { function: named(), error: CodeRecordError::Store(store()) })), None);
        assert_eq!(site_of(ParentError::UndeclaredSlot { slot: 4 }), None);
        let range = blaze_typeck::Range { start: 15, end: 22 };
        let why = RunError::Front2(blaze_ladder::front2::program::Front2Refusal::Literal { function: "lib::callee".into(), what: "an unsupported literal", range });
        assert_eq!(site_of(make(why)), Some((symbol, Some((item, range.start)))));
    }

    /// A test's code blaze refuses (a static's data, a thread local, a lowering, an unwinding
    /// raise) is that test's NOT RUN, and a refusal carried by `NotBuilt` is judged by what it
    /// carries. PLANTED: `NotBuilt` carrying a store's fault stays the suite's stop (rule 19),
    /// never one test's refusal.
    #[test]
    fn a_refusal_of_the_tests_code_is_its_own_and_a_carried_fault_is_not() {
        let symbol = [17; 32];
        let item = ItemKey(3);
        let named = || Named { path: "lib::callee".into(), at: blaze_ladder::front_words::At { file: 0, place: 80 } };
        let make = |why| ParentError::Walk { symbol, why: WalkError::Make { tabled: item, why } };
        let range = blaze_typeck::Range { start: 15, end: 22 };
        assert_eq!(site_of(make(RunError::UnwindRaised { function: named() })), Some((symbol, Some((item, 0)))));
        assert_eq!(site_of(make(RunError::Lower { refusals: std::vec::Vec::new(), shown: "a lowering".into() })), Some((symbol, Some((item, 0)))));
        let literal = RunError::Front2(blaze_ladder::front2::program::Front2Refusal::Literal { function: "lib::callee".into(), what: "an unsupported literal", range });
        let carried = RunError::NotBuilt { refusal: std::boxed::Box::new(literal), not_built: 1, reached: 2 };
        assert_eq!(site_of(make(carried)), Some((symbol, Some((item, range.start)))), "a carried refusal is judged by what it carries");
        let store = RunError::CodeRecord { function: named(), error: CodeRecordError::Store(StoreError::TwoValues { key: CodeKey(ContentId([7; 32])) }) };
        let carried = RunError::NotBuilt { refusal: std::boxed::Box::new(store), not_built: 1, reached: 2 };
        assert_eq!(site_of(make(carried)), None, "planted: a carried store fault stops the suite");
    }

    /// Before (tempo a1425, 2026-11-21): a make the names records voided fell to `_` and stopped
    /// the suite. Now it is that test's NOT RUN at the instance stepped. CONTROL: the same void
    /// carried with a store's fault beside it in the walk (`WalkError::Store`) still stops the
    /// suite; TWIN: the void carried by `NotBuilt` is judged by what it carries, the same.
    #[test]
    fn a_make_the_names_records_voided_is_that_tests_not_run() {
        use blaze_ladder::front2::program::{Front2Refusal, lazy::LazyRefusal};
        let symbol = [17; 32];
        let item = ItemKey(3);
        let make = |why| ParentError::Walk { symbol, why: WalkError::Make { tabled: item, why } };
        let void = || RunError::Front2(Front2Refusal::Lazy(LazyRefusal::RecordsVoid { tabled: item, first: "no record answers yet".into(), kept: 1, dropped: 0 }));
        assert_eq!(site_of(make(void())), Some((symbol, Some((item, 0)))));
        let carried = RunError::NotBuilt { refusal: std::boxed::Box::new(void()), not_built: 1, reached: 2 };
        assert_eq!(site_of(make(carried)), Some((symbol, Some((item, 0)))), "twin: a carried void is the test's too");
        let store = StoreError::TwoValues { key: CodeKey(ContentId([7; 32])) };
        assert_eq!(site_of(ParentError::Walk { symbol, why: WalkError::Store(store) }), None, "control: a store fault stops the suite");
    }

    /// A walk bound the test's code passes (a name past its cap, the names' arena full, an item
    /// past `#![recursion_limit]`) is that test's NOT RUN, at the fn it reached. CONTROL: the
    /// walk's instance cap (`Cap`, blaze's own bound on the whole walk) stays the suite's stop.
    #[test]
    fn a_walk_bound_the_tests_code_passes_is_its_own() {
        let symbol = [17; 32];
        let (item, declarer) = (ItemKey(3), ItemKey(4));
        let walk = |why| ParentError::Walk { symbol, why };
        let recursion = WalkError::RecursionLimit { tabled: item, item, declarer: Some(declarer), depth: 129, limit: 128 };
        assert_eq!(site_of(walk(recursion)), Some((symbol, Some((item, 0)))));
        let large = WalkError::NameTooLarge { tabled: item, declarer: Some(declarer), bytes: 1 << 30, most: 1 << 29, heads: [Some(item), None, None] };
        assert_eq!(site_of(walk(large)), Some((symbol, Some((item, 0)))));
        let arena = WalkError::ArenaFull { tabled: item, bytes: 1 << 32, adding: 20 };
        assert_eq!(site_of(walk(arena)), Some((symbol, Some((item, 0)))));
        assert_eq!(site_of(walk(WalkError::Cap { most: 4 })), None, "control: the walk's own cap stops the suite");
    }

    /// INVERTED (wave-1119, handoff c8): a failure of making an instance that no stopping class
    /// names is that test's NOT RUN. tempo-primitives 15:06: `LazyRefusal::NotFound` (a fn the
    /// cold search did not find) fell to `_` and stopped the suite. TWINS: `NotFound` carried by
    /// `NotBuilt` and through a row's refusal, and `Unanswered`, which no list names, are the
    /// test's too. PLANTED: a store fault carried by `NotBuilt` still stops the suite. CONTROLS:
    /// the program's queue cap (`Front2Refusal::Capped`) and the run's instance bound
    /// (`TooManyInstances`) stop it.
    #[test]
    fn every_failure_to_make_an_instance_is_its_tests_unless_named() {
        use blaze_ladder::front2::program::{Front2Refusal, lazy::LazyRefusal};
        let symbol = [17; 32];
        let item = ItemKey(3);
        let named = || Named { path: "lib::callee".into(), at: blaze_ladder::front_words::At { file: 0, place: 80 } };
        let make = |why| ParentError::Walk { symbol, why: WalkError::Make { tabled: item, why } };
        let not_found = || LazyRefusal::NotFound { key: item, krate: "crate 91".into(), searched: "its item, module and variant rows".into() };
        assert_eq!(site_of(make(RunError::Front2(Front2Refusal::Lazy(not_found())))), Some((symbol, Some((item, 0)))));
        let carried = RunError::NotBuilt { refusal: std::boxed::Box::new(RunError::Front2(Front2Refusal::Lazy(not_found()))), not_built: 1, reached: 2 };
        assert_eq!(site_of(make(carried)), Some((symbol, Some((item, 0)))), "twin: carried by `NotBuilt`");
        let row = Front2Refusal::Lazy(LazyRefusal::Row { function: "lib::callee".into(), refusal: std::boxed::Box::new(Front2Refusal::Lazy(not_found())) });
        assert_eq!(site_of(make(RunError::Front2(row))), Some((symbol, Some((item, 0)))), "twin: through a row's refusal");
        let unanswered = Front2Refusal::Lazy(LazyRefusal::Unanswered { question: "each_item", item: "crate 91".into() });
        assert_eq!(site_of(make(RunError::Front2(unanswered))), Some((symbol, Some((item, 0)))), "twin: a class no list names is the test's");
        let store = RunError::CodeRecord { function: named(), error: CodeRecordError::Store(StoreError::TwoValues { key: CodeKey(ContentId([7; 32])) }) };
        let carried = RunError::NotBuilt { refusal: std::boxed::Box::new(store), not_built: 1, reached: 2 };
        assert_eq!(site_of(make(carried)), None, "planted: a carried store fault stops the suite");
        let capped = Front2Refusal::Capped { entry: "lib::main".into(), queued: 9, cap: 8, items: 9, forced: false, report: "".into() };
        assert_eq!(site_of(make(RunError::Front2(capped))), None, "control: the program's queue cap stops the suite");
        assert_eq!(site_of(make(RunError::TooManyInstances)), None, "control: the run's instance bound stops the suite");
    }

    #[test]
    fn stop_child_reaps_already_exited_and_handles_macos_zombie_killpg_eperm() {
        use bstd::procs::{Act, ProcId, Reaped, SimChild};

        // 1. Already exited: reaped directly without calling kill() (which would fail with EPERM on macOS).
        let acts_exited = [Act::Exit { after: Duration::ZERO, status: 0 }];
        let mut exited = SimChild::new(&acts_exited, 1, ProcId(2650));
        assert!(matches!(stop_child(&mut exited), Ok(Stopped::Exited { exit: Exit::Exited(0), .. })));
        assert!(!exited.killed(), "already-exited child must be reaped without calling kill()");

        // 2. Running and kill() succeeds.
        let acts_running = [Act::Hang];
        let mut running = SimChild::new(&acts_running, 2, ProcId(2651));
        assert!(matches!(stop_child(&mut running), Ok(Stopped::Killed { exit: Exit::Signaled(9), .. })));
        assert!(running.killed(), "still-running child must be killed");

        // 3. Narrow TOCTOU race: wait saw Running, then child exited to zombie before kill(-pgid, SIGKILL) -> EPERM.
        let eperm = ProcError {
            proc: Some(ProcId(2650)),
            step: RunStep::Kill,
            fault: RunFault::Host { what: "killing its process group", os: 1 },
        };
        let race: Result<Reaped<()>, ProcError> = Err(eperm);
        if cfg!(target_os = "macos") {
            assert!(matches!(classify_kill(race), Ok(Stopped::ZombieRace)), "macOS zombie killpg EPERM race must not abort suite");
        } else {
            assert!(classify_kill(race).is_err(), "non-macOS EPERM must remain an error");
        }

        // 4. Control: non-EPERM host errors are never swallowed on any OS.
        let einval = ProcError {
            proc: Some(ProcId(2650)),
            step: RunStep::Kill,
            fault: RunFault::Host { what: "killing its process group", os: 22 },
        };
        let bad: Result<Reaped<()>, ProcError> = Err(einval);
        assert!(classify_kill(bad).is_err(), "control: non-EPERM kill error must propagate");
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn stop_child_reaps_real_macos_zombie_own_group_without_eperm() {
        use bstd::io::Io;
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io: Io = bstd::test::native("/tmp".as_ref()).expect("native world over /tmp");
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let spawner = io.need_host().expect("host").spawner().expect("spawner");

        // 1. Spawn a real own-group child that exits immediately (becomes a zombie).
        //    Raw `kill()` on this child returns EPERM on macOS XNU; `stop_child()` must reap cleanly.
        let args_exit = ["-c", "exit 0"];
        let spec_exit = RunSpec {
            program: "/bin/sh",
            arg0: None,
            args: &args_exit,
            env: &[],
            dir: "/",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, pipes } = spawner.start_served(&cx, &spec_exit).expect("start exiting child");
        // Wait for the child's stdout pipe to close (EOF) so the child has definitely exited to a zombie.
        let stdout = pipes.stdout.expect("stdout pipe");
        let mut scratch = [0u8; 16];
        let eof_deadline = Deadline::after(child.now(), Duration::from_secs(5));
        loop {
            match stdout.read(&mut scratch, eof_deadline).expect("read stdout") {
                Piped::Closed => break,
                Piped::Bytes(_) => {}
                Piped::Deadline => panic!("exiting child did not close stdout within 5s"),
            }
        }
        match stop_child(child) {
            Ok(Stopped::Exited { exit: Exit::Exited(0), .. } | Stopped::ZombieRace | Stopped::Killed { .. }) => {}
            other => panic!("expected zombie own-group child to reap cleanly without EPERM, got {:?}", other.map(|_| ())),
        }

        // 2. Control: a real live own-group child is killed cleanly with SIGKILL.
        let args_sleep = ["30"];
        let spec_sleep = RunSpec {
            program: "/bin/sleep",
            arg0: None,
            args: &args_sleep,
            env: &[],
            dir: "/",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, .. } = spawner.start_served(&cx, &spec_sleep).expect("start sleeping child");
        match stop_child(child) {
            Ok(Stopped::Killed { exit: Exit::Signaled(9), .. }) => {}
            other => panic!("expected live own-group child to be killed with SIGKILL, got {:?}", other.map(|_| ())),
        }
    }
}

/// What the loop files: blaze-run result.rs records, the head and the postings.
pub(crate) trait Filed {
    fn file(&mut self, suite: SuiteId, test: TestId, address: Address, slot: Slot, bytes: &[u8]) -> Result<(), DriveError>;
    fn flaky(&mut self, suite: SuiteId, test: TestId) -> Result<(), DriveError>;
    fn head(&mut self, suite: SuiteId, bytes: &[u8]) -> Result<(), DriveError>;
    fn postings(&mut self, suite: SuiteId, bytes: &[u8]) -> Result<(), DriveError>;
}

fn asked<'s>(
    unit: TestUnit<'s>,
    row: blaze_scope::tests_record::TestRow<'s>,
    builder: &Builder,
    grants_digest: [u8; 32],
    args: &[&str],
    output: crate::test_args::OutputMode,
) -> blaze_run::plan::Asked<'s> {
    let test = crate::test_cache::test_id(unit, row, builder, grants_digest, args, output);
    asked_with_id(row, test)
}

fn asked_with_id<'s>(row: blaze_scope::tests_record::TestRow<'s>, test: TestId) -> blaze_run::plan::Asked<'s> {
    use blaze_scope::tests_record::ShouldPanic;
    let should_panic = match row.should_panic {
        ShouldPanic::No => blaze_run::plan::ShouldPanic::No,
        ShouldPanic::Yes => blaze_run::plan::ShouldPanic::Yes,
        ShouldPanic::WithMessage(text) => blaze_run::plan::ShouldPanic::WithText(text),
    };
    blaze_run::plan::Asked { test, path: row.path, ignore: row.ignore, bench: row.bench, should_panic }
}

fn record_row<'s>(tests: TestRows<'s>, at: usize) -> Result<blaze_scope::tests_record::TestRow<'s>, DriveError> {
    tests.row(at).map_err(DriveError::Record)?.ok_or_else(|| DriveError::Record(TestsRecordError::Row { row: at, what: "no row inside the count" }))
}

/// Why a row cannot be entered, asked before its run.
pub(crate) trait Refuse {
    /// The refusal's words (they name the test), or `None`.
    fn refusal(&mut self, row: u32) -> Result<Option<&str>, OneError>;
}

/// Bridges `TestCache` with the command-thread `entered_sink` and `read_sink` so newly resolved
/// function metadata and checkout-relative reads are flushed into `TestCache` before
/// `Answers::answer` computes the run's address.
struct CacheAnswers<'a, 'c, 'm, D: blaze_core::Driver> {
    cache: &'c mut crate::test_cache::TestCache<'a, 'm, D>,
    sink: &'c RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>>,
    read_sink: &'c RefCell<Scratch<'a, (SuiteId, crate::test_cache::RecordedRead<'a>)>>,
}

impl<'a, D: blaze_core::Driver> CacheAnswers<'a, '_, '_, D> {
    fn drain_sink(&mut self) {
        let mut drained = self.sink.borrow_mut();
        for (suite, entry) in drained.iter() {
            self.cache.record_entered(*suite, core::slice::from_ref(entry));
        }
        drained.clear();
        let mut drained_reads = self.read_sink.borrow_mut();
        for (suite, read) in drained_reads.iter() {
            self.cache.record_reads(*suite, core::slice::from_ref(read));
        }
        drained_reads.clear();
    }
}

impl<D: blaze_core::Driver> Answers for CacheAnswers<'_, '_, '_, D> {
    fn answer<'s>(&'s mut self, suite: SuiteId, test: TestId, entered: &[FnName], reads: &[ReadName], digests: &mut cap::Vec<(ReadName, ReadDigest)>) -> Result<(Address, AtAddress<'s>), RunError> using alloc: Alloc<'_> {
        self.drain_sink();
        self.cache.answer(suite, test, entered, reads, digests)
    }
}

/// Suite summary metadata recorded during `prepare_suites_with_opts` for the live `TestTui`.
#[derive(Clone, Copy)]
struct SuiteTuiMeta<'a> {
    package: &'a str,
    target: &'a str,
    total: u32,
}

/// Thin zero-allocation driver bridge feeding `TestLoop` start/completion events into
/// `blaze_screen::TestTui` and publishing `Step::TestTui` snapshots to `Watch`.
struct TestTuiBridge<'w, 'a> {
    tui: blaze_screen::TestTui,
    watch: &'w dyn Watch,
    locations: &'a [Location],
    suite_meta: &'a [SuiteTuiMeta<'a>],
    began_ns: u64,
    seen_entries: usize,
    seen_not_run: usize,
    seen_not_built: usize,
}

impl<'w, 'a> TestTuiBridge<'w, 'a> {
    fn new(
        watch: &'w dyn Watch,
        locations: &'a [Location],
        suite_meta: &'a [SuiteTuiMeta<'a>],
        worker_slots: u16,
        began_ns: u64,
        machine: &TestLoop<'_, '_>,
    ) -> Self {
        let mut target_buf = blaze_screen::LineBuf::<{ blaze_screen::SUITE_NAME_BYTES }>::new();
        let first_pkg = suite_meta.first().map(|m| m.package).unwrap_or("");
        let same_pkg = !first_pkg.is_empty() && suite_meta.iter().all(|m| m.package == first_pkg);
        let target = if same_pkg {
            first_pkg
        } else if suite_meta.is_empty() {
            ""
        } else if write!(target_buf, "{} suites", suite_meta.len()).is_ok() {
            target_buf.as_str()
        } else {
            "multiple suites"
        };
        let mut tui = blaze_screen::TestTui::new(blaze_screen::TestTuiOpts {
            caps: blaze_screen::Caps { live: true, cols: 140, rows: 24, unicode: true },
            worker_slots,
            target,
        });
        for meta in suite_meta {
            let mut label = blaze_screen::LineBuf::<{ blaze_screen::SUITE_NAME_BYTES }>::new();
            let name = if write!(label, "{}/{}", meta.package, meta.target).is_ok() {
                label.as_str()
            } else {
                meta.target
            };
            tui.register_suite(name, meta.total);
        }
        // Seed initial reused / ignored counts settled during `prepare_suites_with_opts`.
        for entry in machine.entries() {
            let suite_idx = machine
                .owner_of_test(entry.test)
                .and_then(|s| u8::try_from(s.0).ok())
                .unwrap_or(0);
            match entry.outcome {
                blaze_run::plan::Outcome::Cached(_) => tui.seed_suite_counts(suite_idx, 1, 0),
                blaze_run::plan::Outcome::Ignored | blaze_run::plan::Outcome::Bench => {
                    tui.seed_suite_counts(suite_idx, 0, 1);
                }
                blaze_run::plan::Outcome::Passed { .. } | blaze_run::plan::Outcome::Failed { .. } => {}
            }
        }
        watch.see(blaze_screen::Step::TestTui(tui.snapshot()));
        Self {
            tui,
            watch,
            locations,
            suite_meta,
            began_ns,
            seen_entries: machine.entries().len(),
            seen_not_run: machine.not_run().len(),
            seen_not_built: machine.not_built_len(),
        }
    }

    fn elapsed_ms(&self, now: Nanos) -> u64 {
        now.0.saturating_sub(self.began_ns) / 1_000_000
    }

    fn strip_suite_prefix<'s>(&self, suite_idx: u8, path: &'s str) -> &'s str {
        let Some(meta) = self.suite_meta.get(usize::from(suite_idx)) else {
            return path;
        };
        path.strip_prefix(meta.package)
            .and_then(|s| s.strip_prefix('/'))
            .and_then(|s| s.strip_prefix(meta.target))
            .and_then(|s| s.strip_prefix('/'))
            .unwrap_or(path)
    }

    fn slot_elapsed_ms(&self, suite_idx: u8, name: &str, now_ms: u64) -> u64 {
        self.tui
            .snapshot()
            .executing()
            .iter()
            .find(|slot| {
                slot.kind == blaze_screen::RunningSlotKind::Test
                    && slot.suite_idx == suite_idx
                    && slot.name.as_str() == name
            })
            .map_or(0, |slot| now_ms.saturating_sub(slot.started_at_ms))
    }

    fn on_start(&mut self, now: Nanos, row: u32, path: &str) {
        let now_ms = self.elapsed_ms(now);
        let suite_idx = usize::try_from(row)
            .ok()
            .and_then(|i| self.locations.get(i))
            .and_then(|loc| u8::try_from(loc.suite.0).ok())
            .unwrap_or(0);
        let name = self.strip_suite_prefix(suite_idx, path);
        self.tui.test_started(now_ms, suite_idx, name);
        self.watch.see(blaze_screen::Step::TestTui(self.tui.snapshot()));
    }

    fn sync_finished(&mut self, now: Nanos, machine: &TestLoop<'_, '_>) {
        let now_ms = self.elapsed_ms(now);
        let mut changed = false;

        let entries = machine.entries();
        if entries.len() > self.seen_entries {
            for entry in &entries[self.seen_entries..] {
                let suite_idx = machine
                    .owner_of_test(entry.test)
                    .and_then(|s| u8::try_from(s.0).ok())
                    .unwrap_or(0);
                let name = self.strip_suite_prefix(suite_idx, entry.path);
                let duration_ms = self.slot_elapsed_ms(suite_idx, name, now_ms);
                let outcome = match entry.outcome {
                    blaze_run::plan::Outcome::Passed { kept, .. } => {
                        blaze_screen::TestOutcome::Pass { duration_ms, not_cached: kept.is_err() }
                    }
                    blaze_run::plan::Outcome::Failed { why, .. } => {
                        blaze_screen::TestOutcome::Fail { duration_ms, reason: failure_short_label(why) }
                    }
                    blaze_run::plan::Outcome::Cached(_) => blaze_screen::TestOutcome::Cached,
                    blaze_run::plan::Outcome::Ignored | blaze_run::plan::Outcome::Bench => {
                        blaze_screen::TestOutcome::Ignored
                    }
                };
                self.tui.test_finished(now_ms, suite_idx, name, outcome);
                changed = true;
            }
            self.seen_entries = entries.len();
        }

        let not_run = machine.not_run();
        if not_run.len() > self.seen_not_run {
            for row in &not_run[self.seen_not_run..] {
                let suite_idx = machine
                    .owner_of_test(row.test)
                    .and_then(|s| u8::try_from(s.0).ok())
                    .unwrap_or(0);
                let name = self.strip_suite_prefix(suite_idx, row.path);
                self.tui.test_finished(now_ms, suite_idx, name, blaze_screen::TestOutcome::NotRun { reason: row.why });
                changed = true;
            }
            self.seen_not_run = not_run.len();
        }

        let not_built_len = machine.not_built_len();
        if not_built_len > self.seen_not_built {
            for idx in self.seen_not_built..not_built_len {
                if let Some((test, path, group)) = machine.not_built_at(idx) {
                    let suite_idx = machine
                        .owner_of_test(test)
                        .and_then(|s| u8::try_from(s.0).ok())
                        .unwrap_or(0);
                    let name = self.strip_suite_prefix(suite_idx, path);
                    self.tui.test_finished(now_ms, suite_idx, name, blaze_screen::TestOutcome::NotRun { reason: group });
                    changed = true;
                }
            }
            self.seen_not_built = not_built_len;
        }

        if changed {
            self.watch.see(blaze_screen::Step::TestTui(self.tui.snapshot()));
        }
    }
}

fn failure_short_label(why: blaze_run::plan::Failure) -> &'static str {
    match why {
        blaze_run::plan::Failure::Panicked => "panicked",
        blaze_run::plan::Failure::DidNotPanic => "did not panic",
        blaze_run::plan::Failure::PanicTextMissing => "panic text mismatch",
        blaze_run::plan::Failure::Signal { number } => blaze_run::result::signal_name(number).unwrap_or("killed by signal"),
        blaze_run::plan::Failure::Refused => "sandbox refused",
        blaze_run::plan::Failure::TimedOut { .. } => "timed out",
        blaze_run::plan::Failure::NoReport { .. } => "exited without report",
    }
}

/// Continue driving an already-begun [`TestLoop`] whose initial `Effect::Look`s have been
/// resolved and whose pending `Effect::Run`s are in `out`.
#[expect(clippy::too_many_arguments, reason = "the driver's edge: each argument one seam of it")]
fn drive_pending<'a, 'r, 'm, 'z, Z: Zygotes, D: blaze_core::Driver>(
    machine: &mut TestLoop<'a, 'r>,
    mut out: Scratch<'a, Effect<'a>>,
    steps_left: usize,
    most: usize,
    runner: &mut Runner<'z, Z>,
    refuse: &mut dyn Refuse,
    cache: &mut crate::test_cache::TestCache<'a, 'm, D>,
    entered_sink: &RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>>,
    read_sink: &RefCell<Scratch<'a, (SuiteId, crate::test_cache::RecordedRead<'a>)>>,
    on_run: &mut dyn FnMut(u32, &mut crate::test_cache::TestCache<'a, 'm, D>) -> Result<(), DriveError>,
    print: &mut dyn FnMut(&[u8]) -> Result<(), DriveError>,
    mut tui: Option<&mut TestTuiBridge<'_, '_>>,
    alloc: Alloc<'a>,
) -> Result<Status, DriveError> {
    let mut effects: Scratch<'a, Effect<'a>> = with alloc = alloc { Scratch::new() };
    for _ in 0..steps_left {
        if runner.terminated()? {
            let by = runner.stopped_by();
            let stopped = runner.abort()?;
            return Err(DriveError::Interrupted { by, stopped });
        }
        core::mem::swap(&mut out, &mut effects);
        let mut done = None;
        for effect in effects.iter() {
            match effect {
                Effect::Open { suite } => return Err(DriveError::NoSuite { suite: *suite }),
                Effect::Moved { .. } => return Err(DriveError::NoHead { effect: "the moved asks" }),
                Effect::Look { suite, test, row } => {
                    let found = look_test_pass(machine, cache, *suite, *test, *row, print, alloc)?;
                    machine.step(Event::Looked { test: *test, found }, runner.zygotes().now(), &mut out)?;
                }
                Effect::Run { test, row, .. } => {
                    if runner.terminated()? {
                        let by = runner.stopped_by();
                        let stopped = runner.abort()?;
                        return Err(DriveError::Interrupted { by, stopped });
                    }
                    match refuse.refusal(*row).map_err(DriveError::One)? {
                        Some(why) => {
                            let mut line = with alloc = alloc { Scratch::new() };
                            writeln!(crate::test_loop::Text(&mut line, alloc), "blaze test: {why}").map_err(|_| DriveError::Print)?;
                            machine.row_detail(*row, line);
                            let now = runner.zygotes().now();
                            machine.step(Event::CannotRun { test: *test, why: CannotRun::EntryRefused }, now, &mut out)?;
                            if let Some(t) = tui.as_deref_mut() {
                                t.sync_finished(now, machine);
                            }
                        }
                        None => {
                            on_run(*row, cache)?;
                            runner.effect(effect)?;
                            if let Some(t) = tui.as_deref_mut() {
                                let path = machine.path_of_row(*row).unwrap_or("");
                                t.on_start(runner.zygotes().now(), *row, path);
                            }
                        }
                    }
                }
                Effect::Kill { .. } => runner.effect(effect)?,
                Effect::File { suite, test, address, slot, bytes, output } => {
                    if let Some(output) = output {
                        cache.put_pass_output(output.as_slice())?;
                    }
                    cache.file(*suite, *test, *address, *slot, bytes.as_slice())?;
                }
                Effect::Flaky { suite, finding } => cache.flaky(*suite, finding.flaky.test)?,
                Effect::WriteHead { suite, bytes } => cache.head(*suite, bytes.as_slice())?,
                Effect::WritePostings { suite, bytes } => cache.postings(*suite, bytes.as_slice())?,
                Effect::Print { text } => print(text.as_slice())?,
                Effect::Done { status } => done = Some(*status),
            }
        }
        effects.clear();
        if let Some(status) = done {
            runner.finish()?;
            return Ok(status);
        }
        if !out.is_empty() {
            continue;
        }
        if !runner.busy() {
            return Err(DriveError::Stalled);
        }
        let mut answers = CacheAnswers { cache, sink: entered_sink, read_sink };
        runner.step(machine, &mut answers, &mut out)?;
        if let Some(t) = tui.as_deref_mut() {
            t.sync_finished(runner.zygotes().now(), machine);
        }
        if runner.terminated()? {
            let by = runner.stopped_by();
            let stopped = runner.abort()?;
            return Err(DriveError::Interrupted { by, stopped });
        }
    }
    Err(DriveError::Steps { most })
}

fn look_test_pass<D: blaze_core::Driver>(
    machine: &TestLoop<'_, '_>,
    cache: &crate::test_cache::TestCache<'_, '_, D>,
    suite: SuiteId,
    test: TestId,
    row: u32,
    print: &mut dyn FnMut(&[u8]) -> Result<(), DriveError>,
    alloc: Alloc<'_>,
) -> Result<bool, DriveError> {
    let pass = cache.look_pass(suite, test)?;
    if let Some(digest) = pass.and_then(|pass| pass.output) {
        let Some(format) = machine.pass_output_format() else { return Ok(true) };
        let path = machine.path_of_row(row).ok_or_else(|| DriveError::One(OneError::NoRow { row }))?;
        let mut text = Covariant::new(cap::String::new(), alloc);
        blaze_run::report::passed_output(&mut text, format, path, cache.pass_output(digest)?).map_err(|_| DriveError::Print)?;
        print(text.as_bytes())?;
    }
    Ok(pass.is_some())
}

/// A test's output, grouped by stream so pipe polling cannot change a kept result's bytes.
pub(crate) struct Output<'o> {
    stdout: OutputStream<'o>,
    stderr: OutputStream<'o>,
}

struct OutputStream<'o> {
    tail: Covariant<'o, cap::Vec<u8>>,
    total: u64,
    hasher: Hasher,
}

impl<'o> OutputStream<'o> {
    fn new(alloc: Alloc<'o>) -> Self {
        Self { tail: Covariant::new(cap::Vec::new(), alloc), total: 0, hasher: Hasher::new(OUTPUT_DOMAIN) }
    }

    fn push(&mut self, bytes: &[u8]) {
        self.hasher.update(bytes);
        self.total += bytes.len().widen_to::<u64>();
        self.push_tail(bytes);
    }

    fn push_tail(&mut self, bytes: &[u8]) {
        let bytes = &bytes[bytes.len().saturating_sub(OUTPUT_CAP)..];
        let over = (self.tail.len() + bytes.len()).saturating_sub(OUTPUT_CAP);
        if over > 0 {
            let kept = self.tail.len() - over;
            self.tail.copy_within(over.., 0);
            self.tail.truncate(kept);
        }
        let owner = self.tail.get().1;
        with alloc = owner {
            self.tail.extend_from_slice(bytes);
        }
    }
}

impl<'o> Output<'o> {
    pub(crate) fn new(alloc: Alloc<'o>) -> Self {
        Self { stdout: OutputStream::new(alloc), stderr: OutputStream::new(alloc) }
    }

    pub(crate) fn push(&mut self, bytes: &[u8]) {
        self.stdout.push(bytes);
    }

    fn finish(mut self) -> FinishedOutput<'o> {
        let total = self.stdout.total + self.stderr.total;
        if self.stderr.total == 0 {
            return FinishedOutput { tail: self.stdout.tail, total, digest: self.stdout.hasher.finish().0 };
        }
        if self.stdout.total == 0 {
            return FinishedOutput { tail: self.stderr.tail, total, digest: self.stderr.hasher.finish().0 };
        }
        let digest = Hasher::new("blaze test output streams 1")
            .id(&self.stdout.hasher.finish())
            .id(&self.stderr.hasher.finish())
            .finish().0;
        self.stdout.push_tail(self.stderr.tail.as_slice());
        FinishedOutput { tail: self.stdout.tail, total, digest }
    }
}

struct FinishedOutput<'o> {
    tail: Covariant<'o, cap::Vec<u8>>,
    total: u64,
    digest: [u8; 32],
}

impl FinishedOutput<'_> {
    pub(crate) fn captured(&self) -> Captured<'_> {
        Captured { digest: self.digest, total: self.total, tail: self.tail.as_slice() }
    }
}

/// One test's run to its end: [`OneEach`]'s seam.
/// What one child's run produced: its exit, whether its pass is provably pure/kept, the
/// sorted list of walked Rust functions/statics it entered, and any sandbox-observed outside reads.
pub(crate) struct RunOutcome {
    pub how: How,
    pub keep: Result<(), NotKept>,
    pub keep_detail: Option<Covariant<'static, cap::String>>,
    pub panic_text: Covariant<'static, cap::String>,
    pub entered: Scratch<'static, FnName>,
    pub reads: Scratch<'static, ReadName>,
}

#[cfg(test)]
impl RunOutcome {
    fn untraced(how: How) -> Self {
        let heap = blaze_own::testing::heap().alloc();
        Self {
            how,
            keep: Err(NotKept::Untraced),
            keep_detail: None,
            panic_text: Covariant::new(cap::String::new(), heap),
            entered: with alloc = heap { Scratch::new() },
            reads: with alloc = heap { Scratch::new() },
        }
    }
}

pub(crate) trait RunOne {
    /// Runs row `row` in a process of its own, killed `budget` after its start: how it ended,
    /// its purity verdict, its entered functions, and its output into `output`.
    async fn run(&self, row: u32, budget: Nanos, output: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError>;

    /// Non-blocking pump for workspace binary launcher stubs (`CARGO_BIN_EXE_*`). Returns `Ok(true)`
    /// when any binary connection was accepted or made progress, or `Err(OneError)` on a host-side
    /// binary serving failure that stops the suite. A failure that is one test's
    /// ([`crate::test_bins::BinServeError::is_tests`]) is handed to `not_served` with the flat row
    /// of the test that spawned the binary, and the pump goes on.
    fn pump_bins(&self, _not_served: &mut dyn FnMut(u32, crate::test_bins::BinServeError)) -> Result<bool, OneError> {
        Ok(false)
    }

    /// Resolves a `(suite, row)` pair carried by a workspace binary connection back to the
    /// runner's flat row index so binary-serving failures are attributed to the spawning test.
    fn flat_of(&self, _suite: u32, _row: u32) -> Option<u32> {
        None
    }
}

/// Command-level cancellation view shared across the test pool (`CancelToken` from the ONE
/// `CommandInterrupt` installed at `main.rs` entry — never `Held::hold()`, which set `SIGINT`
/// to `SIG_IGN` and caused `blaze test` to ignore Ctrl-C!).
pub(crate) struct Signals {
    cancel: Cell<CancelToken>,
    stopped_by: Cell<Option<By>>,
    /// Only one child may block per sweep, for at most one drain interval in total.
    wait: Cell<Duration>,
    /// What the child being polled last began ([`Doing`]): set by its run, read by
    /// [`OneEach`] after each poll, so a turn that held the command thread is named by it.
    doing: Cell<Doing>,
    /// Exact host-work nanoseconds recorded inside the polled turn (e.g. `needs.serve` inside
    /// `Doing::Serving`, excluding any `recv_message` wait before the frame arrived). `None`
    /// means the turn's whole elapsed time is used whenever [`Doing::holds_command_thread`].
    host_nanos: Cell<Option<u64>>,
    /// The polled child's time parked waiting for its code so far (D194): set from its
    /// [`Running`] before its poll, raised by its run while parked, kept back after; nanoseconds.
    parked: Cell<u64>,
    /// Whether the polled child is currently parked waiting for a code worker (D194), so
    /// [`OneEach`] knows whether a sibling's stall is already covered by its open code wait.
    parked_now: Cell<bool>,
    /// Whether the polled child has started its sandboxed process (`started_at` recorded).
    started: Cell<bool>,
    /// Cumulative host command-thread stall time (nanoseconds) accumulated for the polled child
    /// after its process started: passed in by [`OneEach`] before each poll so `run_captured`
    /// extends its own `until` deadline by the same amount the runner credits.
    stalled: Cell<u64>,
    /// Set by any child turn that observed socket/pipe I/O, started a child, or handled a reply,
    /// so [`OneEach::wait`] immediately does another non-blocking sweep instead of sleeping.
    progress: Cell<bool>,
}

impl Default for Signals {
    fn default() -> Self {
        Signals {
            cancel: Cell::new(CancelToken::NONE),
            stopped_by: Cell::new(None),
            wait: Cell::new(Duration::ZERO),
            doing: Cell::new(Doing::Idle),
            host_nanos: Cell::new(None),
            parked: Cell::new(0),
            parked_now: Cell::new(false),
            started: Cell::new(false),
            stalled: Cell::new(0),
            progress: Cell::new(false),
        }
    }
}

/// What one child's run was doing on the command thread. Every child is served by that one
/// thread (its code made at its first calls, its pipes read), so while one turn runs no other
/// child is answered and the runner's watch (test_run.rs `watch`) is not stepped: a turn longer
/// than another run's allowance makes that run's zygote "silent". This names the turn.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) enum Doing {
    #[default]
    Idle,
    /// Making the code of its roots before its process starts (run_parent.rs `ahead_of`): NOT
    /// in the child's own allowance (counted from its start), but in the runner's (from the ask).
    Roots,
    /// Starting its sandboxed process.
    Starting,
    /// Answering a request of its process: a first call's code found or made (run_parent.rs
    /// `Lazy::publication`).
    Serving,
    /// Reading its pipes and its deadline.
    Relaying,
}

impl Doing {
    /// Whether this phase performs host-side work (building roots, launching the sandbox, or
    /// compiling/publishing code) that holds the single command thread rather than waiting on
    /// running test code.
    const fn holds_command_thread(self) -> bool {
        matches!(self, Doing::Roots | Doing::Starting | Doing::Serving)
    }
}

impl fmt::Display for Doing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Doing::Idle => "nothing named",
            Doing::Roots => "making the code of its roots before its process started (run_parent.rs `ahead_of`)",
            Doing::Starting => "starting its sandboxed process",
            Doing::Serving => "making the code its process asked for at a first call (run_parent.rs `Lazy::publication`)",
            Doing::Relaying => "reading its pipes",
        })
    }
}

/// The longest single poll of one child: the command thread's turn, which no other child's
/// answer and no runner's watch could interrupt.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Turn {
    /// The runner's (flat) row.
    pub row: u32,
    pub nanos: u64,
    pub doing: Doing,
}

impl Signals {
    /// The child being polled began `doing`. A poll holds at most one making of code (the
    /// first holds `ahead_of`, a later one at most one served request), so that one is kept
    /// over the light steps around it: it is what a long turn spent its time on.
    fn begin(&self, doing: Doing) {
        let heavy = |d: Doing| matches!(d, Doing::Roots | Doing::Serving);
        if heavy(doing) || !heavy(self.doing.get()) {
            self.doing.set(doing);
        }
    }

    fn add_host_nanos(&self, elapsed: Duration) {
        let add = u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX);
        let cur = self.host_nanos.get().unwrap_or(0);
        self.host_nanos.set(Some(cur.saturating_add(add)));
    }

    fn is_terminated(&self) -> bool {
        if self.stopped_by.get().is_some() {
            return true;
        }
        if let Some(by) = self.cancel.get().reason() {
            self.stopped_by.set(Some(by));
            return true;
        }
        false
    }

    fn stopped_by(&self) -> Option<By> {
        if self.stopped_by.get().is_none() {
            self.stopped_by.set(self.cancel.get().reason());
        }
        self.stopped_by.get()
    }

    /// Checks whether a stop signal (`SIGINT`/`SIGTERM`) was observed on the unified
    /// [`CancelToken`] (or latched in a test).
    fn poll_terminated(&self, _now: Duration) -> bool {
        self.is_terminated()
    }

    /// Binds this pool to the process's unified [`bstd::procs::CommandInterrupt`] token.
    fn arm(&self) {
        self.cancel.set(CancelToken::active());
    }

    #[cfg(test)]
    fn set_terminated_for_test(&self) {
        self.stopped_by.set(Some(By::Interrupt));
    }

    #[cfg(test)]
    fn arm_token_for_test(&self, token: CancelToken) {
        self.cancel.set(token);
    }

    fn terminate(&self, now: Duration) -> bool {
        self.poll_terminated(now)
    }
}

/// Every pending future is polled once each sweep. Suspension happens only at an explicit
/// turn boundary, after the child has had a chance to drain, answer and check its deadline.
async fn next_turn() {
    let mut yielded = false;
    poll_fn(|cx| match core::mem::replace(&mut yielded, true) {
        false => {
            cx.waker().wake_by_ref();
            Poll::Pending
        }
        true => Poll::Ready(()),
    }).await
}

/// What [`OneEach`] heard, kept until the runner reads it.
enum Item {
    Ready,
    Ended { row: u32, test: TestId, micros: u64, how: How, keep: Result<(), NotKept>, keep_detail: Option<Covariant<'static, cap::String>>, text: Covariant<'static, cap::String>, entered: Scratch<'static, FnName>, reads: Scratch<'static, ReadName>, output: FinishedOutput<'static> },
    CannotBuild { row: u32, test: TestId, why: InstanceRefusal },
    /// A workspace binary the test started could not be served; the test's process is stopped.
    NotServed { row: u32, test: TestId, why: crate::test_bins::BinServeError },
    Closed,
    Exited(ZygoteExit),
}

struct Running<'a> {
    row: u32,
    test: TestId,
    began: Nanos,
    /// Whether the child's process has started (`Signals::started`).
    started: bool,
    /// Time elapsed before the child's process started (queued behind sibling turns, `Doing::Roots`,
    /// `Doing::Starting`). Aligns `Runner`'s `answer_due` (from `asked`) with `run_captured`'s
    /// allowance (from `started_at`).
    pre_start: Nanos,
    /// How long its run was parked waiting for its code so far, as its last poll said
    /// ([`Signals::parked`]) plus any unpolled sibling stall while `parked_now` is true.
    parked: Nanos,
    /// Whether the child was parked waiting for a code worker at the end of its last poll.
    parked_now: bool,
    /// Command-thread host stall time accumulated after the child started: its own
    /// `Doing::Serving` turns plus siblings' host turns while not parked on a code worker.
    stalled: Nanos,
    child: Pin<std::boxed::Box<dyn Future<Output = Result<(RunOutcome, Output<'static>), OneError>> + 'a>>,
}

/// One pinned parent per sandbox process. The command thread owns the front end, the lazy
/// resolvers and the store; children execute in parallel while that thread services them.
pub(crate) struct OneEach<'b, R: RunOne, C: Fn() -> Nanos> {
    runs: &'b R,
    signals: &'b Signals,
    now: C,
    alloc: Alloc<'b>,
    heap: Alloc<'static>,
    suite: SuiteId,
    width: usize,
    running: std::vec::Vec<Running<'b>>,
    pending: Scratch<'b, Item>,
    batch: Scratch<'b, Item>,
    /// The error that stopped a run in blaze, and the tests record row it was of: printed by
    /// [`run_suites`] as one line naming the test, before the command's own error line.
    pub failed: Option<(u32, OneError)>,
    /// An unattached host-side failure (e.g. a pre-handshake workspace binary server error)
    /// that does not belong to any single test row.
    pub failed_unowned: Option<OneError>,
    /// One pump's failures that are one test's each (flat row, cause), turned into that test's
    /// NOT RUN by [`OneEach::bin_not_run`] before anything else of the wait.
    not_served: Scratch<'b, (u32, crate::test_bins::BinServeError)>,
    /// The longest turn any child's poll took ([`Turn`]): printed by [`run_suites`] when the
    /// runner stops, so a zygote "silent" past an allowance says what held the thread.
    pub longest: Option<Turn>,
}

impl<'b, R: RunOne, C: Fn() -> Nanos> OneEach<'b, R, C> {
    pub(crate) fn new(runs: &'b R, signals: &'b Signals, now: C, alloc: Alloc<'b>, heap: Alloc<'static>) -> Result<OneEach<'b, R, C>, DriveError> {
        // Pinning needs proof that this handle's blocks cannot be reset. Validate the
        // caller's heap once, with a zero-sized vector, and retain its typed allocator.
        let proof = Vec::<(), _>::new_in(heap).into_global().map_err(|_| DriveError::ChildHeap)?;
        let running = std::vec::Vec::new_in(*proof.allocator());
        Ok(OneEach {
            runs, signals, now, alloc, heap, suite: SuiteId(0), width: 0,
            pending: with alloc = alloc { Scratch::new() }, batch: with alloc = alloc { Scratch::new() }, running, failed: None, failed_unowned: None, longest: None,
            not_served: with alloc = alloc { Scratch::new() },
        })
    }

    /// Row `row` spawned a workspace binary blaze could not serve (`why`): that test's NOT RUN,
    /// never its pass, its failure or the suite's stop (rule 20). A test still running is stopped
    /// (dropping its run kills and reaps its process); an end of it heard but not yet handed on
    /// is replaced, as that end came of a binary that was not served. An outcome already handed
    /// on cannot be taken back: the command stops naming the test (rule 3), never keeps it.
    fn bin_not_run(&mut self, row: u32, why: crate::test_bins::BinServeError) -> Result<(), RunError> {
        if let Some(at) = self.running.iter().position(|running| running.row == row) {
            let Running { test, .. } = self.running.swap_remove(at);
            with alloc = self.alloc { self.batch.push(Item::NotServed { row, test, why }); }
            return Ok(());
        }
        let ended = |item: &Item| matches!(item, Item::Ended { row: of, .. } if *of == row);
        let heard = match (self.batch.iter().position(ended), self.pending.iter().position(ended)) {
            (Some(at), _) => self.batch.get_mut(at),
            (None, Some(at)) => self.pending.get_mut(at),
            (None, None) => None,
        };
        if let Some(item) = heard {
            if let Item::Ended { test, .. } = item {
                let test = *test;
                *item = Item::NotServed { row, test, why };
                return Ok(());
            }
        }
        self.keep_stop(Some(row), OneError::BinServe(why));
        Err(RunError::Seam { call: "serving a workspace binary to a test whose outcome was already given", errno: 0, suite: Some(self.suite) })
    }

    /// The binary pump failed with `error` ([`RunOne::pump_bins`]): kept as the stop's cause, the
    /// row of the test that spawned the binary its row when it names one of this run.
    fn pump_failed(&mut self, error: OneError) {
        let owner_row = if let OneError::BinServe(err) = &error {
            err.owner.and_then(|(suite, row)| self.runs.flat_of(suite, row))
        } else {
            None
        };
        self.keep_stop(owner_row, error);
    }

    /// Keeps `error`, of the runner's row `row` (`None`: no row's), as the cause the pool stopped
    /// on ([`OneEach::failed`], [`OneEach::failed_unowned`]): the first one kept, as it is the one
    /// [`run_dirty`] says. A later one (the pool asked on after it stopped) is ignored by name
    /// ([`Ignore::SecondStop`]), never written over the first.
    fn keep_stop(&mut self, row: Option<u32>, error: OneError) {
        match row {
            Some(row) => {
                if self.failed.is_none() {
                    self.failed = Some((row, error));
                } else {
                    bstd::error::ignored(error, Ignore::SecondStop);
                }
            }
            None => {
                if self.failed_unowned.is_none() {
                    self.failed_unowned = Some(error);
                } else {
                    bstd::error::ignored(error, Ignore::SecondStop);
                }
            }
        }
    }

    fn sweep(&mut self, context: &mut Context<'_>) -> Result<(), RunError> {
        let mut at = 0;
        while let Some(current) = self.running.get_mut(at) {
            self.signals.doing.set(Doing::Idle);
            self.signals.host_nanos.set(None);
            self.signals.parked.set(current.parked.0);
            self.signals.parked_now.set(current.parked_now);
            self.signals.started.set(current.started);
            self.signals.stalled.set(current.stalled.0);
            let turn = (self.now)();
            let polled = current.child.as_mut().poll(context);
            let after = (self.now)();
            let nanos = after.0.saturating_sub(turn.0);
            let doing = self.signals.doing.get();
            let stall = if doing.holds_command_thread() {
                self.signals.host_nanos.get().map_or(nanos, |reported| reported.min(nanos))
            } else {
                0
            };
            let was_started = current.started;
            let was_parked = current.parked_now;
            let is_started = self.signals.started.get();
            let is_parked = self.signals.parked_now.get();
            current.started = is_started;
            if !was_started && is_started {
                // Align `Runner`'s `answer_due` (counted from `asked`) with `run_captured`'s
                // `until` (counted from `started_at`) without double-crediting `stalled`.
                let pre = Nanos(after.0.saturating_sub(current.began.0));
                current.pre_start = current.pre_start.max(pre);
            } else if stall > 0 {
                if !was_started {
                    current.pre_start = Nanos(current.pre_start.0.saturating_add(stall));
                } else if !(was_parked && is_parked) {
                    // When `current` remained parked for the entire turn, its own `open_park`
                    // already covers this turn's wall time; skip `current.stalled` to avoid
                    // double-counting while still crediting all sibling children below.
                    current.stalled = Nanos(current.stalled.0.saturating_add(stall));
                }
            }
            current.parked_now = is_parked;
            current.parked = current.parked.max(Nanos(self.signals.parked.get()));
            let row = current.row;
            if self.longest.map_or(true, |longest| nanos > longest.nanos) {
                self.longest = Some(Turn { row, nanos, doing });
            }
            if stall > 0 {
                // While `at` held the single command thread doing host work (building roots,
                // starting its sandbox, or compiling/publishing code), no sibling could be polled,
                // reaped, or served. Credit every sibling so neither its own deadline nor
                // `Runner::watch` charges it for command-thread stall time.
                for (index, sibling) in self.running.iter_mut().enumerate() {
                    if index == at {
                        continue;
                    }
                    if !sibling.started {
                        sibling.pre_start = Nanos(sibling.pre_start.0.saturating_add(stall));
                    } else if sibling.parked_now {
                        sibling.parked = Nanos(sibling.parked.0.saturating_add(stall));
                    } else {
                        sibling.stalled = Nanos(sibling.stalled.0.saturating_add(stall));
                    }
                }
            }
            let Poll::Ready(result) = polled else { at += 1; continue };
            let Running { row, test, began, .. } = self.running.swap_remove(at);
            let item = match result {
                Ok((outcome, output)) => Item::Ended {
                    row,
                    test,
                    micros: after.0.saturating_sub(began.0) / 1_000,
                    how: outcome.how,
                    keep: outcome.keep,
                    keep_detail: outcome.keep_detail,
                    text: outcome.panic_text,
                    entered: outcome.entered,
                    reads: outcome.reads,
                    output: output.finish(),
                },
                Err(OneError::CannotBuild(why)) => Item::CannotBuild { row, test, why },
                Err(OneError::BinServe(why)) if why.is_tests() => Item::NotServed { row, test, why },
                Err(error) => {
                    self.keep_stop(Some(row), error);
                    return Err(RunError::Seam { call: "serving a test process", errno: 0, suite: Some(self.suite) });
                }
            };
            with alloc = self.alloc { self.batch.push(item); }
        }
        Ok(())
    }
}

impl<R: RunOne, C: Fn() -> Nanos> Zygotes for OneEach<'_, R, C> {
    fn start(&mut self, suite: SuiteId, width: u32) -> Result<Start, RunError> {
        self.suite = suite;
        self.width = bstd::int::idx(width);
        with alloc = self.alloc { self.pending.push(Item::Ready); }
        Ok(Start::Running)
    }

    fn ask(&mut self, row: u32, test: TestId, budget: Nanos) -> Result<(), RunError> {
        if self.running.len() >= self.width {
            return Err(RunError::Seam { call: "asking for a child beyond the selected worker count", errno: 0, suite: Some(self.suite) });
        }
        let (runs, signals, heap) = (self.runs, self.signals, self.heap);
        let began = (self.now)();
        let child = std::boxed::Box::pin_in(async move {
            let mut output = Output::new(heap);
            let how = runs.run(row, budget, &mut output, signals).await?;
            Ok((how, output))
        }, *self.running.allocator());
        self.running.push(Running {
            row,
            test,
            began,
            started: false,
            pre_start: Nanos(0),
            parked: Nanos(0),
            parked_now: false,
            stalled: Nanos(0),
            child,
        });
        Ok(())
    }

    fn end(&mut self) -> Result<(), RunError> {
        with alloc = self.alloc {
            self.pending.push(Item::Closed);
            self.pending.push(Item::Exited(ZygoteExit::Exited { code: 0 }));
        }
        Ok(())
    }

    fn kill(&mut self) -> Result<(), RunError> {
        // Dropping a live Run kills and reaps its process.
        self.running.clear();
        Ok(())
    }

    fn wait(&mut self, until: Nanos) -> Result<(), RunError> {
        if !self.pending.is_empty() {
            if self.batch.is_empty() {
                core::mem::swap(&mut self.pending, &mut self.batch);
            } else {
                self.pending.reverse();
                while let Some(item) = self.pending.pop() {
                    with alloc = self.alloc { self.batch.push(item); }
                }
            }
        }
        if self.batch.is_empty() && self.running.is_empty() {
            // HybridJitZygotes polls for OS events before returning a local result.
            // After Ready, a pure JIT batch can have no OS children at all.
            if until <= (self.now)() {
                return Ok(());
            }
            return Err(RunError::Seam { call: "waiting on an empty test pool", errno: 0, suite: Some(self.suite) });
        }
        // The sweep below drives progress directly. Share one inert waker across all waits.
        struct SweepWake;
        impl std::task::Wake for SweepWake {
            fn wake(self: std::sync::Arc<Self>) {}
            fn wake_by_ref(self: &std::sync::Arc<Self>) {}
        }
        static WAKER: std::sync::OnceLock<Waker> = std::sync::OnceLock::new();
        let waker = WAKER.get_or_init(|| Waker::from(std::sync::Arc::new(SweepWake)));
        let mut context = Context::from_waker(waker);
        let mut interval = Duration::ZERO;
        let mut swept = false;
        let mut crossed_until = false;
        while self.batch.is_empty() && (!swept || (self.now)() < until) {
            if self.terminated()? {
                break;
            }
            let before_sweep = (self.now)();
            let left = Duration::from_nanos(until.0.saturating_sub(before_sweep.0));
            self.signals.wait.set(interval.min(left));
            self.signals.progress.set(false);
            let bin_before = (self.now)();
            let runs = self.runs;
            let not_served = &mut self.not_served;
            let alloc = self.alloc;
            let pumped = runs.pump_bins(&mut |row, why| with alloc = alloc { not_served.push((row, why)); });
            // Each test a binary was not served to gets its own NOT RUN first; the others go on.
            let mut refused = core::mem::replace(&mut self.not_served, with alloc = alloc { Scratch::new() });
            refused.reverse();
            while let Some((row, why)) = refused.pop() {
                if let Err(stop) = self.bin_not_run(row, why) {
                    // The pump's own failure, when it failed too, is kept after the first cause
                    // (a `?` here dropped it).
                    if let Err(error) = pumped {
                        self.pump_failed(error);
                    }
                    return Err(stop);
                }
            }
            self.not_served = refused;
            let bin_progress = match pumped {
                Ok(prog) => prog,
                Err(error) => {
                    self.pump_failed(error);
                    return Err(RunError::Seam {
                        call: "serving workspace binary stub",
                        errno: 0,
                        suite: Some(self.suite),
                    });
                }
            };
            let bin_nanos = (self.now)().0.saturating_sub(bin_before.0);
            if bin_progress {
                self.signals.progress.set(true);
                self.signals.wait.set(Duration::ZERO);
            }
            if bin_nanos > 0 {
                for running in self.running.iter_mut() {
                    if !running.started {
                        running.pre_start = Nanos(running.pre_start.0.saturating_add(bin_nanos));
                    } else if running.parked_now {
                        running.parked = Nanos(running.parked.0.saturating_add(bin_nanos));
                    } else {
                        running.stalled = Nanos(running.stalled.0.saturating_add(bin_nanos));
                    }
                }
            }
            self.sweep(&mut context)?;
            swept = true;
            if self.terminated()? {
                break;
            }
            crossed_until = before_sweep < until && (self.now)() >= until;
            interval = if self.signals.progress.get() {
                Duration::ZERO
            } else {
                Duration::from_millis(1).min(DRAIN_EVERY)
            };
        }
        // If `until` was crossed mid-sweep, give every remaining child one non-blocking poll so
        // earlier-indexed children can report ready exits, enforce their own timeout, or refresh
        // their parked credit before `Runner::watch` checks for silence.
        if crossed_until && !self.running.is_empty() && !self.terminated()? {
            self.signals.wait.set(Duration::ZERO);
            self.sweep(&mut context)?;
        }
        Ok(())
    }

    fn heard_len(&self) -> usize {
        self.batch.len()
    }

    fn heard(&self, at: usize) -> Option<Heard<'_>> {
        Some(match self.batch.get(at)? {
            Item::Ready => Heard::Ready,
            Item::Ended { row, test, micros, how, keep, keep_detail, text, entered, reads, output } => Heard::Ended(ChildEnd {
                row: *row,
                test: *test,
                micros: *micros,
                how: *how,
                keep: match *keep {
                    Ok(()) if entered.is_empty() => Err(NotKept::Untraced),
                    Ok(()) => Ok(()),
                    Err(why) => Err(why),
                },
                not_kept_detail: keep_detail.as_ref().map(|detail| detail.as_str()),
                text: text.as_str(),
                entered: entered.as_slice(),
                reads: reads.as_slice(),
                output: output.captured(),
            }),
            Item::CannotBuild { row, test, why } => Heard::NotRun { row: *row, test: *test, why: NotRunCause::Code(why) },
            Item::NotServed { row, test, why } => Heard::NotRun { row: *row, test: *test, why: NotRunCause::Bin(why) },
            Item::Closed => Heard::Closed,
            Item::Exited(status) => Heard::Exited(*status),
        })
    }

    fn clear(&mut self) {
        self.batch.clear();
    }

    fn now(&self) -> Nanos {
        (self.now)()
    }

    fn parked(&self, row: u32) -> Nanos {
        self.running.iter().find(|running| running.row == row).map_or(Nanos(0), |running| {
            Nanos(running.pre_start.0.saturating_add(running.parked.0).saturating_add(running.stalled.0))
        })
    }

    fn terminated(&mut self) -> Result<bool, RunError> {
        Ok(self.signals.poll_terminated(Duration::from_nanos((self.now)().0)))
    }

    fn stopped_by(&self) -> Option<By> {
        self.signals.stopped_by()
    }
}

fn test_row<'m>(tests: TestRows<'m>, row: u32) -> Result<blaze_scope::tests_record::TestRow<'m>, OneError> {
    tests.row(bstd::int::idx(row)).map_err(OneError::Record)?.ok_or_else(|| OneError::NoRow { row })
}

/// The last segment `blaze_sim::kind_test!` gives a process test's path (blaze-sim kind.rs
/// `Kind::Process.leaf()`, the one home; `the_process_leaf_is_blaze_sims` pins this copy to it,
/// since blaze-sim is a dev-dependency of this crate only).
#[cfg(any(target_os = "macos", test))]
const PROCESS_LEAF: &str = "kind_process";

/// Whether row `row` is a process test (blaze-sim kind.rs `Kind::Process`: "a real child
/// process, a real disk"), which starts and confines its own children. On macOS it runs
/// outside the runner's seatbelt, since a process under a seatbelt cannot apply another
/// (`sandbox-exec: sandbox_apply: Operation not permitted`, exit 71), and its pass is not kept
/// (`NotKept::Unsandboxed`, test.md "Not kept, refused, own": "Not sandboxed"). Decided from
/// the declared kind before the start, never after a refusal (rule 3). Linux: Landlock and
/// namespaces nest, so a process test there stays under the runner's sandbox.
#[cfg(target_os = "macos")]
fn confines_itself(tests: &TestRows<'_>, row: u32) -> Result<bool, OneError> {
    let found = tests.row(bstd::int::idx(row)).map_err(OneError::Record)?;
    let found = found.ok_or_else(|| OneError::NoRow { row })?;
    Ok(found.path.rsplit("::").next() == Some(PROCESS_LEAF))
}

#[cfg(test)]
mod process_kind_tests {
    use super::PROCESS_LEAF;

    /// The copy is the kind's own leaf; a renamed kind fails here, not as tests that refuse
    /// their own sandbox under the runner's.
    #[test]
    fn the_process_leaf_is_blaze_sims() {
        assert_eq!(PROCESS_LEAF, blaze_sim::Kind::Process.leaf());
        assert_eq!(blaze_sim::Kind::of_test("procs::hermetic::process_tests::seatbelt_x::kind_process"), Some(blaze_sim::Kind::Process));
    }
}

#[cfg(test)]
mod pool_tests {
    use super::{
        Address, Alloc, Answers, AtAddress, Cell, Covariant, Doing, Duration, Effect, Event, FnName, Head,
        Heard, How, ItemKey, LoopConfig, MAX_CODE_WORKERS, Nanos, OneEach, OneError, Output, Postings,
        ReadDigest, ReadName, RunError, RunOne, RunOutcome, Runner, Said, Scratch, Signals, Status,
        SuiteEdges, SuiteId, SuiteWave, TestHost, TestId, TestLoop, Zygotes, cap, desired_code_workers,
        next_turn, run_parent,
    };

    #[test]
    fn one_filtered_test_can_use_all_code_workers() {
        // Test width is deliberately not an input, including --test-threads=1.
        assert_eq!(desired_code_workers(true, 12, 1, 0), 12);
        assert_eq!(desired_code_workers(true, u32::MAX, 1, 0), MAX_CODE_WORKERS);
        assert_eq!(desired_code_workers(true, 12, 0, 1), 12);
        assert_eq!(desired_code_workers(true, 12, 0, 0), 0);
        assert_eq!(desired_code_workers(false, 12, 1, 1), 0);
    }

    #[test]
    fn suite_prefetch_one_demand_advances_through_cached_and_compiled_edges() {
        use crate::code_pool::Locality;
        use crate::run_fault::Named;
        use run_parent::{COLD_PREFETCH_FANOUT, COLD_SPEC_MAX_DEPTH, MAX_CACHED_PASSTHROUGH_STEPS};

        let alloc = blaze_own::testing::heap().alloc();
        let mut wave = SuiteWave::new(1, alloc);
        let mut steps = MAX_CACHED_PASSTHROUGH_STEPS;
        let chain = |parent: [u8; 32]| with alloc = alloc {
            let mut edges = SuiteEdges::new();
            let next = parent[0] + 1;
            for (id, path) in [(99, "core::panicking::panic_fmt"), (next, "suite::hot")] {
                let item = ItemKey(u128::from(id));
                if !Locality::cold(item, None, || Named::Path(path.into())) {
                    edges.push((usize::from(id), [id; 32], item));
                }
            }
            edges
        };
        wave.on_demanded_ready([0; 32]);
        for depth in 1..=COLD_SPEC_MAX_DEPTH {
            let (_, child) = wave.next(&mut steps, chain).expect("live edge");
            assert_eq!(child, [depth; 32]);
            assert!(!wave.frontier.try_enqueue_speculative([100; 32], depth), "one slot");
            // Both cache hits and completed worker jobs release the same wave permit.
            wave.frontier.finish_speculative(child, true);
        }
        assert!(wave.next(&mut steps, chain).is_none());
        wave.on_demanded_ready([COLD_SPEC_MAX_DEPTH; 32]);
        let (_, promoted) = wave.next(&mut steps, chain).expect("demand reopens the horizon");
        wave.frontier.finish_speculative(promoted, true);
        let wide = |_: [u8; 32]| with alloc = alloc {
            let mut edges = SuiteEdges::new();
            for row in 0..=COLD_PREFETCH_FANOUT {
                let id = u8::try_from(row + 10).expect("small fanout");
                edges.push((row, [id; 32], ItemKey(u128::from(id))));
            }
            edges
        };
        for expected in 0..COLD_PREFETCH_FANOUT {
            let (row, symbol) = wave.next(&mut steps, wide).expect("paused siblings");
            assert_eq!(row, expected);
            wave.frontier.finish_speculative(symbol, false);
        }
        assert!(wave.next(&mut steps, wide).is_none(), "deep parent fanout is bounded");
    }

    struct Children {
        started: Cell<u32>,
        live: Cell<u32>,
        peak: Cell<u32>,
    }

    impl RunOne for Children {
        async fn run(&self, row: u32, _: Nanos, output: &mut Output<'_>, _: &Signals) -> Result<RunOutcome, OneError> {
            self.started.set(self.started.get() + 1);
            self.live.set(self.live.get() + 1);
            self.peak.set(self.peak.get().max(self.live.get()));
            output.push(&row.to_le_bytes());
            next_turn().await;
            self.live.set(self.live.get() - 1);
            Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
        }
    }

    #[test]
    fn second_jit_batch_completes_without_an_os_child() {
        use crate::jit_test_runner::{HybridJitZygotes, IsolationRoute, RowSfiProbe, TestExecOutcome};

        struct Local;
        impl RowSfiProbe for Local {
            fn classify_row(&self, _: u32) -> IsolationRoute {
                IsolationRoute::InProcessJitSfi
            }

            fn run_in_process_row<'a>(&self, _: u32, _: Nanos, _: Alloc<'a>) -> Option<TestExecOutcome<'a>> {
                Some(TestExecOutcome::Returned)
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let children = Children { started: Cell::new(0), live: Cell::new(0), peak: Cell::new(0) };
        let inner = OneEach::new(&children, &signals, || Nanos(1), heap, heap).expect("process heap");
        let mut pool = HybridJitZygotes::new(inner, &Local, 1, heap);
        pool.start(SuiteId(0), 1).expect("start");
        for (row, test) in [(0, TestId([1; 32])), (1, TestId([2; 32]))] {
            pool.ask(row, test, Nanos(100)).expect("ask");
            pool.wait(Nanos(100)).expect("local completion");
            if row == 0 {
                assert!(matches!(pool.heard(0), Some(Heard::Ready)));
            }
            let at = if row == 0 { 1 } else { 0 };
            assert!(matches!(pool.heard(at), Some(Heard::Ended(end)) if end.row == row && end.test == test));
            pool.clear();
        }
        assert_eq!(children.started.get(), 0);
        let error = bstd::test::expect_err(pool.wait(Nanos(100)));
        assert!(matches!(&error, RunError::Seam { .. }), "unexpected error waiting on an empty pool: {error:?}");
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
    }

    /// Each child's first turn occurs before any child's second. A serial adapter, an
    /// over-width adapter or sharing the most recent child's output breaks this oracle.
    #[test]
    fn overlapping_children_keep_their_own_capture() {
        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let children = Children { started: Cell::new(0), live: Cell::new(0), peak: Cell::new(0) };
        let tick = Cell::new(0);
        let clock = || {
            tick.set(tick.get() + 1);
            Nanos(tick.get())
        };
        let mut pool = OneEach::new(&children, &signals, clock, heap, heap).expect("the process heap");
        pool.start(SuiteId(4), 2).expect("two slots");
        pool.ask(3, TestId([3; 32]), Nanos(100)).expect("first");
        pool.ask(7, TestId([7; 32]), Nanos(100)).expect("second");
        match pool.ask(9, TestId([9; 32]), Nanos(100)) {
            Err(RunError::Seam { .. }) => {}
            other => panic!("a third child asked of two slots was not refused by the seam: {other:?}"),
        }
        pool.wait(Nanos(100)).expect("ready");
        assert!(matches!(pool.heard(0), Some(Heard::Ready)));
        pool.clear();
        pool.wait(Nanos(100)).expect("both children end");
        assert_eq!((children.started.get(), children.peak.get(), children.live.get()), (2, 2, 0));
        assert_eq!(pool.heard_len(), 2);
        for at in 0..2 {
            let Some(Heard::Ended(end)) = pool.heard(at) else { panic!("a child's result") };
            assert_eq!(end.output.tail, &end.row.to_le_bytes());
            assert_eq!(end.test, TestId([u8::try_from(end.row).expect("fixture index"); 32]));
        }
    }

    #[test]
    fn bin_serve_failure_attributed_to_owner_or_unowned() {
        struct BinFail {
            owner: Option<(u32, u32)>,
            pumped: Cell<bool>,
        }

        impl RunOne for BinFail {
            async fn run(&self, _: u32, _: Nanos, _: &mut Output<'_>, _: &Signals) -> Result<RunOutcome, OneError> {
                next_turn().await;
                Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
            }

            fn pump_bins(&self, _: &mut dyn FnMut(u32, crate::test_bins::BinServeError)) -> Result<bool, OneError> {
                if self.pumped.replace(true) {
                    return Ok(false);
                }
                let heap = blaze_own::testing::heap().alloc();
                Err(OneError::BinServe(crate::test_bins::BinServeError {
                    owner: self.owner,
                    package: with alloc = heap { Covariant::new(cap::String::from_str("binapp"), heap) },
                    bin: with alloc = heap { Covariant::new(cap::String::from_str("helper"), heap) },
                    why: crate::test_bins::BinServeWhy::Protocol("injected failure"),
                }))
            }

            fn flat_of(&self, suite: u32, row: u32) -> Option<u32> {
                (suite == 2 && row == 5).then_some(7)
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let clock = || Nanos(1);

        // Owned failure while rows 3 and 7 are running: must blame row 7, NOT `running.first()` (row 3).
        let owned = BinFail { owner: Some((2, 5)), pumped: Cell::new(false) };
        let mut pool = OneEach::new(&owned, &signals, clock, heap, heap).expect("heap");
        pool.start(SuiteId(0), 2).expect("start");
        pool.ask(3, TestId([3; 32]), Nanos(100)).expect("row 3");
        pool.ask(7, TestId([7; 32]), Nanos(100)).expect("row 7");
        pool.wait(Nanos(100)).expect("ready");
        pool.clear();
        match pool.wait(Nanos(100)) {
            Err(RunError::Seam { call: "serving workspace binary stub", .. }) => {}
            other => panic!("an owned pump failure did not stop the wait at the binary stub: {other:?}"),
        }
        assert!(matches!(pool.failed, Some((7, OneError::BinServe(_)))));
        assert!(pool.failed_unowned.is_none());

        // Pre-handshake / unowned failure (`owner: None`): must go to `failed_unowned`, NOT blame row 3.
        let unowned = BinFail { owner: None, pumped: Cell::new(false) };
        let mut pool = OneEach::new(&unowned, &signals, clock, heap, heap).expect("heap");
        pool.start(SuiteId(0), 2).expect("start");
        pool.ask(3, TestId([3; 32]), Nanos(100)).expect("row 3");
        pool.wait(Nanos(100)).expect("ready");
        pool.clear();
        match pool.wait(Nanos(100)) {
            Err(RunError::Seam { call: "serving workspace binary stub", .. }) => {}
            other => panic!("an unowned pump failure did not stop the wait at the binary stub: {other:?}"),
        }
        assert!(pool.failed.is_none());
        assert!(matches!(pool.failed_unowned, Some(OneError::BinServe(_))));
    }

    /// Tests whose helper binary (`CARGO_BIN_EXE_*`) blaze cannot serve: each such row waits on
    /// its helper until blaze stops it, every other row returns. The pump reports each bad row
    /// once it has started, the first with the whole cause, each later one `Unservable`, as
    /// test_bins.rs `BinProtocol` does (its own test: `a_binary_whose_code_cannot_be_made_is_diagnosed_once`).
    struct Unserved {
        bad: &'static [u32],
        /// Rows whose run was polled, and rows already reported (bit per row).
        started: Cell<u32>,
        told: Cell<u32>,
    }

    impl RunOne for Unserved {
        async fn run(&self, row: u32, _: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
            signals.started.set(true);
            signals.begin(Doing::Relaying);
            self.started.set(self.started.get() | 1 << row);
            if self.bad.contains(&row) {
                // Waits on its helper binary: only blaze's stop ends it.
                loop {
                    next_turn().await;
                }
            }
            next_turn().await;
            Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
        }

        fn pump_bins(&self, not_served: &mut dyn FnMut(u32, crate::test_bins::BinServeError)) -> Result<bool, OneError> {
            let heap = blaze_own::testing::heap().alloc();
            let mut any = false;
            for &row in self.bad {
                let bit = 1 << row;
                if self.started.get() & bit == 0 || self.told.get() & bit != 0 {
                    continue;
                }
                let why = if self.told.get() == 0 {
                    crate::test_bins::BinServeWhy::Parent(crate::run_parent::ParentError::NoPersonality { function: None, path: None, symbol: [7; 32] })
                } else {
                    crate::test_bins::BinServeWhy::Unservable
                };
                self.told.set(self.told.get() | bit);
                not_served(row, crate::test_bins::BinServeError {
                    owner: Some((0, row)),
                    package: with alloc = heap { Covariant::new(cap::String::from_str("bgit"), heap) },
                    bin: with alloc = heap { Covariant::new(cap::String::from_str("bgit"), heap) },
                    why,
                });
                any = true;
            }
            Ok(any)
        }

        fn flat_of(&self, _: u32, row: u32) -> Option<u32> {
            Some(row)
        }
    }

    /// Brief test (a): the first test's helper binary cannot be served; the second still runs.
    /// 1 passed, 1 not run, and the status is not a pass (`blaze test` exits 1). Removing the
    /// `self.bin_not_run(row, why)?` loop in `OneEach::wait` leaves row 0 running forever and
    /// this test panics at the step bound (before 2026-11-27 the real pump's `Err` stopped the
    /// suite instead: CI run 46051980331, exit 125).
    #[test]
    fn an_unservable_helper_binary_is_its_tests_not_run_and_the_rest_runs() {
        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let tick = Cell::new(0u64);
        let clock = || {
            tick.set(tick.get() + 1);
            Nanos(tick.get())
        };
        let children = Unserved { bad: &[0], started: Cell::new(0), told: Cell::new(0) };
        let pool = OneEach::new(&children, &signals, clock, heap, heap).expect("process heap");
        let (status, text) = drive_one_each(pool, 2, Nanos(1_000_000_000), 2).expect("the suite goes on");
        assert_eq!((status.passed, status.failed, status.not_run), (1, 0, 1), "{text}");
        assert!(!status.passed(), "a test not run is not a pass: {text}");
        assert!(text.contains("NOT RUN m::sibling: its helper binary `bgit/bgit` code serving failed"), "{text}");
        assert!(text.contains("1 not run (helper binary not served)"), "{text}");
        assert!(text.contains("NOT RUN by cause: 1 tests, 1 causes"), "{text}");
        assert!(text.contains("  1 its helper binary `bgit/bgit` could not be served: m::sibling\n"), "{text}");
    }

    /// Brief test (b), the pool half: two tests need the same unservable binary, a third does
    /// not. Both are not run, the whole cause is printed once (for the first), the other's line
    /// points at it, and the third passes.
    #[test]
    fn two_tests_of_one_unservable_binary_are_both_not_run_with_one_diagnosis() {
        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let tick = Cell::new(0u64);
        let clock = || {
            tick.set(tick.get() + 1);
            Nanos(tick.get())
        };
        let children = Unserved { bad: &[0, 1], started: Cell::new(0), told: Cell::new(0) };
        let pool = OneEach::new(&children, &signals, clock, heap, heap).expect("process heap");
        let (status, text) = drive_one_each(pool, 3, Nanos(1_000_000_000), 3).expect("the suite goes on");
        assert_eq!((status.passed, status.failed, status.not_run), (1, 0, 2), "{text}");
        assert_eq!(text.matches("code serving failed").count(), 1, "one diagnosis: {text}");
        assert_eq!(text.matches("could not be served: its code could not be made for an earlier test").count(), 1, "{text}");
        assert!(text.contains("2 not run (helper binary not served)"), "{text}");
        assert!(text.contains("  2 its helper binary `bgit/bgit` could not be served: m::sibling, m::staller\n"), "{text}");
    }

    /// A child whose first turn makes its roots' code for a long time (the clock moved 5000 in
    /// that one poll), then starts its process: the pool's longest turn is that child's, named
    /// by the code making, not by the light step after it. Twin: a light child's turns are
    /// never the longest.
    struct Slow<'t> {
        tick: &'t Cell<u64>,
    }

    impl RunOne for Slow<'_> {
        async fn run(&self, row: u32, _: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
            if row == 5 {
                signals.begin(Doing::Roots);
                self.tick.set(self.tick.get() + 5_000);
                signals.begin(Doing::Starting);
            }
            signals.begin(Doing::Relaying);
            next_turn().await;
            Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
        }
    }

    #[test]
    fn a_long_turn_is_named_by_what_held_the_thread() {
        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let tick = Cell::new(0u64);
        let children = Slow { tick: &tick };
        let clock = || {
            tick.set(tick.get() + 1);
            Nanos(tick.get())
        };
        let mut pool = OneEach::new(&children, &signals, clock, heap, heap).expect("the process heap");
        pool.start(SuiteId(0), 2).expect("two slots");
        pool.ask(2, TestId([2; 32]), Nanos(100_000)).expect("light");
        pool.ask(5, TestId([5; 32]), Nanos(100_000)).expect("slow");
        pool.wait(Nanos(100_000)).expect("ready");
        pool.clear();
        pool.wait(Nanos(100_000)).expect("both end");
        let turn = pool.longest.expect("a turn was timed");
        assert_eq!((turn.row, turn.doing), (5, Doing::Roots));
        assert!(turn.nanos >= 5_000, "the turn's length is not the clock's: {}", turn.nanos);
    }

    struct NoAnswers;

    impl Answers for NoAnswers {
        fn answer<'s>(
            &'s mut self,
            _suite: SuiteId,
            test: TestId,
            _entered: &[FnName],
            _reads: &[ReadName],
            _digests: &mut cap::Vec<(ReadName, ReadDigest)>,
        ) -> Result<(Address, AtAddress<'s>), RunError> using alloc: Alloc<'_> {
            Ok((Address(test.0), AtAddress::EMPTY))
        }
    }

    fn drive_one_each<'a, R: RunOne, C: Fn() -> Nanos>(
        pool: OneEach<'a, R, C>,
        width: u32,
        budget: Nanos,
        count: usize,
    ) -> Result<(Status, Covariant<'static, cap::String>), RunError> {
        let g = blaze_own::testing::heap().alloc();
        let config = LoopConfig {
            plan: blaze_run::plan::Config {
                width,
                deadline: budget,
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([1; 32]),
            suites: 1,
        };
        let mut asked: Scratch<'static, blaze_run::plan::Asked<'_>> = with alloc = g { Scratch::new() };
        let mut owners: Scratch<'static, SuiteId> = with alloc = g { Scratch::new() };
        for row in 0..count {
            let mut bytes = [0u8; 32];
            bytes[0] = 0x55;
            bytes[1] = u8::try_from(row).unwrap_or(u8::MAX);
            let path = match row {
                0 => "m::sibling",
                1 => "m::staller",
                _ => "m::other",
            };
            with alloc = g {
                asked.push(blaze_run::plan::Asked {
                    test: TestId(bytes),
                    path,
                    ignore: None,
                    bench: false,
                    should_panic: blaze_run::plan::ShouldPanic::No,
                });
                owners.push(SuiteId(0));
            }
        }
        let owners_slice = owners.as_slice();
        let heads = [Head::EMPTY];
        let mut runner = Runner::new(pool, &config.plan, TestHost::Macos, g);
        let mut machine = TestLoop::new(config, g).expect("test loop");
        let mut out: Scratch<'static, Effect<'static>> = with alloc = g { Scratch::new() };
        let mut effects: Scratch<'static, Effect<'static>> = with alloc = g { Scratch::new() };
        machine
            .begin_inventory(asked, owners_slice, &heads, Postings::EMPTY, &[], 0, runner.zygotes().now(), &mut out)
            .expect("begin inventory");
        machine.step(Event::Checked { errors: 0 }, runner.zygotes().now(), &mut out).expect("checked");
        let mut text = Covariant::new(cap::String::new(), g);
        let mut answers = NoAnswers;
        for _ in 0..20_000 {
            core::mem::swap(&mut out, &mut effects);
            let mut done = None;
            for effect in effects.iter() {
                match effect {
                    Effect::Run { .. } | Effect::Kill { .. } => runner.effect(effect)?,
                    Effect::Print { text: bytes } => {
                        with alloc = g { text.push_str(core::str::from_utf8(bytes.as_slice()).expect("utf8 output")); }
                    }
                    Effect::Done { status } => done = Some(*status),
                    Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. }
                    | Effect::File { .. } | Effect::Flaky { .. } | Effect::WriteHead { .. }
                    | Effect::WritePostings { .. } => {}
                }
            }
            effects.clear();
            if let Some(status) = done {
                runner.finish()?;
                return Ok((status, text));
            }
            if !out.is_empty() {
                continue;
            }
            runner.step(&mut machine, &mut answers, &mut out)?;
        }
        panic!("drive_one_each did not finish within step bound");
    }

    /// Regression for tempo `ZygoteSilent`: row 1 holds the single command thread in
    /// `Doing::Serving` (`Lazy::publication`) for 8.0 s — far past row 0's 1.0 s allowance plus
    /// 1.4 s `ANSWER_SLACK` — and finishes on that same turn, returning a non-empty batch to
    /// `Runner::step` -> `Runner::watch` while row 0 is still running.
    /// Row 0 must be credited with row 1's 8.0 s host stall (both in `OneEach::parked` and in
    /// `Signals::stalled`), so it is NOT falsely killed with `ZygoteSilent` or `TimedOut`.
    #[test]
    fn sibling_host_stall_past_allowance_does_not_cause_zygote_silent() {
        const BUDGET: Nanos = Nanos(1_000_000_000);
        const STALL_NS: u64 = 8_000_000_000;

        struct StallingPair<'t> {
            tick: &'t Cell<u64>,
            sibling_saw_stall: Cell<u64>,
        }

        impl RunOne for StallingPair<'_> {
            async fn run(&self, row: u32, budget: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
                signals.begin(Doing::Roots);
                self.tick.set(self.tick.get() + 1_000_000);
                signals.begin(Doing::Starting);
                let started_at = self.tick.get();
                signals.started.set(true);
                next_turn().await;
                if row == 1 {
                    // Hold the command thread in `Lazy::publication` past sibling's allowance + ANSWER_SLACK,
                    // then finish immediately so `OneEach::wait` returns to `Runner::watch` while row 0 runs.
                    signals.begin(Doing::Serving);
                    self.tick.set(self.tick.get() + STALL_NS);
                    return Ok(RunOutcome::untraced(How::Reported(Said::Returned)));
                }
                // Row 0: sibling runs for two turns while row 1 stalls the command thread.
                signals.begin(Doing::Relaying);
                self.tick.set(self.tick.get() + 5_000_000);
                next_turn().await;
                signals.begin(Doing::Relaying);
                let credited = signals.stalled.get();
                self.sibling_saw_stall.set(credited);
                let now = self.tick.get();
                assert!(
                    now < started_at.saturating_add(budget.0).saturating_add(credited),
                    "sibling's own deadline would falsely expire without stall credit: now={now}, started={started_at}, budget={}, credited={credited}",
                    budget.0
                );
                Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let tick = Cell::new(0u64);
        let children = StallingPair { tick: &tick, sibling_saw_stall: Cell::new(0) };
        let clock = || Nanos(tick.get());
        let pool = OneEach::new(&children, &signals, clock, heap, heap).expect("process heap");
        let (status, text) = drive_one_each(pool, 2, BUDGET, 2).expect("sibling must not trigger ZygoteSilent");
        assert_eq!((status.passed, status.failed), (2, 0), "{text}");
        assert!(
            children.sibling_saw_stall.get() >= STALL_NS,
            "expected sibling to be credited at least {STALL_NS} ns of host stall, got {}",
            children.sibling_saw_stall.get()
        );
    }

    /// Control for genuine hang detection: while the command thread is idle (`Doing::Relaying`),
    /// NO stall time is credited, so a genuinely hung child still times out right at its allowance
    /// (`How::TimedOut`), and a child future that ignores its own deadline still triggers
    /// `RunError::ZygoteSilent` at `allowance + ANSWER_SLACK`.
    #[test]
    fn genuine_hang_with_idle_command_thread_still_times_out_and_silent_child_still_fails() {
        const BUDGET: Nanos = Nanos(1_000_000_000);
        const STEP_NS: u64 = 100_000_000;

        struct Hung {
            tick: Cell<u64>,
            honor_deadline: bool,
            observed_stall: Cell<u64>,
            timed_out_at: Cell<u64>,
        }

        impl RunOne for Hung {
            async fn run(&self, _row: u32, budget: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
                let started_at = self.tick.get();
                signals.started.set(true);
                loop {
                    next_turn().await;
                    signals.begin(Doing::Relaying);
                    let stalled = signals.stalled.get();
                    self.observed_stall.set(stalled);
                    let now = self.tick.get();
                    if self.honor_deadline && now >= started_at.saturating_add(budget.0).saturating_add(stalled) {
                        self.timed_out_at.set(now);
                        return Ok(RunOutcome::untraced(How::TimedOut { after: budget }));
                    }
                    self.tick.set(now.saturating_add(STEP_NS));
                }
            }
        }

        // 1. Genuinely hung child honoring its allowance times out cleanly at `BUDGET` with 0 stall credit.
        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let hung = Hung { tick: Cell::new(0), honor_deadline: true, observed_stall: Cell::new(u64::MAX), timed_out_at: Cell::new(0) };
        let clock = || Nanos(hung.tick.get());
        let pool = OneEach::new(&hung, &signals, clock, heap, heap).expect("process heap");
        let (status, text) = drive_one_each(pool, 1, BUDGET, 1).expect("hung child reports TimedOut, not ZygoteSilent");
        assert_eq!((status.passed, status.failed), (0, 1), "{text}");
        assert!(text.contains("killed past its deadline"), "{text}");
        assert_eq!(hung.observed_stall.get(), 0, "idle Doing::Relaying must never credit stall time");
        assert_eq!(hung.timed_out_at.get(), BUDGET.0, "hung child must time out right at its allowance");

        // 2. A broken child future that refuses to honor its own deadline still trips `ZygoteSilent`.
        let signals = Signals::default();
        let silent = Hung { tick: Cell::new(0), honor_deadline: false, observed_stall: Cell::new(u64::MAX), timed_out_at: Cell::new(0) };
        let clock = || Nanos(silent.tick.get());
        let pool = OneEach::new(&silent, &signals, clock, heap, heap).expect("process heap");
        match drive_one_each(pool, 1, BUDGET, 1) {
            Err(RunError::ZygoteSilent { row: 0, .. }) => {}
            Err(stopped) => panic!("expected ZygoteSilent, got {stopped:?}"),
            Ok(_) => panic!("silent child must trip ZygoteSilent"),
        }
        assert_eq!(silent.observed_stall.get(), 0, "idle Doing::Relaying must never credit stall time");
    }

    /// Verifies that host command-thread work (`Doing::Serving` for `code.pump` / `code.answer`)
    /// performed while a child is parked credits sibling children without double-counting into
    /// the still-parked child's `stalled`, and credits the child itself once it unparks.
    #[test]
    fn parked_child_host_work_credits_siblings_without_double_counting_self() {
        const BUDGET: Nanos = Nanos(2_000_000_000);
        const PUMP_NS: u64 = 2_000_000_000;
        const ANSWER_NS: u64 = 3_000_000_000;

        struct ParkedHostWork<'t> {
            tick: &'t Cell<u64>,
            parked_stalled_while_parked: Cell<u64>,
            parked_stalled_after_unpark: Cell<u64>,
            sibling_stalled: Cell<u64>,
        }

        impl RunOne for ParkedHostWork<'_> {
            async fn run(&self, row: u32, _budget: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
                signals.started.set(true);
                next_turn().await;
                if row == 0 {
                    // Turn 1: park waiting on a code worker.
                    signals.begin(Doing::Relaying);
                    let park_since = self.tick.get();
                    signals.parked_now.set(true);
                    next_turn().await;

                    // Turn 2: stay parked while running `code.pump` for PUMP_NS (`was_parked && is_parked`).
                    signals.begin(Doing::Serving);
                    self.tick.set(self.tick.get().saturating_add(PUMP_NS));
                    signals.add_host_nanos(Duration::from_nanos(PUMP_NS));
                    signals.parked.set(self.tick.get().saturating_sub(park_since));
                    signals.parked_now.set(true);
                    next_turn().await;

                    // Turn 3: `stalled` must NOT have double-counted PUMP_NS while still parked.
                    self.parked_stalled_while_parked.set(signals.stalled.get());
                    // Unpark and perform ANSWER_NS of `code.answer` (`finish_in_flight`) host work.
                    signals.begin(Doing::Serving);
                    signals.parked_now.set(false);
                    self.tick.set(self.tick.get().saturating_add(ANSWER_NS));
                    signals.add_host_nanos(Duration::from_nanos(ANSWER_NS));
                    next_turn().await;

                    // Turn 4: after unparking, `stalled` must credit ANSWER_NS.
                    self.parked_stalled_after_unpark.set(signals.stalled.get());
                    return Ok(RunOutcome::untraced(How::Reported(Said::Returned)));
                }

                // Row 1: stays running across row 0's pump and answer turns; must receive BOTH credits.
                for _ in 0..4 {
                    signals.begin(Doing::Relaying);
                    next_turn().await;
                }
                self.sibling_stalled.set(signals.stalled.get());
                Ok(RunOutcome::untraced(How::Reported(Said::Returned)))
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let signals = Signals::default();
        let tick = Cell::new(0u64);
        let children = ParkedHostWork {
            tick: &tick,
            parked_stalled_while_parked: Cell::new(u64::MAX),
            parked_stalled_after_unpark: Cell::new(0),
            sibling_stalled: Cell::new(0),
        };
        let clock = || Nanos(tick.get());
        let pool = OneEach::new(&children, &signals, clock, heap, heap).expect("process heap");
        let (status, text) = drive_one_each(pool, 2, BUDGET, 2).expect("both children must pass without ZygoteSilent");
        assert_eq!((status.passed, status.failed), (2, 0), "{text}");
        assert_eq!(
            children.parked_stalled_while_parked.get(),
            0,
            "still-parked child must not double-count PUMP_NS into stalled while open_park covers it"
        );
        assert_eq!(
            children.parked_stalled_after_unpark.get(),
            ANSWER_NS,
            "unparking child must be credited with its code.answer host work"
        );
        assert_eq!(
            children.sibling_stalled.get(),
            PUMP_NS + ANSWER_NS,
            "sibling must be credited with both PUMP_NS and ANSWER_NS host work"
        );
    }
}

fn entry_roots<'a>(harness: bool, names: NamesRecords<'_>, test: LibKey, exports: &[LibKey], builder: Builder, tables: Alloc<'static>, alloc: Alloc<'a>)
    -> Result<Roots<'a>, blaze_ladder::run::special::RootsError>
{
    let panic = builder.settings.panic;
    if harness {
        test_roots(names.records, test, names.lang_crates, panic, exports, names.frame, tables, alloc)
    } else {
        blaze_ladder::run::special::run_roots(names.records, names.lang_crates, panic, exports, names.frame, tables, alloc)
    }
}

/// Per-suite validated roots handed from [`EntryCheck::refusal`] to [`Launched::run_captured`],
/// avoiding running `entry_roots` (`Store::new`, head lowering, and `personality_of`) twice per
/// test and avoiding a per-test `Frame::new` allocation in `EntryCheck`. Borrowed strictly
/// synchronously, never across `.await` (rule 27).
pub(crate) struct RootsCache<'a, T = Roots<'a>> {
    rows: blaze_hash::Map<u32, T, blaze_hash::FixedState, Alloc<'a>>,
}

impl<'a, T> RootsCache<'a, T> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self { rows: blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc, capacity: None }) }
    }

    pub(crate) fn contains(&self, row: u32) -> bool {
        self.rows.contains_key(&row)
    }

    pub(crate) fn insert(&mut self, row: u32, roots: T) {
        self.rows.insert(row, roots);
    }

    pub(crate) fn take(&mut self, row: u32) -> Option<T> {
        self.rows.remove(&row)
    }
}

/// [`Refuse`] over the test roots: each row's roots are computed once into `roots_alloc`,
/// cached in `roots_cache` for [`Launched::run_captured`] to consume without recomputing, and any
/// refusal's words are kept for the caller.
pub(crate) struct EntryCheck<'c, 'h, 'a> {
    pub tests: TestRows<'c>,
    pub names: NamesRecords<'h>,
    pub builder: Builder,
    pub tables: Alloc<'static>,
    /// Its suite's native image's exports (`NativeSend::items`, roots of every row), else why the
    /// image could not be had ([`Suite::native`]): every row's refusal.
    pub image: Result<&'c [LibKey], &'c str>,
    pub roots_cache: &'c RefCell<RootsCache<'a>>,
    pub roots_alloc: Alloc<'a>,
    said: Covariant<'c, cap::String>,
}

impl Refuse for EntryCheck<'_, '_, '_> {
    fn refusal(&mut self, row: u32) -> Result<Option<&str>, OneError> {
        let exports = match self.image {
            Ok(exports) => exports,
            Err(why) => {
                self.said.truncate(0);
                write!(self.said, "its test program's native image: {why}").map_err(|_| OneError::Profile { why: Box::from("a refusal's words did not fit in memory") })?;
                return Ok(Some(self.said.as_str()));
            }
        };
        if self.roots_cache.borrow().contains(row) {
            return Ok(None);
        }
        let test = test_row(self.tests, row)?.key;
        match entry_roots(self.tests.harnessed(), self.names, test, exports, self.builder, self.tables, self.roots_alloc) {
            Ok(roots) => {
                self.roots_cache.borrow_mut().insert(row, roots);
                Ok(None)
            }
            Err(why) => {
                self.said.truncate(0);
                write!(self.said, "{why}").map_err(|_| OneError::Profile { why: Box::from("a refusal's words did not fit in memory") })?;
                Ok(Some(self.said.as_str()))
            }
        }
    }
}

/// Where `blaze test`'s code is made (D194, rule 78: THE seam, one line to flip). `Serial`: in
/// the turn of the test that asked, on the command thread. `Pooled`: cache hits (`SuiteCache` /
/// CAS store) answer immediately on the command thread, while cold misses are handed to off-thread
/// `code_pool` workers through [`MultiSuitePool`] in parallel whenever `workers > 1` (falling back
/// cleanly to `Serial` when the thread pool has only one thread).
pub(crate) const CODES: Codes = Codes::Pooled;

/// Upper cap on concurrent `CodePool` compiler workers, added (#2439) so per-worker `Maker`
/// memory stays bounded. A constant that bounds memory by limiting work is what rule 50 forbids;
/// it stays until its cause is gone (docs/plan/design/test-serving.md, "What a code worker
/// holds"): each worker opens its OWN `NamesRecords` per suite (run_names.rs `names_in`, into
/// its frame of up to [`WORKER_FRAME_HARD_RESET_AT`]) and its own `RecordsProgram` per kept
/// maker, because blaze-ladder's `front2::source::Records` is one thread's. The pieces that
/// keep it so, each outside this file (test-serving.md, "What blocks sharing the names
/// records", lists them with their classification): every memo allocates into the worker's
/// frame (`Frame` is not `Sync`); blaze-scope's `ItemsRecord` memos (`seen`, `current`) and
/// `RecordItems`' `Rc` loader; the `Log` every make is voided by; the take-once origin parts
/// `text_marks` removes; the held glob-walk scratch; the caller's `Load` (front_load.rs
/// `StoreLoad`) and body sources. And a make's lowering cannot be reset per entry: the lazy
/// program keeps its memo (store, bodies' local items and expansions) in that same frame.
/// When both change, `pooled` opens each suite's names records ONCE, every worker's maker reads
/// them in place, and the memory cap can go away. What is shared
/// already: the suite's lowered heads, constants and member indexes ([`SuiteFront`], handed to
/// each maker before its first make). Raised from 16 to 64 (#2864) to scale JIT compilation
/// across 64-core runners. Test concurrency and code concurrency are independent.
const MAX_CODE_WORKERS: usize = 64;

pub(crate) fn desired_code_workers(has_sandbox: bool, cx_workers: u32, pending_runs: usize, bins: usize) -> usize {
    if !has_sandbox || (pending_runs == 0 && bins == 0) {
        return 0;
    }
    usize::try_from(cx_workers).unwrap_or(MAX_CODE_WORKERS).min(MAX_CODE_WORKERS)
}

/// How long one test's ask for its code may wait for a worker's make (rule 18): past it the test
/// is stopped with [`OneError::CodeLate`] naming the instance. The longest make met on tempo was
/// 77 s (the first real run's stop 3); this is about four of those.
pub(crate) const CODE_WAIT: Duration = Duration::from_secs(300);

/// How long the command waits, after its run, for its code workers to end (rule 18): a make in
/// flight is not cancelled inside the maker, so this is a make's bound ([`CODE_WAIT`]). Past it
/// the command fails naming the workers ([`DriveError::CodeWorkers`]), never waits on.
const END_WAIT: Duration = CODE_WAIT;

/// Maps a coordinator-side [`MultiSuiteError`] into [`OneError`] while serving a test child.
fn multi_suite_one_error(err: MultiSuiteError) -> OneError {
    match err {
        MultiSuiteError::Relay(err) => OneError::Relay(err),
        MultiSuiteError::HandOff { chan, worker, why } => OneError::CodeHandOff { chan, worker, why },
        MultiSuiteError::Procs(err) => OneError::CodeHandOff {
            chan: "code_pool proc-macro runner",
            worker: err.worker,
            why: err.why,
        },
        MultiSuiteError::NoWorkers { .. } => OneError::CodeHandOff {
            chan: "code_pool multi-suite workers",
            worker: 0,
            why: "no code workers available",
        },
    }
}

/// Maps a startup [`MultiSuiteError`] from [`CodePool::start_multi_suite`] into [`DriveError`].
fn multi_suite_drive_error(err: MultiSuiteError) -> DriveError {
    match err {
        MultiSuiteError::NoWorkers { have } => DriveError::NoCodeWorkers { have },
        MultiSuiteError::Relay(err) => DriveError::Relay(err),
        other => DriveError::One(multi_suite_one_error(other)),
    }
}

type TestPool<'p, 's, 'n> = (&'p MultiSuitePool<'s, 'n>, u32, usize, usize, usize);

struct FlushCodes<'m, 's, 'h> {
    codes: Option<HomeCodeStore<'m, bstd::io::LentDriver>>,
    suite_cache: &'s RefCell<suite_cache::SuiteCache<'h>>,
    cx: &'s Cx,
    symbol: [u8; 32],
}
impl FlushCodes<'_, '_, '_> {
    fn finish(&mut self) -> Result<(), OneError> {
        let Some(mut codes) = self.codes.take() else { return Ok(()) };
        if codes.has_activity() {
            codes.ensure_persisted()
                .map_err(|why| OneError::Parent(ParentError::Store { symbol: self.symbol, why }))?;
            let mut sc = self.suite_cache.try_borrow_mut().map_err(OneError::CodeKeys)?;
            let reached = codes.reached();
            let toolchain_made = codes.toolchain_made();
            sc.record_code_keys(reached.as_slice(), toolchain_made.as_slice());
        }
        Ok(())
    }
}
impl Drop for FlushCodes<'_, '_, '_> {
    fn drop(&mut self) {
        use std::io::Write;
        if let Err(why) = self.finish() {
            self.cx.event("test: code persistence failed during cleanup");
            if writeln!(std::io::stderr().lock(), "blaze: test code cleanup: {why}").is_err() {
                self.cx.event("test: could not report code persistence failure");
            }
            bstd::error::ignored(why, Ignore::CleanupReported);
        }
    }
}

type SuiteEdges = Scratch<'static, (usize, [u8; 32], ItemKey)>;

/// The test adapter supplies declaration-order tails instead of PGO-ranked
/// tails. Promotion, de-duplication, depth and permit accounting live in
/// ReachableWave for both adapters.
struct SuiteWave {
    frontier: ReachableWave<'static, SuiteEdges>,
    limit: usize,
    remaining: usize,
    cached_steps: usize,
}

impl SuiteWave {
    fn new(slots: usize, tables: Alloc<'static>) -> Self {
        let config = blaze_run::jit_sched::JitConfig::for_cores(slots + 1, MAX_CODE_WORKERS, Nanos(0));
        let limit = run_parent::cold_spec_limit(config.max_speculative_queued);
        Self { frontier: ReachableWave::new(tables, slots.min(limit)), limit, remaining: limit, cached_steps: 0 }
    }

    fn on_demanded_ready(&mut self, symbol: [u8; 32]) {
        self.frontier.promote(symbol);
        self.frontier.ready(symbol, 0);
        // Only execution earns additional compile budget. Background
        // completions cannot turn one call into an unbounded graph walk.
        self.remaining = run_parent::speculative_budget(self.remaining, 1).min(self.limit);
        self.cached_steps = run_parent::MAX_CACHED_PASSTHROUGH_STEPS;
    }

    fn next(
        &mut self,
        steps: &mut usize,
        mut declared: impl FnMut([u8; 32]) -> SuiteEdges,
    ) -> Option<(usize, [u8; 32])> {
        while self.remaining != 0 && self.cached_steps != 0 && *steps != 0 {
            let (parent, depth) = self.frontier.next_parent(self.limit)?;
            let mut tail = self.frontier.take_tail(parent, depth - 1).unwrap_or_else(|| {
                let mut edges = declared(parent);
                if depth > 1 {
                    edges.truncate(run_parent::COLD_PREFETCH_FANOUT);
                }
                edges.as_mut_slice().reverse();
                edges
            });
            let Some((row, symbol, _)) = tail.pop() else {
                *steps -= 1;
                continue;
            };
            if !tail.is_empty() {
                self.frontier.pause(parent, depth - 1, tail);
            }
            if self.frontier.try_enqueue_speculative(symbol, depth) {
                return Some((row, symbol));
            }
            *steps -= 1;
        }
        None
    }
}

struct PrefetchSuite<'q, 'h> {
    wave: SuiteWave,
    store: FlushCodes<'q, 'q, 'h>,
}

struct PrefetchFlight<'q, 'h, 'p, 's, 'n> {
    _asker: SuiteAsker<'p, 's, 'n>,
    cache: &'q RefCell<suite_cache::SuiteCache<'h>>,
    suite: SuiteId,
    row: usize,
    epoch: u64,
    symbol: [u8; 32],
}

impl Drop for PrefetchFlight<'_, '_, '_, '_, '_> {
    fn drop(&mut self) {
        // Idempotent after finish. Dropping a refused, late or mismatched
        // reply releases only our waiter, preserving a real child's retry.
        self.cache.borrow_mut().release_in_flight(self.row, self.epoch, false);
    }
}

/// Owned by run_dirty. A suite's speculative store pins the same CommandLent
/// bytes that demand reads, even when the originating child has already exited.
/// This adapter has no publication sink, child wire or test result to mutate.
struct SuitePrefetch<'q, 'h, 'p, 's, 'n> {
    code: &'p MultiSuitePool<'s, 'n>,
    base: usize,
    slots: Scratch<'static, Option<PrefetchFlight<'q, 'h, 'p, 's, 'n>>>,
    suites: Scratch<'static, Option<PrefetchSuite<'q, 'h>>>,
    caches: &'q [Option<RefCell<suite_cache::SuiteCache<'h>>>],
    lent: &'q CommandLent,
    cx: &'q Cx,
    tables: Alloc<'static>,
}

impl<'q, 'h, 'p, 's, 'n> SuitePrefetch<'q, 'h, 'p, 's, 'n> {
    fn new(
        code: &'p MultiSuitePool<'s, 'n>, base: usize, count: usize,
        caches: &'q [Option<RefCell<suite_cache::SuiteCache<'h>>>],
        lent: &'q CommandLent, cx: &'q Cx, tables: Alloc<'static>,
    ) -> Self {
        with alloc = tables {
            let mut slots = Scratch::with_capacity(count);
            slots.extend_from_iter((0..count).map(|_| None));
            let mut suites = Scratch::with_capacity(caches.len());
            suites.extend_from_iter(caches.iter().map(|_| None));
            Self { code, base, slots, suites, caches, lent, cx, tables }
        }
    }

    fn on_demanded_ready(
        &mut self, run: &Launched<'_, 'h, '_, '_, '_, '_, '_, '_>, symbol: [u8; 32],
    ) -> Result<(), OneError> {
        let suite = run.suite;
        let index = usize::try_from(suite.0).map_err(|_| OneError::PrefetchState { suite, missing: "suite index" })?;
        let suite_cache = self.caches.get(index).and_then(Option::as_ref)
            .ok_or_else(|| OneError::PrefetchState { suite, missing: "launched suite cache" })?;
        let slot = self.suites.get_mut(index).ok_or_else(|| OneError::PrefetchState { suite, missing: "suite slot" })?;
        let state = slot.get_or_insert_with(|| PrefetchSuite {
            wave: SuiteWave::new(self.slots.len(), self.tables),
            store: FlushCodes {
                codes: Some(HomeCodeStore::new(self.lent)), suite_cache, cx: self.cx, symbol,
            },
        });
        state.wave.on_demanded_ready(symbol);
        Ok(())
    }

    fn drain(&mut self, run: &Launched<'_, 'h, '_, '_, '_, '_, '_, '_>) -> Result<(), OneError> {
        use suite_cache::CrossSuiteVerdict;

        for (index, slot) in self.slots.iter_mut().enumerate() {
            let Some(flight) = slot.as_ref() else { continue };
            let suite = flight.suite;
            let state = usize::try_from(suite.0).ok().and_then(|at| self.suites.get_mut(at)).and_then(Option::as_mut)
                .ok_or_else(|| OneError::PrefetchState { suite, missing: "active suite" })?;
            let codes = state.store.codes.as_mut().ok_or_else(|| OneError::PrefetchState { suite, missing: "active code store" })?;
            let answered = self.code.answer(Child(self.base + index), |producer, reply| {
                let made = match reply {
                    Reply::Made(made) => made,
                    Reply::Refused(_) | Reply::Late { .. } => return false,
                };
                let entry = made.entry.as_slice();
                let mut sc = flight.cache.borrow_mut();
                if producer.map_or(false, |suite| suite != flight.suite) {
                    match sc.verify_cross_suite_in_flight(flight.row, flight.epoch, entry, run.ids, self.tables) {
                        Ok(CrossSuiteVerdict::AlreadyDone) => return true,
                        Ok(CrossSuiteVerdict::Retry) => return false,
                        Ok(CrossSuiteVerdict::Holds) => {}
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::SpeculativeRetry);
                            return false;
                        }
                    }
                }
                match sc.finish_in_flight(
                    flight.row, flight.epoch, entry, made.poly_artifact.as_ref(), run.ids, codes, run.cx, run.watch,
                ) {
                    Ok(()) => true,
                    Err(why) => {
                        bstd::error::ignored(why, Ignore::SpeculativeRetry);
                        false
                    }
                }
            }).map_err(multi_suite_one_error)?;
            if let Some(ok) = answered {
                state.wave.frontier.finish_speculative(flight.symbol, ok);
                *slot = None;
            }
        }
        Ok(())
    }

    fn refill(
        &mut self, run: &Launched<'_, 'h, '_, '_, '_, '_, '_, '_>, roots: &Roots<'_>,
    ) -> Result<(), OneError> {
        use suite_cache::SpeculativeStep;

        let suite = run.suite;
        let slot = usize::try_from(suite.0).ok().and_then(|at| self.suites.get_mut(at))
            .ok_or_else(|| OneError::PrefetchState { suite, missing: "suite slot" })?;
        let Some(state) = slot.as_mut() else { return Ok(()) };
        let cache = state.store.suite_cache;
        let codes = state.store.codes.as_mut().ok_or_else(|| OneError::PrefetchState { suite, missing: "active code store" })?;
        let mut steps = run_parent::MAX_CACHED_PASSTHROUGH_STEPS;
        for (index, slot) in self.slots.iter_mut().enumerate() {
            if slot.is_some() {
                continue;
            }
            while self.code.can_prefetch() {
                let Some((row, symbol)) = state.wave.next(&mut steps, |parent| {
                    cache.borrow().declared_instance_callees(parent, self.tables)
                }) else { return Ok(()) };
                let step = cache.borrow_mut().try_begin_speculative(row, roots, run.ids, &mut *codes, run.cx, run.watch);
                match step {
                    SpeculativeStep::CachedReady | SpeculativeStep::AlreadyDone => {
                        state.wave.frontier.finish_speculative(symbol, true);
                        state.wave.cached_steps -= 1;
                        steps -= 1;
                    }
                    SpeculativeStep::Skipped => {
                        state.wave.frontier.finish_speculative(symbol, false);
                        steps -= 1;
                    }
                    SpeculativeStep::Ask(need) => {
                        let child = Child(self.base + index);
                        let code = self.code;
                        let asker = match code.asker(child) {
                            Ok(asker) => asker,
                            Err(why) => {
                                cache.borrow_mut().release_in_flight(row, need.epoch, false);
                                return Err(multi_suite_one_error(why));
                            }
                        };
                        let flight = PrefetchFlight {
                            _asker: asker, cache, suite: run.suite, row, epoch: need.epoch, symbol,
                        };
                        let job = cache.borrow().job_for(run.suite, &need, run.shared_alloc);
                        code.ask(child, need.key, job).map_err(multi_suite_one_error)?;
                        *slot = Some(flight);
                        state.wave.remaining -= 1;
                        break;
                    }
                }
            }
        }
        Ok(())
    }
}

/// A test's run parked on its code (D194): since when (the run's clock), which symbol and walk
/// row generation it awaits, and whether it is waiting on a peer's unkeyed build without asking
/// `CodeRelay`.
#[derive(Clone, Copy)]
struct Parked {
    since: Duration,
    symbol: [u8; 32],
    row: usize,
    epoch: u64,
    peer: bool,
    private_retry: bool,
}

/// RAII guard ensuring a parked child always releases its waiter count in `SuiteCache` on drop
/// (e.g. `OneEach::kill` or early error return) so no walk row stays stuck in `How::Making`.
struct ParkedGuard<'c, 'h> {
    cache: &'c RefCell<suite_cache::SuiteCache<'h>>,
    parked: Option<Parked>,
}

impl Drop for ParkedGuard<'_, '_> {
    fn drop(&mut self) {
        if let Some(park) = self.parked.take().filter(|park| !park.peer) {
            self.cache.borrow_mut().release_in_flight(park.row, park.epoch, park.private_retry);
        }
    }
}

/// What a parked run's answer was, taken out of the relay's borrow.
enum Came {
    Made,
    RetrySuitePrivate,
    Failed(ParentError),
    Late { waited: u64 },
}

/// Per-suite temporary folder created lazily on the first test run in that suite so clean suites
/// (all tests cached, filtered, or ignored) perform zero directory syscalls.
pub(crate) struct LazySuiteDir<'c> {
    parent: &'c Dir<ReadWrite>,
    index: usize,
    dir: core::cell::OnceCell<Dir<ReadWrite>>,
}

impl<'c> LazySuiteDir<'c> {
    fn new(parent: &'c Dir<ReadWrite>, index: usize) -> LazySuiteDir<'c> {
        LazySuiteDir { parent, index, dir: core::cell::OnceCell::new() }
    }

    fn get_or_create(&self, cx: &Cx, frame: &Frame) -> Result<&Dir<ReadWrite>, OneError> {
        if let Some(dir) = self.dir.get() {
            return Ok(dir);
        }
        let named = blaze_own::text::format(frame, core::format_args!("{}", self.index));
        let suite_path = Path::new(named.as_str()).map_err(OneError::Path)?;
        let made = self.parent.make_dir(cx, &suite_path, Durable::No).map_err(OneError::Temp)?;
        Ok(self.dir.get_or_init(|| made))
    }
}

/// Shared by launched rows. Pure runs never open the extents directory.
struct TestBoot<'c, 'a> {
    certificate: crate::start_list::Certificate,
    home: crate::store::HomeRoot<'c>,
    fs: &'c bstd::fs::Fs,
    path: &'c str,
    visible: bool,
    dir: core::cell::OnceCell<Dir<ReadWrite>>,
    roots: RefCell<Scratch<'a, crate::boot_image::WarmRoot>>,
}

impl TestBoot<'_, '_> {
    fn records_dir(&self, cx: &Cx, frame: &Frame) -> Result<&Dir<ReadWrite>, OneError> {
        if let Some(dir) = self.dir.get() {
            return Ok(dir);
        }
        let dir = self.home.open_subpath(cx, self.fs, blaze_paths::home::EXTENTS, frame).map_err(OneError::Home)?;
        Ok(self.dir.get_or_init(|| dir))
    }
}

/// Earlier runs can take different branches under the same code certificate.
/// Only a refusal known before this launch permits bypassing the demand trace.
fn may_load_test_image(keep: Result<(), NotKept>, form: blaze_ladder::run::special::EntryForm) -> bool {
    keep.is_err() && form != blaze_ladder::run::special::EntryForm::Comptime
}

/// A test's run under the lazy parent, as `blaze run`'s program runs (own_process.rs
/// `run_own`), with the test's roots, its own folder and profile, piped output and a deadline.
pub(crate) struct Launched<'c, 'h, 'l, 'a, 'p, 's, 'n, 'q> {
    pub cx: &'c Cx,
    pub clock: PoolClock<'c>,
    pub err: &'c bstd::out::Out,
    pub package: &'c str,
    pub target: &'c str,
    pub spawner: &'c Spawner,
    /// `blaze-launcher` beside this binary (own_process.rs `launcher_beside`).
    pub launcher: &'c str,
    /// Absolute path of the records folder (run_parent.rs `RECORDS` under the home): the
    /// launcher's `BLAZE_LAUNCH_STORE`.
    pub store: &'c str,
    /// This suite's lazy folder of per-test temporary folders, and its absolute path.
    pub temps: &'c LazySuiteDir<'c>,
    pub temp: &'c str,
    /// The command's environment.
    pub env: &'c [(&'c str, &'c str)],
    /// The package's root (each test's working directory) and its run-time variables
    /// ([`PackageRun`]).
    pub place: PackageRun<'c>,
    /// Arguments of a harnessless target's main. A harnessed entry takes none.
    pub args: &'c [&'c str],
    pub tests: TestRows<'c>,
    pub names: NamesRecords<'h>,
    pub ids: &'c ReadableRunIds<'h>,
    pub builder: Builder,
    pub lent: &'c CommandLent,
    boot: &'c TestBoot<'c, 'a>,
    suite_cert: [u8; 32],
    pub tables: Alloc<'static>,
    pub shared_alloc: SharedAlloc<'static>,
    pub watch: &'c dyn Watch,
    /// Its suite's native library ([`Suite::native`]), as `blaze run` starts its program
    /// (own_process.rs `run_own`): named in the start (`BLAZE_LAUNCH_NATIVE`), told as the first
    /// frame (`Down::Native`, before the personality and any `Declare`), and the one file the
    /// profile lets the launcher map executable. `None` sends neither.
    pub native: Option<crate::engine_native::NativeSend<'c>>,
    /// Where its code is made ([`CODES`]): `None`, in its own turn (`Serial`); else the
    /// shared `code_pool` [`MultiSuitePool`] (`Pooled`, D194).
    pub codes: Option<&'p MultiSuitePool<'s, 'n>>,
    prefetch: &'c Cell<Option<SuitePrefetch<'q, 'h, 'p, 's, 'n>>>,
    /// Its suite, named in each make it hands a worker (`SuiteRequest::suite`).
    pub suite: SuiteId,
    /// Its suite's first child id in the relay: row `n`'s test is child `child_base + n`.
    pub child_base: usize,
    /// Command-thread sink for walked function metadata observed during runs; borrowed only at
    /// run completion, never across an `.await` (rule 27).
    pub entered_sink: &'c RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>>,
    /// Allocator matching `entered_sink`'s lifetime.
    pub cache_alloc: Alloc<'a>,
    /// Suite-wide shared walk, maker, verified set, and publication cache (borrowed strictly
    /// within synchronous calls, never across `.await`, rule 27).
    pub suite_cache: &'c RefCell<suite_cache::SuiteCache<'h>>,
    /// Command-wide binary launcher stub server (`CARGO_BIN_EXE_*`, `test.md` piece 17), borrowed
    /// strictly within synchronous calls (never across `.await`, rule 27).
    pub bins: Option<&'c RefCell<crate::test_bins::BinServer<'a, 'h, 'l, 'p, 's, 'n>>>,
    /// Whether this suite exposes `CARGO_BIN_EXE_*` (integration tests and benchmarks only).
    pub expose_bins: bool,
    /// Per-suite validated `Roots<'a>` populated by [`EntryCheck::refusal`] and consumed here
    /// synchronously before spawning (never held across `.await`, rule 27).
    pub roots_cache: &'c RefCell<RootsCache<'a>>,
    /// Encoded `__BLAZE_GRANTS` wire string injected into each spawned test process when grants
    /// are specified or a remote checkout is tested (`None` falls back to deny-all `"1:"` for
    /// checkouts under `.blaze/remote-checkouts`).
    pub grants_wire: Option<&'c str>,
}

/// Formats the D177 `__BLAZE_PROVIDER` environment value (`1:<64-hex-seed>:os`) for a harnessed
/// test, deriving the 32-byte seed purely from the test's item key (covered by `TestId`, rule 21)
/// while keeping wall clock on `:os` so `SystemTime::now()` remains `NotKept::Clock`.
fn format_test_provider<'a>(test: LibKey) -> Covariant<'a, cap::String> using alloc: Alloc<'a> {
    let seed = ContentId::of("blaze test provider seed 1", &test.0.0).0;
    let mut out = Covariant::new(cap::String::with_capacity(2 + 64 + 3), alloc);
    out.push_str("1:");
    out.push_str(blaze_hex::encode_array_str(&seed, &mut [0; 64]));
    out.push_str(":os");
    out
}

/// Adapt the process launcher's managed profile at its API boundary.
#[cfg(any(target_os = "macos", test))]
fn base_profile<'a, 's>(temp: &'s str, control: Option<&'s str>, alloc: Alloc<'a>) -> Result<Covariant<'a, cap::String>, blaze_run::child::ChildError<'s>> {
    let profile = blaze_run::child::seatbelt(temp, control, alloc)?;
    with alloc = alloc { Ok(Covariant::new(cap::String::from_str(profile.as_str()), alloc)) }
}

/// The test profile with the one grant a native image needs: `dlopen` maps `<store>/<64 hex>`
/// executable, which `(deny default)` refuses (blaze-launch-rt native_lib.rs, step 2). That one
/// file, by its literal path, nothing else: it is the parent's own record, named by its key.
#[cfg(any(target_os = "macos", test))]
fn with_native<'a>(mut profile: Covariant<'a, cap::String>, store: &str, native: Option<crate::engine_native::NativeSend<'_>>) -> Result<Covariant<'a, cap::String>, OneError> {
    let Some(send) = native else { return Ok(profile) };
    if store.contains(['"', '\\', '\n']) || !send.hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(OneError::Profile { why: Box::from("the native library's path holds a quote, a backslash or a line break, which a profile string cannot hold") });
    }
    let owner = profile.get().1;
    with alloc = owner {
        profile.push_str("(allow file-map-executable (literal \"");
        profile.push_str(store);
        profile.push_str("/");
        profile.push_str(send.hex);
        profile.push_str("\"))\n");
    }
    Ok(profile)
}

/// Grants explicit read-only Seatbelt access to a materialized `BZEX01` warm-boot image so
/// spawned helper binaries (`CARGO_BIN_EXE_*`) can open and read-only `mmap` the warm slab.
#[cfg(any(target_os = "macos", test))]
fn with_boot_image<'a>(mut profile: Covariant<'a, cap::String>, image_path: &str) -> Result<Covariant<'a, cap::String>, OneError> {
    if image_path.contains(['"', '\\', '\n']) {
        return Err(OneError::Profile {
            why: Box::from("the warm-boot image's path holds a quote, a backslash or a line break, which a profile string cannot hold"),
        });
    }
    let owner = profile.get().1;
    with alloc = owner {
        profile.push_str("(allow file-read-data file-read-metadata (literal \"");
        profile.push_str(image_path);
        profile.push_str("\"))\n");
    }
    Ok(profile)
}

/// Allows the launcher to create the single per-row marker beside `stderr-<row>`.
#[cfg(any(target_os = "macos", test))]
fn with_unwound<'a>(mut profile: Covariant<'a, cap::String>, unwound: Option<&str>) -> Result<Covariant<'a, cap::String>, OneError> {
    let Some(path) = unwound else { return Ok(profile) };
    if path.contains(['"', '\\', '\n']) {
        return Err(OneError::Profile { why: Box::from("the unwind marker's path holds a quote, a backslash or a line break, which a profile string cannot hold") });
    }
    let owner = profile.get().1;
    with alloc = owner {
        profile.push_str("(allow file-write* (literal \"");
        profile.push_str(path);
        profile.push_str("\"))\n");
    }
    Ok(profile)
}

impl RunOne for Launched<'_, '_, '_, '_, '_, '_, '_, '_> {
    async fn run(&self, row: u32, budget: Nanos, output: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
        let frame = Frame::new(bstd::mem::Tag::Other).map_err(OneError::Frame)?;
        let suite_dir = self.temps.get_or_create(self.cx, &frame)?;
        let name = blaze_own::text::format(&frame, core::format_args!("stderr-{row}"));
        let path = Path::new(name.as_str()).map_err(OneError::Path)?;
        let unwound_name = blaze_own::text::format(&frame, core::format_args!("unwound-{row}"));
        let unwound_path = Path::new(unwound_name.as_str()).map_err(OneError::Path)?;
        #[cfg(target_os = "macos")]
        let clear_marker = || suite_dir.remove(self.cx, &unwound_path, Durable::No);
        // A retry must not accept a previous run's evidence if the launcher never opens the sink.
        #[cfg(target_os = "macos")]
        clear_marker().map_err(OneError::Capture)?;
        // The parent owns this file beside the child's writable directory. A child cannot
        // replace the evidence. Quiet tests create no file.
        let prefix = GuardedVec::new_in(frame.arena().alloc());
        let mut stderr = StderrCapture { dir: suite_dir, path, prefix, spilled: false, bytes: 0 };
        let result = self.run_captured(row, budget, output, signals, suite_dir, &mut stderr, &unwound_path, &frame).await;
        let removed = if stderr.spilled { stderr.dir.remove(self.cx, &stderr.path, Durable::No) } else { Ok(()) };
        #[cfg(target_os = "macos")]
        let removed = removed.and(clear_marker());
        // The run's own error first: a `?` on the removal before it dropped `result`.
        match result {
            Ok(outcome) => {
                removed.map_err(OneError::Capture)?;
                Ok(outcome)
            }
            Err(error) => {
                if let Err(why) = removed {
                    bstd::error::ignored(why, Ignore::CaptureAfterFailure);
                }
                Err(error)
            }
        }
    }
}

/// The result record has a bounded tail. A live signal diagnostic also needs the complete
/// byte stream from descriptor 2, including non-UTF-8 output and anything before that tail.
struct StderrCapture<'d> {
    dir: &'d Dir<ReadWrite>,
    path: Path,
    prefix: GuardedVec<'d, u8>,
    spilled: bool,
    bytes: u64,
}

impl StderrCapture<'_> {
    fn push(&mut self, cx: &Cx, bytes: &[u8]) -> Result<(), OneError> {
        let end = self.bytes.checked_add(bytes.len().widen_to::<u64>()).ok_or_else(|| OneError::CaptureBounds)?;
        if !self.spilled && end <= OUTPUT_CAP.widen_to::<u64>() {
            self.prefix.extend_from_slice(bytes);
        } else {
            let file = if self.spilled {
                self.dir.open(cx, &self.path)
            } else {
                self.dir.create(cx, &self.path)
            }.map_err(OneError::Capture)?;
            self.spilled = true;
            let at = self.bytes - self.prefix.len().widen_to::<u64>();
            let wrote = file.write_at(cx, at, bytes, Durable::No);
            file.close(cx, Durable::No).map_err(OneError::Capture)?;
            wrote.map_err(OneError::Capture)?;
        }
        self.bytes = end;
        Ok(())
    }

    fn print(&self, cx: &Cx, err: &bstd::out::Out) -> Result<(), OneError> {
        err.write_all(cx, self.prefix.as_slice()).map_err(OneError::Diagnostic)?;
        if !self.spilled {
            return Ok(());
        }
        let file = self.dir.open_read(cx, &self.path).map_err(OneError::Capture)?;
        let mut chunk = [0; 16 * 1024];
        let mut at = 0;
        let spilled = self.bytes - self.prefix.len().widen_to::<u64>();
        while at < spilled {
            let n = file.read_into(&mut chunk, at).wait(cx).map_err(OneError::Capture)?;
            if n == 0 {
                return Err(OneError::ShortCapture { read: self.prefix.len().widen_to::<u64>() + at, written: self.bytes });
            }
            let bytes = chunk.get(..n).ok_or_else(|| OneError::CaptureBounds)?;
            at = at.checked_add(n.widen_to::<u64>()).filter(|&end| end <= spilled).ok_or_else(|| OneError::CaptureBounds)?;
            err.write_all(cx, bytes).map_err(OneError::Diagnostic)?;
        }
        Ok(())
    }

    /// Reads the last `min(self.bytes, OUTPUT_CAP)` bytes of captured stderr for panic message
    /// extraction after the child has exited and pipes have been drained.
    fn tail_bytes<'a>(&self, cx: &Cx, alloc: Alloc<'a>) -> Result<Scratch<'a, u8>, OneError> {
        let want_u64 = self.bytes.min(OUTPUT_CAP.widen_to::<u64>());
        let want = usize::try_from(want_u64).map_err(|_| OneError::CaptureBounds)?;
        let mut buf = with alloc = alloc { Scratch::with_capacity(want) };
        if !self.spilled {
            let start = self.prefix.len().checked_sub(want).ok_or_else(|| OneError::CaptureBounds)?;
            with alloc = alloc { buf.extend_from_slice(self.prefix.get(start..).ok_or_else(|| OneError::CaptureBounds)?); }
            return Ok(buf);
        }
        let prefix_len_u64 = self.prefix.len().widen_to::<u64>();
        let start = self.bytes.saturating_sub(want_u64);
        let mut file_off = 0u64;
        if start < prefix_len_u64 {
            let prefix_start = usize::try_from(start).map_err(|_| OneError::CaptureBounds)?;
            with alloc = alloc { buf.extend_from_slice(self.prefix.get(prefix_start..).ok_or_else(|| OneError::CaptureBounds)?); }
        } else {
            file_off = start - prefix_len_u64;
        }
        let remain = want.saturating_sub(buf.len());
        if remain == 0 {
            return Ok(buf);
        }
        let file = self.dir.open_read(cx, &self.path).map_err(OneError::Capture)?;
        let mut chunk = [0u8; 16 * 1024];
        let mut read = 0usize;
        while read < remain {
            let take = (remain - read).min(chunk.len());
            let slice = chunk.get_mut(..take).ok_or_else(|| OneError::CaptureBounds)?;
            let off = file_off.checked_add(read.widen_to::<u64>()).ok_or_else(|| OneError::CaptureBounds)?;
            let n = file.read_into(slice, off).wait(cx).map_err(OneError::Capture)?;
            if n == 0 {
                return Err(OneError::ShortCapture { read: prefix_len_u64.checked_add(off).ok_or_else(|| OneError::CaptureBounds)?, written: self.bytes });
            }
            with alloc = alloc { buf.extend_from_slice(slice.get(..n).ok_or_else(|| OneError::CaptureBounds)?); }
            read += n;
        }
        Ok(buf)
    }
}

struct FirstCall {
    symbol: Symbol,
    elapsed: Duration,
    // Includes any static data this function needed before publication.
    made: usize,
    found: usize,
    unkeyed: usize,
}

/// On macOS (XNU `killpg1`), signalling a process group (`kill(-pgid, sig)`) returns `EPERM`
/// (`os error 1`) instead of `ESRCH` when the group's sole remaining member is an unreaped zombie
/// leader (zero live processes remain in the group).
fn is_macos_group_eperm(error: &ProcError, step: RunStep) -> bool {
    cfg!(target_os = "macos")
        && error.step == step
        && matches!(error.fault, RunFault::Host { os: 1, .. })
}

/// Result of stopping a test child whose own process group may already have exited.
enum Stopped<L> {
    /// Already exited before `kill()` was needed (reaped with its actual exit status).
    Exited { exit: Exit, left: L },
    /// Killed by `SIGKILL` (its whole process group) and reaped.
    Killed { exit: Exit, left: L },
    /// Narrow macOS TOCTOU race: the child exited to a zombie (zero live group members) between
    /// `wait(Deadline::PASSED)` and `kill(-pgid, SIGKILL)`, causing XNU to return `EPERM`;
    /// `LinkedChild::drop` already reaped the zombie.
    ZombieRace,
}

/// Classifies the outcome of `RunChild::kill()`, treating the narrow macOS zombie-pgrp `EPERM`
/// race as [`Stopped::ZombieRace`] while propagating every other host error.
fn classify_kill<L>(result: Result<bstd::procs::Reaped<L>, ProcError>) -> Result<Stopped<L>, ProcError> {
    match result {
        Ok(killed) => Ok(Stopped::Killed { exit: killed.exit, left: killed.left }),
        Err(error) if is_macos_group_eperm(&error, RunStep::Kill) => Ok(Stopped::ZombieRace),
        Err(error) => Err(error),
    }
}

/// Stops and reaps a test child without tripping over macOS XNU's `kill(-pgid, SIGKILL) -> EPERM`
/// on an already-exited zombie process-group leader. Reaps an already-exited child directly via
/// `wait(Deadline::PASSED)`, kills its process group if still running, and treats the narrow
/// macOS zombie TOCTOU `EPERM` as already reaped while still propagating every other host error.
fn stop_child<C: RunChild>(run: C) -> Result<Stopped<C::Left>, ProcError> {
    let running = match run.wait(Deadline::PASSED)? {
        Waited::Ended(reaped) => return Ok(Stopped::Exited { exit: reaped.exit, left: reaped.left }),
        Waited::Running(running) => running,
    };
    classify_kill(running.kill())
}

/// Stops `run` after its test failed in blaze with `error`, and gives `error` back to be
/// returned: a refused stop is ignored by name ([`Ignore::StopAfterFailure`]), never returned
/// in the failure's place (`stop_child(run)?; return Err(error)` dropped `error`).
fn stop_after<C: RunChild, #[blaze::linear] E>(run: C, error: E) -> E {
    if let Err(why) = stop_child(run) {
        bstd::error::ignored(why, Ignore::StopAfterFailure);
    }
    error
}

/// Inputs understood by the single-use Windows launcher. The spawner supplies its
/// private handles and the sandbox owns the temporary environment variables.
#[cfg(any(test, all(windows, target_arch = "aarch64")))]
struct WindowsTest<'f> {
    dir: String<&'f Frame>,
    entry: String<&'f Frame>,
}

#[cfg(any(test, all(windows, target_arch = "aarch64")))]
impl<'f> WindowsTest<'f> {
    fn new(temp: &str, head: blaze_ladder::run::special::StartHead, frame: &'f Frame) -> Result<Self, OneError> {
        use blaze_hex::Hex;
        use blaze_ladder::run::special::{EntryForm, GuestPersonality};
        let mode = match head.line.form {
            EntryForm::Unit => "tu",
            EntryForm::CMain => "tc",
            EntryForm::Hosted | EntryForm::Comptime => return Err(OneError::Profile { why: Box::from("unsupported Windows test entry") }),
        };
        let Some(GuestPersonality::RustArm64SehV1(personality)) = head.personality else {
            return Err(OneError::Profile { why: Box::from("Windows tests require the ARM64 Rust unwind personality") });
        };
        if personality == head.line.symbol {
            return Err(OneError::Profile { why: Box::from("the Windows test entry and unwind personality must be distinct") });
        }
        let dir = crate::engine_start::windows_run::confined_dir(temp, frame)
            .ok_or_else(|| OneError::Profile { why: Box::from("the Windows test directory must be a local absolute path") })?;
        let entry = bstd::mem::format_in!(frame, "v1:{mode}:{}:{}", Hex(&head.line.symbol.0), Hex(&personality.0));
        Ok(Self { dir, entry })
    }

    fn env(&self) -> [(&'static str, &str); 1] {
        [(blaze_launch::WINDOWS_ENTRY_VAR, self.entry.as_str())]
    }
}

/// One terminal frame is required even for status zero. A test calling `process::exit`
/// directly cannot claim a return or an unwind by selecting the launcher's exit status.
#[cfg(any(test, all(windows, target_arch = "aarch64")))]
#[derive(Default)]
struct WindowsReport(Option<blaze_launch::wire::run::WindowsTestOutcome>);

#[cfg(any(test, all(windows, target_arch = "aarch64")))]
impl WindowsReport {
    /// False leaves a regular lazy-code request for `Needs::serve`.
    fn receive(&mut self, frame: &[u8]) -> Result<bool, OneError> {
        if self.0.is_some() {
            return Err(OneError::WindowsReport);
        }
        self.0 = blaze_launch::wire::run::WindowsTestOutcome::decode(frame);
        Ok(self.0.is_some())
    }

    fn confirm(&self, ended: How, complete: bool) -> How {
        use blaze_launch::wire::run::WindowsTestOutcome;
        let code = match ended {
            How::Reported(Said::Returned) => 0,
            How::NoReport { code, torn: 0 } => code,
            _ => return ended,
        };
        if complete && let Some(report) = self.0 && code == report.status() {
            match report {
                WindowsTestOutcome::Returned(0) => return How::Reported(Said::Returned),
                WindowsTestOutcome::Panicked => return How::Reported(Said::Panicked { at: None }),
                WindowsTestOutcome::Returned(_) => {}
            }
        }
        How::NoReport { code, torn: 0 }
    }
}

#[cfg(test)]
mod windows_test_launch {
    use super::*;
    use blaze_code::record::Symbol as CodeSymbol;
    use blaze_ladder::run::special::{EntryForm, EntryLine, GuestPersonality, StartHead};
    use blaze_launch::wire::run::WindowsTestOutcome::{Panicked, Returned};
    use bstd::test::{assert_err, expect_ok};

    #[test]
    fn windows_test_passes_only_the_typed_entry_and_a_local_directory() {
        let frame = expect_ok(Frame::with_reserve(1 << 16, bstd::mem::Tag::Other));
        let mut head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol([0xab; 32]) },
            personality: Some(GuestPersonality::RustArm64SehV1(CodeSymbol([0x12; 32]))),
        };
        let temp = r"D:\Blaze Home/test/tmp/1/2";
        for (form, mode) in [(EntryForm::Unit, "tu"), (EntryForm::CMain, "tc")] {
            head.line.form = form;
            let launch = expect_ok(WindowsTest::new(temp, head, &frame));
            let expected = bstd::mem::format_in!(&frame, "v1:{mode}:{}:{}",
                "abababababababababababababababababababababababababababababababab",
                "1212121212121212121212121212121212121212121212121212121212121212");
            assert_eq!(launch.dir.as_str(), r"D:\Blaze Home\test\tmp\1\2");
            assert_eq!(launch.env(), [(blaze_launch::WINDOWS_ENTRY_VAR, expected.as_str())]);
        }
        for bad in ["tmp", r"\\server\share\tmp", "C:/store/../tmp"] {
            assert_err(WindowsTest::new(bad, head, &frame));
        }
        for form in [EntryForm::Hosted, EntryForm::Comptime] {
            head.line.form = form;
            assert_err(WindowsTest::new(temp, head, &frame));
        }
        head.line.form = EntryForm::Unit;
        head.personality = None;
        assert_err(WindowsTest::new(temp, head, &frame));
        head.personality = Some(GuestPersonality::Routine(CodeSymbol([0x12; 32])));
        assert_err(WindowsTest::new(temp, head, &frame));
        head.personality = Some(GuestPersonality::RustArm64SehV1(head.line.symbol));
        assert_err(WindowsTest::new(temp, head, &frame));
    }

    #[test]
    fn windows_test_requires_one_final_report_and_a_matching_exit() {
        let mut report = WindowsReport::default();
        let raw = |code| child_outcome(Exit::Exited(code));
        let missing = |code| How::NoReport { code, torn: 0 };
        assert!(!expect_ok(report.receive(b"ordinary code request")));
        assert_eq!(report.confirm(raw(0), true), missing(0));
        assert_eq!(report.confirm(raw(101), true), missing(101));
        assert!(expect_ok(report.receive(&Panicked.frame())));
        assert_eq!(report.confirm(raw(101), true), How::Reported(Said::Panicked { at: None }));
        assert_eq!(report.confirm(raw(101), false), missing(101));
        assert_eq!(report.confirm(raw(0), true), missing(0));
        assert_err(report.receive(&Panicked.frame()));
        assert_err(report.receive(b"unexpected request after completion"));
        let mut returned = WindowsReport::default();
        assert!(expect_ok(returned.receive(&Returned(0).frame())));
        assert_eq!(returned.confirm(raw(0), true), How::Reported(Said::Returned));
        assert_eq!(returned.confirm(raw(0), false), missing(0));
        assert_eq!(returned.confirm(raw(0x100), true), missing(0x100));
        let timeout = How::TimedOut { after: Nanos(100) };
        assert_eq!(returned.confirm(timeout, true), timeout);
        let mut failed = WindowsReport::default();
        assert!(expect_ok(failed.receive(&Returned(101).frame())));
        assert_eq!(failed.confirm(raw(101), true), missing(101));
    }
}

impl<'c> Launched<'c, '_, '_, '_, '_, '_, '_, '_> {
    fn pump_prefetch(&self, roots: &Roots<'_>, demanded: Option<[u8; 32]>) -> Result<(), OneError> {
        // Take ownership across relay callbacks. A nested pump can serve demand
        // without borrowing or opening the same speculative slot a second time.
        let Some(mut state) = self.prefetch.take() else { return Ok(()) };
        if let Some(symbol) = demanded {
            state.on_demanded_ready(self, symbol)?;
        }
        // A relay error can concern any child because ask() pumps the shared pool.
        // Drop all speculative waiters on failure and return the error to demand.
        state.drain(self)?;
        state.refill(self, roots)?;
        self.prefetch.set(Some(state));
        Ok(())
    }

    /// Unified suite-cached test execution path for BOTH `Codes::Serial` (`self.codes.is_none()`)
    /// and `Codes::Pooled` (`self.codes.is_some()`):
    /// - Cache hits (`SuiteCache` RAM / CAS store) answer immediately on the command thread with
    ///   zero worker round-trip (preserving warm cache speed and lazy-native incremental caching).
    /// - Under `Codes::Pooled`, cold misses dispatch to off-thread `CodePool` workers in parallel
    ///   via `CodeRelay` (deduplicating in-flight symbols across children and suites), parking
    ///   this child with its execution allowance paused until the worker finishes.
    #[expect(clippy::too_many_arguments, reason = "runs one sandboxed test child with its suite dir, unwind marker, and captures")]
    async fn run_captured(&self, row: u32, budget: Nanos, output: &mut Output<'_>, signals: &Signals, suite_dir: &Dir<ReadWrite>, stderr: &mut StderrCapture<'_>, unwound_path: &Path, frame: &Frame) -> Result<RunOutcome, OneError> {
        use suite_cache::{ChildAnswer, ChildResolver, ChildSent, CrossSuiteVerdict, NeedCode, RetryDecision};

        let cx = self.cx;
        let record = test_row(self.tests, row)?;
        let test = record.key;
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        // 1. Per-test temporary folder.
        let name = blaze_own::text::format(frame, core::format_args!("{row}"));
        let named = Path::new(name.as_str()).map_err(OneError::Path)?;
        suite_dir.make_dir(cx, &named, Durable::No).map_err(OneError::Temp)?;
        let temp = blaze_own::text::format(frame, core::format_args!("{}/{row}", self.temp));
        // 2. Per-test roots rooted into the suite's single shared walk (reusing validated roots
        // from `EntryCheck::refusal` so `entry_roots` runs once per test, never twice).
        let exports = self.native.map_or(&[][..], |send| send.items);
        signals.begin(Doing::Roots);
        let cached_roots = self.roots_cache.borrow_mut().take(row);
        let roots = match cached_roots {
            Some(roots) => roots,
            None => entry_roots(self.tests.harnessed(), self.names, test, exports, self.builder, self.tables, self.cache_alloc)
                .map_err(|why| OneError::Parent(ParentError::Roots(why)))?,
        };
        let head = roots.head();
        let test_entry = {
            let mut sc = self.suite_cache.borrow_mut();
            match sc.root_test(&roots) {
                Ok(entry_sym) => entry_sym,
                Err(cause) => return Err(test_parent_error_places(&mut *sc, cause)),
            }
        };
        let mut codes_guard = FlushCodes {
            codes: Some(HomeCodeStore::new(self.lent)), suite_cache: self.suite_cache, cx, symbol: test_entry,
        };
        let codes = codes_guard.codes.as_mut().ok_or_else(|| OneError::PrefetchState { suite: self.suite, missing: "active code store" })?;
        // Its place in the relay, opened for this run and told its end however the run ends (D194).
        let child = Child(self.child_base.checked_add(bstd::int::idx(row)).ok_or_else(|| OneError::NoRow { row })?);
        let _asking = match self.codes {
            Some(code) => Some(code.asker(child).map_err(multi_suite_one_error)?),
            None => None,
        };
        let code_mode = if self.codes.is_some() { Codes::Pooled } else { Codes::Serial };
        let mut needs = Needs::new(alloc);
        let mut child_sent = ChildSent::new(alloc);
        let mut ahead = run_parent::wire_out(alloc);
        let mut tally = run_parent::Tally::default();
        // Eager native library first, before any `Declare`, when the image carries C initializers,
        // shadows a pure libc symbol, or runs an unharnessed custom test. Otherwise arm lazy
        // delivery so pure tests never load the dylib and remain cacheable.
        let eager_native = self.native.map_or(false, |send| {
            send.load_mode == crate::engine_native::NativeLoadMode::Eager || !self.tests.harnessed()
        });
        let (mut keep, mut keep_detail): (Result<(), NotKept>, Option<Covariant<'static, cap::String>>) = if TestHost::THIS == TestHost::WindowsArm64 {
            // The restricted child reports completion but has no dependency tracer.
            (Err(NotKept::Untraced), None)
        } else if !self.tests.harnessed() {
            (Err(NotKept::Untraced), Some(with alloc = self.tables { Covariant::new(cap::String::from_str("custom harness"), self.tables) }))
        } else if eager_native {
            (Err(NotKept::Foreign), Some(with alloc = self.tables { Covariant::new(cap::String::from_str("eager native image"), self.tables) }))
        } else {
            (Ok(()), None)
        };
        // A process test that confines its own child (macOS forbids a second seatbelt inside
        // one: `sandbox_apply` is refused EPERM) runs outside the runner's, decided here from
        // its declared kind before it starts; its pass is never kept ([`confines_itself`]).
        #[cfg(target_os = "macos")]
        let own_sandbox = confines_itself(&self.tests, row)?;
        #[cfg(target_os = "macos")]
        if own_sandbox {
            keep = Err(NotKept::Unsandboxed);
            keep_detail = None;
        }
        let can_boot = cfg!(target_arch = "aarch64")
            && TestHost::THIS.unix_sandbox()
            && self.boot.visible
            && may_load_test_image(keep, head.line.form);
        let probe = if can_boot {
            let geom = crate::boot_image::Geometry::for_host().map_err(OneError::BootImage)?;
            let key = crate::boot_image::ImageKey::for_test(
                &self.boot.certificate, self.suite_cert, head, geom, self.builder.isa,
                self.native.map(|send| send.library.0),
            );
            Some((key, geom))
        } else {
            None
        };
        let mut boot_path = None;
        let mut boot_digest = None;
        let warm_image = if let Some((key, geom)) = probe {
            crate::boot_image::load_warm_image(
                cx, self.boot.records_dir(cx, frame)?, self.lent, key, head, geom,
            ).map_err(OneError::BootImage)?
        } else {
            None
        };
        if let Some(image) = warm_image {
            if !self.suite_cache.borrow_mut().seed_boot_frontier(image.frontier, alloc).map_err(OneError::Parent)? {
                return Err(OneError::BootImage(crate::boot_image::BootImageError::BadSection {
                    what: "invalid BZBF01 test frontier",
                }));
            }
            needs.load_boot_image_head(&image.view).map_err(OneError::Parent)?;
            child_sent.mark_boot_image(&image.view, 0);
            let digest = blaze_own::text::format(frame, core::format_args!("{}", blaze_hex::Hex(&image.record.0.0)));
            boot_path = Some(blaze_own::text::format(frame, core::format_args!("{}/{}", self.boot.path, digest.as_str())));
            boot_digest = Some(digest);
            with alloc = self.cache_alloc { self.boot.roots.borrow_mut().push(image.root); }
        }
        let boot_image_hit = boot_path.is_some();
        // The slab owns initial slot numbering and its personality. Native words on a hit
        // must reuse these slots before allocating any additional ones.
        if let Some(send) = self.native {
            if eager_native {
                let told = if boot_image_hit {
                    needs.tell_native_lazy(send.library, send.words, &mut ahead)
                } else {
                    needs.tell_native(send.library, send.words, &mut ahead)
                };
                if let Err(cause) = told {
                    return Err(test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause));
                }
            } else {
                needs.arm_lazy_native(send.library, send.words);
            }
        }
        if !boot_image_hit {
            if let Err(cause) = needs.name_personality(head.personality, &mut ahead) {
                return Err(test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause));
            }
        }
        let mut entered_fns: Scratch<'_, crate::test_cache::EnteredFn<'_>> = with alloc = self.cache_alloc { Scratch::new() };
        // If this test is already impure at launch (eager native C image or custom harness), batch
        // pre-publish the suite's warm functions into `ahead` before spawning.
        //
        // Pure tests (`keep.is_ok()`) intentionally NEVER receive pre-published warm functions
        // (not even pure `CodeClass::Toolchain` / closed functions): pure tests derive their
        // `entered_fns` set — and therefore their `BZTR` `Address` and `Postings` asks — from the
        // child's demand-driven `Up::Need` stream. Pre-publishing any function would suppress its
        // `Up::Need` and make `entered_fns` depend on sibling test execution order (`warm_order`),
        // violating Rule 25 determinism and breaking `Effect::Look` undo-cache and flakiness
        // address matching (and for impure functions, bypassing per-test `NotKept` tracking).
        // The Windows bridge closes when its last requested code has run. Sending
        // unsolicited records could race the terminal report or the guest's exit.
        let warm = TestHost::THIS.unix_sandbox();
        if warm && keep.is_err() && !boot_image_hit {
            let prep = self.suite_cache.borrow().prepublish_warm(
                test_entry,
                head,
                &mut child_sent,
                &mut needs,
                &mut ahead,
                &mut tally,
                alloc,
            );
            if let Err(cause) = prep {
                return Err(test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause));
            }
        }
        let line = head.line;
        let entry = blaze_own::text::format(frame, core::format_args!("{line}"));
        // 3. Environment.
        let package = self.place.vars;
        // Borrow `self.bins` strictly synchronously here to materialize per-row read-only stubs
        // (`owner=<suite>:<row>` inside the read-only sidecar — zero extra guest env vars!) and
        // snapshot `CARGO_BIN_EXE_*` into `frame` (never across `.await`, rule 27).
        let mut bin_env_pairs = with alloc = alloc { Scratch::new() };
        let mut bin_map_text = None;
        let mut bin_dir_text: Option<String<&Frame>> = None;
        #[cfg(target_os = "linux")]
        let mut bin_sock_dir_text: Option<String<&Frame>> = None;
        #[cfg(target_os = "linux")]
        let mut bin_extent_dir_text: Option<String<&Frame>> = None;
        #[cfg(target_os = "macos")]
        let mut bin_socket_text: Option<String<&Frame>> = None;
        #[cfg(target_os = "macos")]
        let mut bin_natives: Scratch<'_, crate::engine_native::NativeSend<'_>> = with alloc = alloc { Scratch::new() };
        #[cfg(target_os = "macos")]
        let mut bin_boot_images: Scratch<'_, &str> = with alloc = alloc { Scratch::new() };
        let mut _row_stubs = None;
        if let Some(bins_cell) = self.bins.filter(|_| self.expose_bins) {
            let bins_ref = bins_cell.borrow();
            if let Some(prepared) = bins_ref
                .prepare_row_stubs(cx, self.package, self.suite.0, row, frame, alloc)
                .map_err(OneError::Bins)?
            {
                bin_env_pairs = prepared.env_pairs;
                bin_map_text = prepared.bin_map;
                bin_dir_text = Some(String::from_str_in(prepared.guard.dir_str(), frame));
                #[cfg(target_os = "linux")]
                {
                    bin_sock_dir_text = Some(String::from_str_in(bins_ref.sock_dir(), frame));
                    bin_extent_dir_text = Some(String::from_str_in(bins_ref.extent_dir(), frame));
                }
                #[cfg(target_os = "macos")]
                {
                    bin_socket_text = Some(String::from_str_in(bins_ref.socket_path(), frame));
                    with alloc = alloc { bin_natives.extend_from_slice(bins_ref.bin_natives()); }
                    with alloc = alloc { bin_boot_images.extend_from_slice(prepared.boot_images.as_slice()); }
                }
                _row_stubs = Some(prepared.guard);
            }
        }
        // Keep the backing strings alive through the launch environment's drop.
        let provider_val;
        let lazy_native = self.native.filter(|_| !eager_native).map(|send| blaze_own::text::format(frame, core::format_args!("lazy:{}", send.hex)));
        #[cfg(not(all(windows, target_arch = "aarch64")))]
        let protocol = CompletionProtocol::ACTIVE;
        #[cfg(target_os = "macos")]
        let unwound_full = self.tests.harnessed().then(|| blaze_own::text::format(frame, core::format_args!("{}/unwound-{row}", self.temp)));
        #[cfg(target_os = "macos")]
        let launch_target = unwound_full.as_ref().map(|path| protocol.launch_target(path.as_str(), frame));
        let mut vars = GuardedVec::with_capacity_in(self.env.len() + self.place.vars.len() + 16, alloc);
        if TestHost::THIS.unix_sandbox() {
            vars.push(("TMPDIR", temp.as_str()));
            vars.extend_from_slice(self.place.vars);
            vars.extend_from_slice(bin_env_pairs.as_slice());
            let effective_grants = self.grants_wire.or_else(|| {
                self.place
                    .checkout
                    .contains(crate::remote_checkout::REMOTE_CHECKOUTS)
                    .then_some("1:")
            });
            let command = self.env.iter().copied().filter(|(name, _)| {
                *name != "TMPDIR"
                    && *name != "__BLAZE_PROVIDER"
                    && (effective_grants.is_none() || *name != crate::grant_spec::VAR)
                    && package.binary_search_by(|(set, _)| set.cmp(name)).is_err()
                    && !bin_env_pairs.iter().any(|(set, _)| set == name)
            });
            run_parent::launch_env(command, self.store, entry.as_str(), None, &mut vars);
            if let (Some(path), Some(digest)) = (&boot_path, &boot_digest) {
                vars.push((blaze_launch::WARM_BOOT_IMAGE_ENV, path.as_str()));
                vars.push((blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV, digest.as_str()));
                #[cfg(target_os = "macos")]
                {
                    with alloc = alloc { bin_boot_images.push(path.as_str()); }
                }
            }
            // D177: give every harnessed test a deterministic provider seed derived solely from its
            // item key (covered by `TestId`, rule 21) while leaving wall time on `:os` so `HashMap` /
            // `RandomState` stays deterministic and cacheable without masking wall-clock reads.
            if self.tests.harnessed() {
                provider_val = with alloc = alloc { format_test_provider(test) };
                vars.push(("__BLAZE_PROVIDER", provider_val.as_str()));
            }
            if let Some(wire) = effective_grants {
                vars.push((crate::grant_spec::VAR, wire));
            }
            if let Some(send) = self.native {
                let value = lazy_native.as_ref().map_or(send.hex, |s| s.as_str());
                vars.push(("BLAZE_LAUNCH_NATIVE", value));
            }
            if let Some(map) = bin_map_text.as_ref() {
                vars.push(("BLAZE_LAUNCH_BIN_MAP", map.as_str()));
            }
            // D96 (3): the test's compiled-in `env!("CARGO_MANIFEST_DIR")` is `/workspace/<dir>`;
            // the launcher serves `/workspace` from this checkout, so a path built from it opens the
            // package's file and no key holds the machine's path.
            vars.push(("BLAZE_LAUNCH_WORKSPACE", self.place.checkout));
        }
        #[cfg(target_os = "macos")]
        if let Some(target) = launch_target.as_ref() {
            vars.push((sandbox::VAR_UNWOUND_FILE, target.as_str()));
        }
        #[cfg(target_os = "linux")]
        let linux_sandbox = {
            let plan = sandbox::LinuxSandboxPlan::prepare(
                sandbox::LinuxSandboxInputs {
                    temp: temp.as_str(),
                    store: self.store,
                    launcher: self.launcher,
                    cwd: self.place.dir,
                    bins_dir: bin_dir_text.as_ref().map(|s| s.as_str()),
                    bins_sock_dir: bin_sock_dir_text.as_ref().map(|s| s.as_str()),
                    bins_extent_dir: bin_extent_dir_text.as_ref().map(|s| s.as_str()),
                    native_hex: self.native.map(|send| send.hex),
                    harnessed: self.tests.harnessed(),
                },
                frame,
            ).map_err(|sandbox::SandboxError { why }| OneError::Profile { why })?;
            vars.extend(plan.env());
            plan
        };
        #[cfg(not(target_os = "linux"))]
        let _ = &bin_dir_text;
        // 4. Sandbox + spawn.
        #[cfg(target_os = "macos")]
        let Started { child: mut run, pipes: given } = if own_sandbox {
            let spec = RunSpec { program: self.launcher, arg0: None, args: self.args, env: vars.as_slice(), dir: self.place.dir, streams: Streams::PIPED, own_group: true, parent_death: ParentDeath::STRONGEST };
            signals.begin(Doing::Starting);
            self.spawner.start_served(cx, &spec).map_err(OneError::Start)?
        } else {
            let profile = seatbelt_profile(
                temp.as_str(),
                self.store,
                self.native,
                unwound_full.as_ref().map(|s| s.as_str()),
                bin_socket_text.as_ref().map(|s| s.as_str()),
                bin_natives.as_slice(),
                bin_boot_images.as_slice(),
                frame,
                alloc,
            )?;
            let args = with alloc = alloc {
                let mut args = Scratch::with_capacity(self.args.len() + 3);
                args.extend_from_slice(&["-p", profile.as_str(), self.launcher]);
                args.extend_from_slice(self.args);
                args
            };
            let spec = RunSpec { program: SANDBOX_EXEC, arg0: None, args: args.as_slice(), env: vars.as_slice(), dir: self.place.dir, streams: Streams::PIPED, own_group: true, parent_death: ParentDeath::STRONGEST };
            signals.begin(Doing::Starting);
            self.spawner.start_served(cx, &spec).map_err(OneError::Start)?
        };
        #[cfg(target_os = "linux")]
        let (Started { child: mut run, pipes: given }, mut unwound_channel) = {
            let spec = RunSpec { program: self.launcher, arg0: None, args: self.args, env: vars.as_slice(), dir: self.place.dir, streams: Streams::PIPED, own_group: true, parent_death: ParentDeath::STRONGEST };
            let sandbox = linux_sandbox.bstd_sandbox();
            signals.begin(Doing::Starting);
            self.spawner.start_served_test(cx, &spec, &sandbox).map_err(OneError::Start)?
        };
        #[cfg(all(windows, target_arch = "aarch64"))]
        let Started { child: mut run, pipes: given } = {
            // Build from the two validated inputs alone. Never forward the Unix launcher
            // environment, command arguments, workspace, store or grant variables.
            let test = WindowsTest::new(temp.as_str(), head, frame)?;
            let env = test.env();
            let spec = RunSpec {
                program: self.launcher, arg0: None, args: &[], env: &env, dir: test.dir.as_str(),
                streams: Streams::PIPED, own_group: true, parent_death: ParentDeath::STRONGEST,
            };
            signals.begin(Doing::Starting);
            self.spawner.start_served_test(cx, &spec).map_err(OneError::Start)?
        };
        #[cfg(not(any(target_os = "macos", target_os = "linux", all(windows, target_arch = "aarch64"))))]
        let Started { child: mut run, pipes: given }: Started<bstd::procs::Served> = {
            let _ = (vars, signals);
            return Err(OneError::Profile { why: Box::from("no test sandbox is built for this host") });
        };
        let started_at = run.now();
        signals.started.set(true);
        signals.progress.set(true);
        let allowance = Duration::from_nanos(budget.0);
        let mut parked_for = Duration::ZERO;
        let mut parked_guard = ParkedGuard { cache: self.suite_cache, parked: None };
        // Its code came: the inbox kept from the waiting frame on is served again, unread.
        let mut again = false;
        let stdout = given.stdout.ok_or_else(|| OneError::MissingPipe { stream: "stdout" })?;
        let stderr_pipe = given.stderr.ok_or_else(|| OneError::MissingPipe { stream: "stderr" })?;
        let mut pipes = [Some(stdout), Some(stderr_pipe)];
        let mut relay = Relay::new(GRACE);
        // The process channel receives directly into an allocator-parameterized vector.
        let mut inbox = Vec::new_in(frame);
        let mut reply = ahead;
        let mut reply_at = 0usize;
        let mut write_since: Option<Duration> = None;
        let mut open = true;
        let mut calls = with alloc = alloc { Scratch::new() };
        let mut published = 0;
        let mut service_time = Duration::ZERO;
        let mut torn = None;
        #[cfg(all(windows, target_arch = "aarch64"))]
        let mut report = WindowsReport::default();
        let child_error = |error| OneError::Loop(RunLoopError::Child(error));
        let (mut ended, mut over) = loop {
            next_turn().await;
            let _span = cx.span("blaze test: service one child's pipes, requests and deadline");
            signals.begin(Doing::Relaying);
            let before_pump = run.now();
            let mut pump_credited = false;
            if let Some(code) = self.codes {
                let drained = match code.pump() {
                    Ok(drained) => drained,
                    Err(why) => return Err(stop_after(run, multi_suite_one_error(why))),
                };
                if let Err(error) = self.pump_prefetch(&roots, None) {
                    return Err(stop_after(run, error));
                }
                let pumped = run.now().saturating_sub(before_pump);
                if drained {
                    signals.progress.set(true);
                }
                if drained || pumped >= DRAIN_EVERY {
                    signals.begin(Doing::Serving);
                    signals.add_host_nanos(pumped);
                    pump_credited = true;
                }
                // The runner's watch moves its answer's due by it (test_run.rs `answer_due`).
                let open_park = parked_guard.parked.map_or(Duration::ZERO, |park| before_pump.saturating_sub(park.since));
                signals.parked.set(u64::try_from(parked_for.saturating_add(open_park).as_nanos()).unwrap_or(u64::MAX));
                signals.parked_now.set(parked_guard.parked.is_some());
            }
            if let (Some(park), Some(code)) = (parked_guard.parked, self.codes) {
                if park.peer {
                    let done = !self.suite_cache.borrow().is_in_flight(park.row, park.epoch);
                    let checked_at = run.now();
                    let open_park = checked_at.saturating_sub(park.since);
                    if done {
                        let park_end = if pump_credited { before_pump } else { checked_at };
                        parked_for = parked_for.saturating_add(park_end.saturating_sub(park.since));
                        parked_guard.parked = None;
                        signals.parked.set(u64::try_from(parked_for.as_nanos()).unwrap_or(u64::MAX));
                        signals.parked_now.set(false);
                        signals.progress.set(true);
                        again = true;
                    } else if open_park >= CODE_WAIT {
                        parked_guard.parked = None;
                        signals.parked_now.set(false);
                        stop_child(run).map_err(child_error)?;
                        let instance = self.suite_cache.borrow().name_of(park.symbol);
                        let waited = u64::try_from(open_park.as_nanos()).unwrap_or(u64::MAX);
                        return Err(OneError::CodeLate { instance, symbol: park.symbol, waited });
                    }
                } else {
                    let answering = run.now();
                    let came = match code.answer(child, |producer, reply| {
                        let cross_suite = producer.map_or(false, |suite| suite != self.suite);
                        match reply {
                            Reply::Made(made) => {
                                let entry = made.entry.as_slice();
                                let mut sc = self.suite_cache.borrow_mut();
                                if cross_suite {
                                    match sc.verify_cross_suite_in_flight(park.row, park.epoch, entry, self.ids, alloc) {
                                        Ok(CrossSuiteVerdict::AlreadyDone) => return Came::Made,
                                        Ok(CrossSuiteVerdict::Retry) => return Came::RetrySuitePrivate,
                                        Ok(CrossSuiteVerdict::Holds) => {}
                                        Err(cause) => return Came::Failed(cause),
                                    }
                                }
                                match sc.finish_in_flight(
                                    park.row,
                                    park.epoch,
                                    entry,
                                    made.poly_artifact.as_ref(),
                                    self.ids,
                                    &mut *codes,
                                    cx,
                                    self.watch,
                                ) {
                                    Ok(()) => Came::Made,
                                    Err(cause) => Came::Failed(cause),
                                }
                            }
                            // Every asker of the key is handed the same refusal (rule 19). If
                            // another suite built and refused this shared key, retry privately
                            // under this suite's own bindings rather than attributing a foreign
                            // suite's refusal here.
                            Reply::Refused(why) => {
                                if cross_suite {
                                    Came::RetrySuitePrivate
                                } else {
                                    let refused = self.suite_cache.borrow_mut().refused_in_flight(park.row, park.epoch);
                                    match refused {
                                        Ok(()) => Came::Failed(ParentError::CodeRefused { symbol: park.symbol, why: why.for_asker() }),
                                        Err(cause) => Came::Failed(cause),
                                    }
                                }
                            }
                            Reply::Late { waited, .. } => Came::Late { waited },
                        }
                    }) {
                        Ok(came) => came,
                        Err(why) => return Err(stop_after(run, multi_suite_one_error(why))),
                    };
                    if let Some(came) = came {
                        let park_end = if pump_credited { before_pump } else { answering };
                        parked_for = parked_for.saturating_add(park_end.saturating_sub(park.since));
                        parked_guard.parked = None;
                        signals.parked.set(u64::try_from(parked_for.as_nanos()).unwrap_or(u64::MAX));
                        signals.parked_now.set(false);
                        signals.progress.set(true);
                        match came {
                            Came::Made => {
                                let elapsed = run.now().saturating_sub(answering);
                                service_time += elapsed;
                                signals.begin(Doing::Serving);
                                signals.add_host_nanos(elapsed);
                                again = true;
                            }
                            Came::RetrySuitePrivate => {
                                let decision = self
                                    .suite_cache
                                    .borrow_mut()
                                    .begin_suite_private_retry(self.suite, park.row, park.epoch, self.shared_alloc);
                                match decision {
                                    RetryDecision::AlreadyDone => {
                                        let elapsed = run.now().saturating_sub(answering);
                                        service_time += elapsed;
                                        signals.begin(Doing::Serving);
                                        signals.add_host_nanos(elapsed);
                                        again = true;
                                    }
                                    RetryDecision::WaitPeer => {
                                        let repark_at = run.now();
                                        let elapsed = repark_at.saturating_sub(answering);
                                        service_time += elapsed;
                                        signals.begin(Doing::Serving);
                                        signals.add_host_nanos(elapsed);
                                        parked_guard.parked = Some(Parked {
                                            since: repark_at,
                                            symbol: park.symbol,
                                            row: park.row,
                                            epoch: park.epoch,
                                            peer: true,
                                            private_retry: false,
                                        });
                                        signals.parked_now.set(true);
                                    }
                                    RetryDecision::Submit(job) => {
                                        if let Err(error) = code.ask(child, None, job).map_err(multi_suite_one_error) {
                                            self.suite_cache.borrow_mut().release_in_flight(park.row, park.epoch, true);
                                            return Err(stop_after(run, error));
                                        }
                                        let repark_at = run.now();
                                        let elapsed = repark_at.saturating_sub(answering);
                                        service_time += elapsed;
                                        signals.begin(Doing::Serving);
                                        signals.add_host_nanos(elapsed);
                                        parked_guard.parked = Some(Parked {
                                            since: repark_at,
                                            symbol: park.symbol,
                                            row: park.row,
                                            epoch: park.epoch,
                                            peer: false,
                                            private_retry: true,
                                        });
                                        signals.parked_now.set(true);
                                    }
                                }
                            }
                            Came::Failed(cause) => {
                                self.suite_cache.borrow_mut().release_in_flight(park.row, park.epoch, park.private_retry);
                                let error = test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause);
                                return Err(stop_after(run, error));
                            }
                            Came::Late { waited } => {
                                let mut sc = self.suite_cache.borrow_mut();
                                sc.release_in_flight(park.row, park.epoch, park.private_retry);
                                let error = OneError::CodeLate { instance: sc.name_of(park.symbol), symbol: park.symbol, waited };
                                drop(sc);
                                return Err(stop_after(run, error));
                            }
                        }
                    }
                }
            }
            let now = run.now();
            let total_parked = parked_for.saturating_add(parked_guard.parked.map_or(Duration::ZERO, |park| now.saturating_sub(park.since)));
            let until = current_until(started_at, allowance, total_parked, signals);
            if until.passed(now) {
                match stop_child(run).map_err(child_error)? {
                    Stopped::Exited { exit, left } => break (child_outcome(exit), Some(left)),
                    Stopped::Killed { left, .. } => break (How::TimedOut { after: budget }, Some(left)),
                    Stopped::ZombieRace => break (How::TimedOut { after: budget }, None),
                }
            }
            match relay.turn(now, signals.terminate(now)) {
                RelayAct::Forward => {
                    if let Err(error) = run.terminate() {
                        if is_macos_group_eperm(&error, RunStep::Terminate) {
                            match run.wait(Deadline::PASSED).map_err(child_error)? {
                                Waited::Ended(reaped) => break (child_outcome(reaped.exit), Some(reaped.left)),
                                Waited::Running(_) => return Err(child_error(error)),
                            }
                        }
                        return Err(child_error(error));
                    }
                }
                RelayAct::Kill => {
                    match stop_child(run).map_err(child_error)? {
                        Stopped::Exited { exit, left } | Stopped::Killed { exit, left } => break (child_outcome(exit), Some(left)),
                        Stopped::ZombieRace => break (How::Signal { number: 9 }, None),
                    }
                }
                RelayAct::Nothing => {}
            }
            let bound = until.min(relay.bound());
            if drain_pipes(cx, &mut pipes, output, stderr, Deadline::PASSED)? {
                signals.progress.set(true);
            }
            if open && reply_at < reply.len() {
                match flush_reply(&mut run, &mut reply, &mut reply_at, &mut write_since, until, signals) {
                    Ok(FlushOut::Done) => published = calls.len(),
                    Ok(FlushOut::Pending) => {}
                    Ok(FlushOut::Hangup) => open = false,
                    Ok(FlushOut::TimedOut) => match stop_child(run).map_err(child_error)? {
                        Stopped::Exited { exit, left } => break (child_outcome(exit), Some(left)),
                        Stopped::Killed { left, .. } => break (How::TimedOut { after: budget }, Some(left)),
                        Stopped::ZombieRace => break (How::TimedOut { after: budget }, None),
                    },
                    Err(error) => {
                        return Err(stop_after(run, error));
                    }
                }
            }
            let write_bound = write_since.map_or(Deadline::NEVER, |since| Deadline::after(since, WRITE_BOUND));
            let poll = Deadline::after(run.now(), signals.wait.replace(Duration::ZERO)).min(bound).min(write_bound);
            let mut try_recv = open && parked_guard.parked.is_none();
            let mut recv_deadline = poll;
            if open && reply_at < reply.len() {
                let ready = run.wait_ready(parked_guard.parked.is_none(), true, poll).map_err(child_error)?;
                if ready.writable {
                    match flush_reply(&mut run, &mut reply, &mut reply_at, &mut write_since, until, signals) {
                        Ok(FlushOut::Done) => published = calls.len(),
                        Ok(FlushOut::Pending) => {}
                        Ok(FlushOut::Hangup) => open = false,
                        Ok(FlushOut::TimedOut) => match stop_child(run).map_err(child_error)? {
                            Stopped::Exited { exit, left } => break (child_outcome(exit), Some(left)),
                            Stopped::Killed { left, .. } => break (How::TimedOut { after: budget }, Some(left)),
                            Stopped::ZombieRace => break (How::TimedOut { after: budget }, None),
                        },
                        Err(error) => {
                            return Err(stop_after(run, error));
                        }
                    }
                }
                try_recv = open && parked_guard.parked.is_none() && ready.readable;
                recv_deadline = Deadline::PASSED;
            }
            if try_recv {
                let got = if core::mem::take(&mut again) {
                    // Its code came: the frames kept from the waiting one on, served again.
                    Some(inbox.len())
                } else {
                    match run.recv_message(&mut inbox, blaze_launch::wire::LONGEST_FRAME, recv_deadline) {
                        Ok(Message::Whole { len }) => {
                            signals.progress.set(true);
                            Some(len)
                        }
                        Ok(Message::Closed) => {
                            open = false;
                            signals.progress.set(true);
                            None
                        }
                        Err(error @ ProcError { fault: RunFault::Channel(ChannelError::Torn { .. }), .. }) => {
                            torn = Some(error);
                            open = false;
                            None
                        }
                        Ok(Message::Deadline) => None,
                        Err(error) => return Err(child_error(error)),
                    }
                };
                if let Some(len) = got {
                    #[cfg(all(windows, target_arch = "aarch64"))]
                    match report.receive(inbox.get(..len).unwrap_or(&[])) {
                        Ok(true) => {
                            inbox.copy_within(len.., 0);
                            inbox.truncate(inbox.len() - len);
                            continue;
                        }
                        Ok(false) => {}
                        Err(error) => return Err(stop_after(run, error)),
                    }
                    compact_reply(&mut reply, &mut reply_at);
                    self.watch.see(blaze_screen::Step::Waits);
                    signals.begin(Doing::Serving);
                    let serving = run.now();
                    let was_keep_ok = keep.is_ok();
                    let mut resolver = ChildResolver::new(
                        self.suite_cache,
                        &mut child_sent,
                        &roots,
                        test_entry,
                        code_mode,
                        self.ids,
                        &mut *codes,
                        cx,
                        self.watch,
                        &mut tally,
                        &mut keep,
                        &mut keep_detail,
                        &mut entered_fns,
                        self.cache_alloc,
                        alloc,
                    );
                    let frame_bytes = inbox.get(..len).unwrap_or(inbox.as_slice());
                    let taken = match needs.serve(&mut resolver, frame_bytes, &mut reply) {
                        Ok(taken) => taken,
                        Err(cause) => {
                            signals.add_host_nanos(run.now().saturating_sub(serving));
                            let error = test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause);
                            return Err(stop_after(run, error));
                        }
                    };
                    let requested = resolver.requested.take();
                    drop(resolver);
                    match requested {
                        Some(ChildAnswer::Unresolved(Symbol(symbol))) => {
                            signals.add_host_nanos(run.now().saturating_sub(serving));
                            stop_child(run).map_err(child_error)?;
                            let instance = self.suite_cache.borrow().name_of(symbol);
                            return Err(OneError::CannotBuild(InstanceRefusal {
                                instance, symbol, site: None, cause: RefusalCause::Unresolved,
                            }));
                        }
                        Some(ChildAnswer::Ready { symbol, counts }) => {
                            if let Err(error) = self.pump_prefetch(&roots, Some(symbol.0)) {
                                return Err(stop_after(run, error));
                            }
                            // Batch pre-publish for impure tests: when a test becomes impure (or
                            // warm_order grew by >= 256 while impure), push all remaining warm
                            // suite functions in one batch. Pure tests never receive pre-published
                            // functions so their `entered_fns` and `BZTR` addresses stay exact.
                            let warm_len = self.suite_cache.borrow().warm_len();
                            if warm && keep.is_err()
                                && child_sent.warm_cursor < warm_len
                                && (was_keep_ok || warm_len.saturating_sub(child_sent.warm_cursor) >= 256)
                            {
                                // Ensure any lazily-armed native library is loaded before pre-publishing
                                // warm suite functions (which may include foreign callers from earlier tests).
                                if let Err(cause) = needs.flush_pending_native(&mut reply) {
                                    signals.add_host_nanos(run.now().saturating_sub(serving));
                                    let error = test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause);
                                    return Err(stop_after(run, error));
                                }
                                if let Err(cause) = self.suite_cache.borrow().prepublish_warm(
                                    test_entry,
                                    head,
                                    &mut child_sent,
                                    &mut needs,
                                    &mut reply,
                                    &mut tally,
                                    alloc,
                                ) {
                                    signals.add_host_nanos(run.now().saturating_sub(serving));
                                    let error = test_parent_error_places(&mut *self.suite_cache.borrow_mut(), cause);
                                    return Err(stop_after(run, error));
                                }
                            }
                            let elapsed = run.now().saturating_sub(serving);
                            service_time += elapsed;
                            signals.add_host_nanos(elapsed);
                            with alloc = alloc {
                                calls.push(FirstCall {
                                    symbol, elapsed, made: counts.made, found: counts.found, unkeyed: counts.unkeyed,
                                });
                            }
                        }
                        Some(ChildAnswer::Waiting(need)) => {
                            match need {
                                NeedCode::Ask(ask) => {
                                    let asked = match self.codes {
                                        Some(code) => {
                                            let job = self.suite_cache.borrow().job_for(self.suite, &ask, self.shared_alloc);
                                            code.ask(child, ask.key, job).map_err(multi_suite_one_error)
                                        }
                                        None => Err(OneError::Parent(ParentError::NotReady { symbol: ask.symbol })),
                                    };
                                    let park_at = run.now();
                                    let elapsed = park_at.saturating_sub(serving);
                                    service_time += elapsed;
                                    signals.add_host_nanos(elapsed);
                                    if let Err(error) = asked {
                                        self.suite_cache.borrow_mut().release_in_flight(ask.row, ask.epoch, false);
                                        return Err(stop_after(run, error));
                                    }
                                    parked_guard.parked = Some(Parked {
                                        since: park_at,
                                        symbol: ask.symbol,
                                        row: ask.row,
                                        epoch: ask.epoch,
                                        peer: false,
                                        private_retry: false,
                                    });
                                    signals.parked_now.set(true);
                                }
                                NeedCode::WaitPeer { row: wait_row, epoch, symbol } => {
                                    let park_at = run.now();
                                    let elapsed = park_at.saturating_sub(serving);
                                    service_time += elapsed;
                                    signals.add_host_nanos(elapsed);
                                    parked_guard.parked = Some(Parked {
                                        since: park_at,
                                        symbol,
                                        row: wait_row,
                                        epoch,
                                        peer: true,
                                        private_retry: false,
                                    });
                                    signals.parked_now.set(true);
                                }
                            }
                        }
                        None => {
                            let elapsed = run.now().saturating_sub(serving);
                            service_time += elapsed;
                            signals.add_host_nanos(elapsed);
                        }
                    }
                    self.watch.see(blaze_screen::Step::Answers);
                    let left = inbox.len() - taken;
                    inbox.copy_within(taken.., 0);
                    inbox.truncate(left);
                    // Flush as much as fits non-blockingly on the same turn so small replies wake
                    // the child immediately while large batches stream without blocking or deadlocking.
                    if open && reply_at < reply.len() {
                        let fresh_parked = parked_for.saturating_add(parked_guard.parked.map_or(Duration::ZERO, |park| run.now().saturating_sub(park.since)));
                        let fresh_until = current_until(started_at, allowance, fresh_parked, signals);
                        match flush_reply(&mut run, &mut reply, &mut reply_at, &mut write_since, fresh_until, signals) {
                            Ok(FlushOut::Done) => published = calls.len(),
                            Ok(FlushOut::Pending) => {}
                            Ok(FlushOut::Hangup) => open = false,
                            Ok(FlushOut::TimedOut) => match stop_child(run).map_err(child_error)? {
                                Stopped::Exited { exit, left } => break (child_outcome(exit), Some(left)),
                                Stopped::Killed { left, .. } => break (How::TimedOut { after: budget }, Some(left)),
                                Stopped::ZombieRace => break (How::TimedOut { after: budget }, None),
                            },
                            Err(error) => {
                                return Err(stop_after(run, error));
                            }
                        }
                    }
                    continue;
                }
            }
            let look = if open && parked_guard.parked.is_none() { Deadline::PASSED } else if open && reply_at < reply.len() { Deadline::PASSED } else { poll };
            run = match run.wait(look).map_err(child_error)? {
                Waited::Ended(reaped) => break (child_outcome(reaped.exit), Some(reaped.left)),
                Waited::Running(running) => running,
            };
        };
        drop(parked_guard);
        if let Some(over_ref) = over.as_ref() {
            let drain_until = Deadline::after(over_ref.now(), DRAIN_AFTER);
            while pipes.iter().any(Option::is_some) && !drain_until.passed(over_ref.now()) {
                let poll = Deadline::after(over_ref.now(), signals.wait.replace(Duration::ZERO)).min(drain_until);
                let _ = drain_pipes(cx, &mut pipes, output, stderr, poll)?;
                if pipes.iter().any(Option::is_some) {
                    next_turn().await;
                }
            }
        } else {
            let _ = drain_pipes(cx, &mut pipes, output, stderr, Deadline::PASSED)?;
        }
        #[cfg(all(windows, target_arch = "aarch64"))]
        {
            let _ = unwound_path;
            // The process may exit between the last nonblocking read and wait(). Drain
            // the final frame and require EOF, even if a report was seen before exit.
            let mut closed = false;
            if let Some(left) = over.as_mut()
                && torn.is_none() && !matches!(ended, How::TimedOut { .. })
            {
                let until = Deadline::after(left.now(), DRAIN_AFTER);
                loop {
                    match left.recv_message(&mut inbox, blaze_launch::wire::LONGEST_FRAME, until).map_err(child_error)? {
                        Message::Whole { len } => {
                            if !report.receive(inbox.get(..len).unwrap_or(&[]))? {
                                return Err(OneError::WindowsReport);
                            }
                            inbox.copy_within(len.., 0);
                            inbox.truncate(inbox.len() - len);
                        }
                        Message::Closed => {
                            closed = true;
                            break;
                        }
                        Message::Deadline => break,
                    }
                }
            }
            let complete = closed && inbox.is_empty() && !signals.is_terminated() && needs.fault().is_none()
                && needs.published_record(&head.line.symbol.0).is_some();
            ended = report.confirm(ended, complete);
        }
        let panic_text;
        if self.tests.harnessed() {
            #[cfg(target_os = "linux")]
            let marker: &[u8] = {
                let _ = unwound_path;
                // bstd currently exposes only the legacy sentinel on fd 4.
                if unwound_channel.as_mut().map_or(false, |ch| ch.did_unwind(frame))
                {
                    b"1"
                } else {
                    b""
                }
            };
            #[cfg(not(any(target_os = "linux", all(windows, target_arch = "aarch64"))))]
            let mut buf = [0; COMPLETION_FRAME_MAX];
            #[cfg(not(any(target_os = "linux", all(windows, target_arch = "aarch64"))))]
            let marker: &[u8] = match suite_dir.open_read(cx, unwound_path) {
                Ok(file) => {
                    // A full buffer is already oversized. Files omit the four-byte frame prefix.
                    let mut used = 0;
                    while used < buf.len() {
                        let rest = buf.get_mut(used..).ok_or_else(|| OneError::CaptureBounds)?;
                        let n = file.read_into(rest, used.widen_to::<u64>()).wait(cx).map_err(OneError::Capture)?;
                        if n == 0 {
                            break;
                        }
                        used = used.checked_add(n).ok_or_else(|| OneError::CaptureBounds)?;
                    }
                    buf.get(..used).ok_or_else(|| OneError::CaptureBounds)?
                }
                Err(error) if error.kind == FsKind::NotFound => b"",
                Err(error) => return Err(OneError::Capture(error)),
            };
            #[cfg(not(all(windows, target_arch = "aarch64")))]
            let completion = resolve_child_completion(protocol, ended, marker, self.tables);
            // Only a confirmed Windows unwind can use the panic hook's stderr.
            #[cfg(all(windows, target_arch = "aarch64"))]
            let completion = if matches!(ended, How::Reported(Said::Panicked { .. })) {
                ChildCompletion::LegacyPanic
            } else {
                ChildCompletion::Other(ended)
            };
            let mut lossy = Covariant::new(cap::String::new(), alloc);
            if matches!(completion, ChildCompletion::LegacyPanic) {
                let tail = stderr.tail_bytes(cx, alloc)?;
                with alloc = alloc {
                    for chunk in tail.utf8_chunks() {
                        lossy.push_str(chunk.valid());
                        if !chunk.invalid().is_empty() {
                            lossy.push('\u{FFFD}');
                        }
                    }
                }
            }
            let (how, text) = completion.report(lossy.as_str(), record.should_panic, self.tables);
            ended = how;
            panic_text = text;
        } else {
            panic_text = Covariant::new(cap::String::new(), self.tables);
        }
        if let How::Signal { number } = ended {
            let mut sc = self.suite_cache.borrow_mut();
            self.write_signal_report(
                row,
                number,
                stderr,
                pipes[1].is_some(),
                service_time,
                tally,
                calls.as_slice(),
                published,
                &needs,
                &mut over,
                &mut inbox,
                torn,
                frame,
                &mut *sc,
                |sc, rec, bytes| sc.read_record(rec, bytes),
            )?;
        } else if let Some(error) = torn {
            return Err(child_error(error));
        }
        if let Some(bins_cell) = self.bins.filter(|_| self.expose_bins) {
            bins_cell
                .borrow_mut()
                .drain_owner_evidence(self.suite.0, row, &mut entered_fns, &mut keep, &mut keep_detail)
                .map_err(OneError::BinServe)?;
        }
        if entered_fns.is_empty() && keep.is_ok() {
            keep = Err(NotKept::Untraced);
            keep_detail = Some(with alloc = self.tables { Covariant::new(cap::String::from_str("no traced functions entered"), self.tables) });
        }
        codes_guard.finish()?;
        if let Some((key, geom)) = probe.filter(|_| !boot_image_hit && !calls.is_empty()) {
            let mut symbols = with alloc = alloc { Scratch::with_capacity(calls.len().min(suite_cache::WARM_CAP)) };
            with alloc = alloc {
                symbols.extend_from_iter(calls.iter().take(suite_cache::WARM_CAP).map(|call| call.symbol));
            }
            let mut image = with alloc = alloc { Scratch::new() };
            let mut frontier = with alloc = alloc { Scratch::new() };
            let bound = self.suite_cache.borrow().build_warm_boot_image(
                head, geom, Some(symbols.as_slice()), alloc, &mut image, &mut frontier,
            ).map_err(OneError::BootImage)?;
            if bound > 0 {
                let (_, root) = crate::boot_image::save_warm_image(
                    cx, self.boot.records_dir(cx, frame)?, self.lent, key, image.as_slice(), frontier.as_slice(),
                ).map_err(OneError::BootImage)?;
                with alloc = self.cache_alloc { self.boot.roots.borrow_mut().push(root); }
            }
        }
        entered_fns.sort_unstable_by_key(|e| e.symbol);
        let mut entered = with alloc = self.tables { Scratch::with_capacity(entered_fns.len()) };
        if !entered_fns.is_empty() {
            let mut sink = self.entered_sink.borrow_mut();
            entered_fns.reverse();
            while let Some(entry) = entered_fns.pop() {
                if entered.last() == Some(&entry.symbol) {
                    continue;
                }
                with alloc = self.tables { entered.push(entry.symbol); }
                with alloc = self.cache_alloc { sink.push((self.suite, entry)); }
            }
        }
        Ok(RunOutcome { how: ended, keep, keep_detail, panic_text, entered, reads: with alloc = self.tables { Scratch::new() } })
    }

    /// Formats one signaled test child's diagnostic report (shared by `run_captured` and
    /// `run_captured_cached`).
    #[expect(clippy::too_many_arguments, reason = "formats one child's signal diagnostic from the run's captured state")]
    fn write_signal_report<P, R>(
        &self,
        row: u32,
        number: i32,
        stderr: &StderrCapture<'_>,
        stderr_open: bool,
        service_time: Duration,
        tally: run_parent::Tally,
        calls: &[FirstCall],
        published: usize,
        needs: &Needs<'_>,
        over: &mut Option<bstd::procs::ServedEnd>,
        inbox: &mut Vec<u8, &Frame>,
        mut torn: Option<ProcError>,
        frame: &Frame,
        places: &mut P,
        mut read_record: R,
    ) -> Result<(), OneError>
    where
        P: crate::run_fault::Places<std::boxed::Box<str>>,
        R: FnMut(&mut P, &blaze_launch::wire::RecordId, &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError>,
    {
        let cx = self.cx;
        let row_idx = usize::try_from(row).unwrap_or(usize::MAX);
        let path = self.tests.row(row_idx).map_err(OneError::Record)?.ok_or_else(|| OneError::NoRow { row })?.path;
        let err = self.err;
        let diagnostic = OneError::Diagnostic;
        let child_error = |error| OneError::Loop(RunLoopError::Child(error));
        match blaze_run::result::signal_name(number) {
            Some(name) => err.line(cx, format_args!("---- {}/{}/{path} signal {number} ({name}): stderr ({} bytes) ----", self.package, self.target, stderr.bytes)),
            None => err.line(cx, format_args!("---- {}/{}/{path} signal {number}: stderr ({} bytes) ----", self.package, self.target, stderr.bytes)),
        }.map_err(diagnostic)?;
        let mut first = [0u8; 4000];
        let cap = u64::try_from(first.len()).unwrap_or(u64::MAX);
        let wanted = usize::try_from(stderr.bytes.min(cap)).unwrap_or(first.len());
        let held = wanted.min(stderr.prefix.len());
        if let (Some(dst), Some(src)) = (first.get_mut(..held), stderr.prefix.get(..held)) {
            dst.copy_from_slice(src);
        }
        if held < wanted {
            let file = stderr.dir.open_read(cx, &stderr.path).map_err(OneError::Capture)?;
            let mut read = held;
            while read < wanted {
                let slice = first.get_mut(read..wanted).ok_or_else(|| OneError::CaptureBounds)?;
                let off = (read - held).widen_to::<u64>();
                let n = file.read_into(slice, off).wait(cx).map_err(OneError::Capture)?;
                if n == 0 {
                    return Err(OneError::ShortCapture { read: read.widen_to::<u64>(), written: stderr.bytes });
                }
                read = read.checked_add(n).filter(|&end| end <= wanted).ok_or_else(|| OneError::CaptureBounds)?;
            }
        }
        let mut line = [0u8; 101];
        let mut width = 0;
        for &byte in first.iter().take(wanted) {
            let escaped = core::ascii::escape_default(byte);
            if width + escaped.len() > 100 {
                if let Some(slot) = line.get_mut(width) {
                    *slot = b'\n';
                }
                if let Some(chunk) = line.get(..=width) {
                    err.write_all(cx, chunk).map_err(diagnostic)?;
                }
                width = 0;
            }
            for ascii in escaped {
                if let Some(slot) = line.get_mut(width) {
                    *slot = ascii;
                    width += 1;
                }
            }
        }
        if width != 0 {
            if let Some(slot) = line.get_mut(width) {
                *slot = b'\n';
            }
            if let Some(chunk) = line.get(..=width) {
                err.write_all(cx, chunk).map_err(diagnostic)?;
            }
        }
        err.line(cx, "---- end escaped stderr ----").map_err(diagnostic)?;
        if stderr_open {
            err.line(cx, "\nstderr was still open at the post-exit drain deadline").map_err(diagnostic)?;
        }
        err.line(cx, format_args!("\nfirst calls: {}; parent serving requests: {service_time:?}; {tally}", calls.len())).map_err(diagnostic)?;
        let pub_slice = calls.get(..published).unwrap_or(calls);
        let pend_slice = calls.get(published..).unwrap_or(&[]);
        match pub_slice.last() {
            Some(call) => err.line(cx, format_args!("last published: {}", InstanceName(&places.named(call.symbol.0), call.symbol.0))),
            None => err.line(cx, "last published: none"),
        }.map_err(diagnostic)?;
        for call in pend_slice {
            err.line(cx, format_args!("pending need: {}", InstanceName(&places.named(call.symbol.0), call.symbol.0))).map_err(diagnostic)?;
        }
        let mut fault = needs.fault();
        let mut queued = false;
        let wire_error = |why| OneError::Parent(ParentError::Wire(why));
        if let Some(over) = over.as_mut() {
            let read_until = Deadline::after(over.now(), DRAIN_AFTER);
            while torn.is_none() && !read_until.passed(over.now()) {
                match over.recv_message(inbox, blaze_launch::wire::LONGEST_FRAME, Deadline::PASSED) {
                    Ok(Message::Whole { len }) => {
                        let body = inbox.get(4..len).unwrap_or(&[]);
                        let (_, up) = blaze_launch::wire::run::Up::decode(body).map_err(wire_error)?;
                        match up {
                            blaze_launch::wire::run::Up::Need { need, .. } => {
                                queued = true;
                                err.line(cx, format_args!("pending need (received after exit): {need:?}")).map_err(diagnostic)?;
                            }
                            blaze_launch::wire::run::Up::Fault { fault: last } => {
                                if fault.is_none() {
                                    fault = Some(last);
                                }
                            }
                        }
                        let left = inbox.len() - len;
                        inbox.copy_within(len.., 0);
                        inbox.truncate(left);
                    }
                    Ok(Message::Closed | Message::Deadline) => break,
                    Err(error @ ProcError { fault: RunFault::Channel(ChannelError::Torn { .. }), .. }) => torn = Some(error),
                    Err(error) => return Err(child_error(error)),
                }
            }
        }
        if !queued && calls.len() == published && inbox.is_empty() {
            err.line(cx, "pending need: none").map_err(diagnostic)?;
        }
        if let Some(error) = torn {
            err.line(cx, format_args!("incomplete first-call channel message: {error}")).map_err(diagnostic)?;
        } else if !inbox.is_empty() {
            err.line(cx, format_args!("unprocessed first-call channel bytes at exit: {}", inbox.len())).map_err(diagnostic)?;
        }
        err.line(cx, "refusal stub: no refused first call observed by the parent").map_err(diagnostic)?;
        if let Some(fault) = fault {
            let mut bytes = bstd::mem::Bytes::new_in(frame, "the code record a test struck in");
            let record = match fault.at {
                Some(spot) if spot.placed == blaze_launch::wire::fault::Placed::Code => Some(
                    read_record(places, &spot.record, &mut bytes)
                        .map(|()| bytes.as_slice())
                        .map_err(|why| why.into_fault_detail(frame)),
                ),
                Some(_) | None => None,
            };
            err.line(cx, format_args!("{}", crate::run_fault::report(fault, places, record))).map_err(diagnostic)?;
        } else {
            err.line(cx, format_args!("the launcher sent no fault location for signal {number}")).map_err(diagnostic)?;
        }
        for call in pub_slice {
            err.line(cx, format_args!("published: {} in {:?} (records made {}, found {}, unkeyed {})",
                InstanceName(&places.named(call.symbol.0), call.symbol.0), call.elapsed, call.made, call.found, call.unkeyed)).map_err(diagnostic)?;
        }
        err.line(cx, "---- end signal report ----").map_err(diagnostic)?;
        err.flush(cx).map_err(diagnostic)?;
        Ok(())
    }
}

#[cfg(target_os = "macos")]
#[expect(clippy::too_many_arguments, reason = "composes the macOS Seatbelt profile from all explicit test sandbox grants")]
fn seatbelt_profile<'a>(
    temp: &str,
    store: &str,
    native: Option<crate::engine_native::NativeSend<'_>>,
    unwound: Option<&str>,
    control: Option<&str>,
    bin_natives: &[crate::engine_native::NativeSend<'_>],
    bin_boot_images: &[&str],
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, cap::String>, OneError> {
    let profile = base_profile(temp, control, alloc).map_err(|why| {
        let text = blaze_own::text::format(frame, core::format_args!("{why}"));
        OneError::Profile { why: text.as_str().into() }
    })?;
    let mut profile = with_native(profile, store, native)?;
    for &bin_native in bin_natives {
        profile = with_native(profile, store, Some(bin_native))?;
    }
    for &image_path in bin_boot_images {
        profile = with_boot_image(profile, image_path)?;
    }
    with_unwound(profile, unwound)
}

fn child_outcome(exit: Exit) -> How {
    match exit {
        Exit::Exited(0) => How::Reported(Said::Returned),
        Exit::Exited(code) => How::NoReport { code, torn: 0 },
        Exit::Signaled(number) => How::Signal { number },
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompletionProtocol {
    LegacyUnwind,
    CompletionV1,
}

impl CompletionProtocol {
    // test_roots still calls Unit entries and CMain report shims directly. Enable only
    // once both emit the guest callbacks and the Linux fd reader exposes full frames.
    const WRAPPED_ENTRIES: bool = false;
    const ACTIVE: Self = if Self::WRAPPED_ENTRIES { Self::CompletionV1 } else { Self::LegacyUnwind };

    #[cfg(any(target_os = "macos", test))]
    fn launch_target<'f>(self, path: &str, frame: &'f Frame) -> String<&'f Frame> {
        match self {
            Self::LegacyUnwind => String::from_str_in(path, frame),
            Self::CompletionV1 => blaze_own::text::format(frame, core::format_args!("{}{path}", blaze_launch::wire::run::COMPLETION_PREFIX)),
        }
    }
}

enum ChildCompletion<'a> {
    Test(TestExecOutcome<'a>),
    LegacyPanic,
    Other(How),
}

impl<'a> ChildCompletion<'a> {
    fn report(self, stderr: &str, expected: blaze_scope::tests_record::ShouldPanic<'_>, alloc: Alloc<'a>) -> (How, Covariant<'a, cap::String>) {
        // The plan accepts any string for an empty expectation. Missing text cannot prove it.
        let needs_text = matches!(expected, blaze_scope::tests_record::ShouldPanic::WithMessage(""));
        let missing = || (How::NoReport { code: 101, torn: 0 }, Covariant::new(cap::String::new(), alloc));
        match self {
            Self::Test(TestExecOutcome::Panicked { payload: None, .. }) if needs_text => missing(),
            Self::Test(outcome) => outcome.into_report(alloc),
            Self::LegacyPanic => {
                let message = extract_panic_message(stderr);
                if needs_text && message.is_none() {
                    return missing();
                }
                let text = with alloc = alloc { Covariant::new(cap::String::from_str(message.unwrap_or("")), alloc) };
                (How::Reported(Said::Panicked { at: None }), text)
            }
            Self::Other(how) => (how, Covariant::new(cap::String::new(), alloc)),
        }
    }
}

/// Reconcile the provisional process status with exactly one file marker (or socket body).
/// Only an unwrapped entry may succeed without a marker or need the panic hook's stderr.
fn resolve_child_completion<'a>(
    protocol: CompletionProtocol,
    exit_how: How,
    marker: &[u8],
    alloc: Alloc<'a>,
) -> ChildCompletion<'a> {
    let code = match exit_how {
        How::Reported(Said::Returned) => 0,
        How::NoReport { code, torn: 0 } => code,
        How::Reported(Said::Panicked { .. } | Said::Refused { .. })
        | How::Signal { .. } | How::TimedOut { .. } | How::NoReport { .. } => return ChildCompletion::Other(exit_how),
    };
    if marker.is_empty() {
        return match protocol {
            CompletionProtocol::LegacyUnwind => ChildCompletion::Other(exit_how),
            CompletionProtocol::CompletionV1 => ChildCompletion::Test(TestExecOutcome::PrematureExit { code }),
        };
    }
    match TestCompletion::decode_marker(marker) {
        Ok(TestCompletion::Panicked(None)) if code == 101 && protocol == CompletionProtocol::LegacyUnwind => {
            ChildCompletion::LegacyPanic
        }
        Ok(done @ TestCompletion::NormalReturn) if code == 0 => ChildCompletion::Test(TestExecOutcome::from_completion(done, alloc)),
        Ok(done @ TestCompletion::Panicked(_)) if code == 101 => ChildCompletion::Test(TestExecOutcome::from_completion(done, alloc)),
        Ok(TestCompletion::NormalReturn | TestCompletion::Panicked(_)) | Err(_) => {
            let torn = marker.len().widen_to::<u64>();
            ChildCompletion::Other(How::NoReport { code, torn })
        }
    }
}

/// Parses a single line matching Rust's standard panic hook header:
/// `thread '<name>' panicked at <rest>` or `thread '<name>' (<tid>) panicked at <rest>`.
fn parse_panic_header(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("thread '")?;
    if let Some(at) = rest.find("' panicked at ") {
        return rest.get(at + "' panicked at ".len()..);
    }
    if let Some(at) = rest.find("' (") {
        let after_open = rest.get(at + "' (".len()..)?;
        let (digits, after_close) = after_open.split_once(") panicked at ")?;
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return Some(after_close);
        }
    }
    None
}

/// Returns true when `line` begins Rust's standard post-payload panic trailer.
fn is_panic_trailer(line: &str) -> bool {
    line.starts_with("note: run with `RUST_BACKTRACE=") || line == "stack backtrace:"
}

/// Extracts the panic payload message emitted by Rust's standard panic hook from captured stderr.
///
/// Handles both modern multi-line (`thread '...' panicked at <loc>:\n<payload>`) and legacy
/// single-line (`thread '...' panicked at '<payload>', <loc>`) formats, returning the last panic
/// header's payload when multiple threads panicked. Returns `None` when no standard Rust panic
/// header is found, so unrelated stderr lines never falsely satisfy `#[should_panic(expected = ...)]`.
fn extract_panic_message(stderr: &str) -> Option<&str> {
    let mut last_match: Option<(usize, &str)> = None;
    let mut offset = 0;
    for raw_line in stderr.split_inclusive('\n') {
        let line_end = offset + raw_line.len();
        let trimmed = raw_line.strip_suffix('\n').unwrap_or(raw_line);
        let trimmed = trimmed.strip_suffix('\r').unwrap_or(trimmed);
        if let Some(after) = parse_panic_header(trimmed) {
            last_match = Some((line_end, after));
        }
        offset = line_end;
    }
    let (body_start, after) = last_match?;
    if after.ends_with(':') {
        let rest = stderr.get(body_start..).unwrap_or("");
        let mut end = 0;
        for raw_line in rest.split_inclusive('\n') {
            let trimmed = raw_line.strip_suffix('\n').unwrap_or(raw_line);
            let trimmed = trimmed.strip_suffix('\r').unwrap_or(trimmed);
            if is_panic_trailer(trimmed) {
                break;
            }
            end += raw_line.len();
        }
        let body = rest.get(..end).unwrap_or("");
        let body = body.strip_suffix('\n').unwrap_or(body);
        return (end > 0).then(|| body.strip_suffix('\r').unwrap_or(body));
    }
    if let Some((payload, _loc)) = after.strip_prefix('\'').and_then(|quoted| quoted.rsplit_once("', ")) {
        return Some(payload);
    }
    None
}

/// Computes the test's execution deadline crediting both previously accumulated command-thread
/// stall time (`signals.stalled`) and host work already performed during this poll
/// (`signals.host_nanos`). Ensures a long compilation turn never leaves `until` stale in the past.
fn current_until(started_at: Duration, allowance: Duration, parked: Duration, signals: &Signals) -> Deadline {
    let stalled = signals.stalled.get().saturating_add(signals.host_nanos.get().unwrap_or(0));
    Deadline::after(
        started_at,
        allowance.saturating_add(parked).saturating_add(Duration::from_nanos(stalled)),
    )
}

/// Removes already-sent prefix bytes from `reply` before appending new frames.
fn compact_reply<A: core::alloc::Allocator>(reply: &mut run_parent::WireOut<A>, reply_at: &mut usize) {
    if *reply_at == 0 {
        return;
    }
    let rem = reply.len().saturating_sub(*reply_at);
    if rem == 0 {
        reply.clear();
    } else {
        reply.copy_within(*reply_at.., 0);
        reply.truncate(rem);
    }
    *reply_at = 0;
}

/// Outcome of one non-blocking incremental flush of the child's reply outbox.
enum FlushOut {
    /// All queued bytes were written into the child's channel.
    Done,
    /// Socket buffer filled before all bytes were written; remaining bytes stay queued for the
    /// next turn while pipes and incoming child messages continue to drain.
    Pending,
    /// The child closed its end of the channel.
    Hangup,
    /// The test's execution deadline (`until`) passed while waiting for room to write.
    TimedOut,
}

/// Non-blockingly flushes as much of `reply[*reply_at..]` as the kernel socket accepts without
/// stalling sibling tests or deadlocking on large batches (e.g. `prepublish_warm` or large inline
/// records). Resets `write_since` on every byte written and only fails with `WriteDeadline` if no
/// progress occurs for `WRITE_BOUND` while `until` has not expired.
fn flush_reply<A: core::alloc::Allocator>(
    run: &mut bstd::procs::Served,
    reply: &mut run_parent::WireOut<A>,
    reply_at: &mut usize,
    write_since: &mut Option<Duration>,
    until: Deadline,
    signals: &Signals,
) -> Result<FlushOut, OneError> {
    let Some(pending) = reply.get(*reply_at..) else {
        reply.clear();
        *reply_at = 0;
        *write_since = None;
        return Ok(FlushOut::Done);
    };
    if pending.is_empty() {
        reply.clear();
        *reply_at = 0;
        *write_since = None;
        return Ok(FlushOut::Done);
    }
    let flushing = run.now();
    match run.send_some(pending, Deadline::PASSED) {
        Ok(ChannelWrite::Bytes(n)) if n > 0 => {
            let flushed = run.now().saturating_sub(flushing);
            signals.begin(Doing::Serving);
            signals.add_host_nanos(flushed);
            *reply_at += n;
            signals.progress.set(true);
            if *reply_at >= reply.len() {
                reply.clear();
                *reply_at = 0;
                *write_since = None;
                Ok(FlushOut::Done)
            } else {
                *write_since = Some(run.now());
                Ok(FlushOut::Pending)
            }
        }
        Ok(ChannelWrite::Bytes(_) | ChannelWrite::Deadline) => {
            let now = run.now();
            if until.passed(now) {
                return Ok(FlushOut::TimedOut);
            }
            let since = *write_since.get_or_insert(now);
            if now.saturating_sub(since) >= WRITE_BOUND {
                return Err(OneError::Loop(RunLoopError::Child(ProcError {
                    step: RunStep::Send,
                    proc: Some(run.id()),
                    fault: RunFault::Channel(ChannelError::WriteDeadline { sent: *reply_at, of: reply.len() }),
                })));
            }
            Ok(FlushOut::Pending)
        }
        Err(ProcError { fault: RunFault::Channel(ChannelError::Hangup), .. }) => {
            reply.clear();
            *reply_at = 0;
            *write_since = None;
            Ok(FlushOut::Hangup)
        }
        Err(error) => Err(OneError::Loop(RunLoopError::Child(error))),
    }
}

/// At most a pipeful from each stream per turn, so a writer that never stops cannot starve
/// another child's first-call channel or deadline. Returns `true` if any pipe produced bytes
/// or closed on this call.
fn drain_pipes(cx: &Cx, pipes: &mut [Option<OutPipe>; 2], output: &mut Output<'_>, stderr: &mut StderrCapture<'_>, by: Deadline) -> Result<bool, OneError> {
    let mut chunk = [0u8; 16 * 1024];
    let mut active = false;
    for (stream, slot) in pipes.iter_mut().enumerate() {
        for _ in 0..4 {
            let Some(pipe) = slot.as_ref() else { break };
            match pipe.read(&mut chunk, by).map_err(OneError::Pipe)? {
                Piped::Bytes(n) => {
                    let bytes = chunk.get(..n).ok_or_else(|| OneError::CaptureBounds)?;
                    active = true;
                    if stream == 1 {
                        output.stderr.push(bytes);
                        stderr.push(cx, bytes)?;
                    } else {
                        output.push(bytes);
                    }
                }
                Piped::Closed => {
                    active = true;
                    *slot = None;
                }
                Piped::Deadline => break,
            }
        }
    }
    Ok(active)
}

/// `name` beneath `dir`, made; one already there taken as it is (a folder is the state wanted);
/// anything else fails naming it.
/// Whether a file is at `launcher` (an absolute path, own_process.rs `launcher_beside`): its
/// folder is opened as a tree of its own (bstd `Fs::home` over the folder's parent, the folder's
/// name beneath it) and the file's name is stat'ed there; one stat per command.
fn launcher_there(cx: &Cx, fs: &bstd::fs::Fs, launcher: &str, frame: &Frame) -> Result<bool, OneError> {
    let not_looked = |why: &dyn fmt::Display| OneError::LauncherNotLooked { launcher: Box::from(launcher), why: Box::from(blaze_own::text::format(frame, core::format_args!("{why}")).as_str()) };
    let Some((folder, file)) = launcher.rsplit_once('/') else { return Err(not_looked(&"the path has no folder")) };
    let Some((parent, name)) = folder.rsplit_once('/') else { return Err(not_looked(&"the folder is not an absolute path")) };
    let parent = if parent.is_empty() { "/" } else { parent };
    let name = Path::new(name).map_err(OneError::Path)?;
    let file = Path::new(file).map_err(OneError::Path)?;
    let dir = fs.home(cx, parent, &name).map_err(|why| not_looked(&why))?;
    match dir.stat(cx, &file) {
        Ok(found) => Ok(found.is_some()),
        Err(why) => Err(not_looked(&why)),
    }
}

fn made_or_there(cx: &Cx, dir: &Dir<ReadWrite>, name: &str) -> Result<Dir<ReadWrite>, OneError> {
    let named = Path::new(name).map_err(OneError::Path)?;
    match dir.make_dir(cx, &named, Durable::No) {
        Ok(made) => Ok(made),
        Err(error) if error.kind == FsKind::Exists => Ok(dir.subdir(&named)),
        Err(error) => Err(OneError::Temp(error)),
    }
}

struct JsonString<'a>(&'a str);

impl fmt::Display for JsonString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_char('"')?;
        for c in self.0.chars() {
            match c {
                '"' | '\\' => write!(f, "\\{c}")?,
                c if c < ' ' => write!(f, "\\u{:04x}", u32::from(c))?,
                c => f.write_char(c)?,
            }
        }
        f.write_char('"')
    }
}

/// Listing reads test rows in certificate inventory order without starting a launcher.
pub(crate) fn list(cx: &Cx, suites: &[(Found<'_>, TestUnit<'_>)], config: LoopConfig<'_>, check_errors: u32, out: &bstd::out::Out, frame: &Frame) -> Result<Status, DriveError> {
    use blaze_run::report::Format;
    let erased = blaze_own::Erased::new(frame);
    let plan = blaze_run::plan::Plan::new(config.plan, erased.handle()).map_err(LoopError::from)?;
    let (mut tests, mut benches) = (0usize, 0usize);
    for (_, unit) in suites {
        let record = unit.tests;
        if record.len() == 0 {
            match config.style.format {
                Format::Text => out.line(cx, format_args!("{}/{}: 0 tests", unit.package, unit.target)),
                Format::Json => out.line(cx, format_args!("{{\"event\":\"empty_suite\",\"package\":{},\"target\":{}}}", JsonString(unit.package), JsonString(unit.target))),
            }.map_err(|_| DriveError::Print)?;
        }
        for at in 0..record.len() {
            let row = asked_with_id(record_row(record, at)?, TestId([0; 32]));
            if record.harnessed() && !plan.lets_through(&row) {
                continue;
            }
            let kind = if row.bench { benches += 1; "bench" } else { tests += 1; "test" };
            match config.style.format {
                Format::Text => out.line(cx, format_args!("{}/{}/{}: {kind}", unit.package, unit.target, row.path)),
                Format::Json => out.line(cx, format_args!("{{\"event\":\"listed\",\"package\":{},\"target\":{},\"path\":{},\"kind\":\"{kind}\"}}", JsonString(unit.package), JsonString(unit.target), JsonString(row.path))),
            }.map_err(|_| DriveError::Print)?;
        }
    }
    match config.style.format {
        Format::Text => out.line(cx, format_args!("{tests} tests, {benches} benchmarks")),
        Format::Json => out.line(cx, format_args!("{{\"event\":\"listed_summary\",\"tests\":{tests},\"benches\":{benches}}}")),
    }.map_err(|_| DriveError::Print)?;
    Ok(Status { execution: Default::default(), passed: 0, failed: 0, ignored: 0, not_run: 0, check_errors, matched_none: false })
}

pub(crate) struct Suite<'s, 'h> {
    pub unit: TestUnit<'s>,
    pub names: NamesRecords<'h>,
    /// What its names records were made of (run_names.rs `RunCrates`): each code worker makes
    /// its own of them under `Codes::Pooled` (`code_pool::MultiSuitePool`).
    pub crates: crate::run_names::RunCrates<'h>,
    pub builder: Builder,
    /// Where its tests run and what of their package they are told ([`package_run`]).
    pub place: PackageRun<'s>,
    /// Its test program's native image (engine_native.rs `image_for`, engine_start.rs
    /// `run_tests`): `Ok(Some(..))` when the C of a crate it links is in it, told to every test's
    /// start before any of its code ([`Launched::native`]); `Err(why)`: the image could not be
    /// had, and each of its tests is NOT RUN with `why` ([`EntryCheck`]), never started without
    /// the C it may call (rule 3).
    pub native: Result<Option<crate::engine_native::NativeSend<'s>>, &'s str>,
}

/// Where a package's tests run and what of the package they are told at run time, as
/// `cargo test` starts one: its working directory is the package's root (the folder of its
/// `Cargo.toml`), `CARGO_MANIFEST_DIR` names that folder and `CARGO_MANIFEST_PATH` its manifest,
/// and every `CARGO_PKG_*` the package has is set, from the unit graph's package record (the
/// crate list's row: blaze-scope crate_env.rs `CrateEnv::of`, the one construction `env!` is
/// answered by, rule 30).
///
/// TWO VALUES OF ONE NAME, BY DESIGN: `env!("CARGO_MANIFEST_DIR")` compiled in is the root the
/// crate SEES (D96: `/workspace/<member dir>`, never the machine's path, so keys hold nothing
/// of it, rule 25); the run's `CARGO_MANIFEST_DIR` is the real folder, which only the run
/// reads, so no key holds it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PackageRun<'s> {
    /// The package's root, absolute: the tests' working directory.
    pub dir: &'s str,
    /// The checkout's root, absolute, no trailing `/`: what the guest root `/workspace` names in
    /// the test process, so a path built from the compiled-in `env!("CARGO_MANIFEST_DIR")`
    /// (`/workspace/<member dir>`) opens the package's file (the launcher's
    /// `BLAZE_LAUNCH_WORKSPACE`, bin_remap.rs `install_workspace`).
    pub checkout: &'s str,
    /// Each variable, sorted by name, each name once.
    pub vars: &'s [(&'s str, &'s str)],
}

/// Why a test unit's run place could not be made: each names the crate (rule 19).
#[derive(Debug)]
pub(crate) enum PackageRunError<'a> {
    /// The crate is no workspace member's (`SeenRoot::Package`): only members' tests run.
    NotMember { krate: &'a str },
    /// The checkout's root has no absolute path as text (a simulated world, or a path that is
    /// not UTF-8): no folder to run in.
    NoRoot { krate: &'a str },
    /// The package's environment could not be made.
    Env(blaze_scope::crate_env::CrateEnvError<'a>),
}

impl fmt::Display for PackageRunError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PackageRunError::NotMember { krate } => write!(f, "crate `{krate}` is no workspace member's: its tests have no package root in the checkout to run in (test_drive.rs `package_run`)"),
            PackageRunError::NoRoot { krate } => write!(f, "crate `{krate}`: the checkout's root has no absolute path as text, so its tests have no folder to run in (test_drive.rs `package_run`)"),
            PackageRunError::Env(why) => write!(f, "{why} (test_drive.rs `package_run`)"),
        }
    }
}

/// The run place of the crate whose environment's facts are `facts` (the crate list's
/// `env_facts` of its row) in the checkout whose absolute root is `checkout`, in `bump`
/// ([`PackageRun`]). Sans-IO: the root is read at the edge (engine_check.rs `Served::root_text`).
pub(crate) fn package_run<'a>(checkout: Option<&str>, facts: blaze_scope::crate_env::EnvFacts<'a>, bump: blaze_own::Bump<'a>) -> Result<PackageRun<'a>, PackageRunError<'a>> {
    let krate = facts.crate_name;
    let blaze_scope::crate_env::SeenRoot::Member { dir: member } = facts.seen else { return Err(PackageRunError::NotMember { krate }) };
    let Some(root) = checkout else { return Err(PackageRunError::NoRoot { krate }) };
    let checkout: &'a str = bump.alloc_str(root.trim_end_matches('/'));
    let mut dir: String<blaze_own::Bump<'a>> = String::from_str_in(checkout, bump);
    if !member.is_empty() {
        dir.push_str("/");
        dir.push_str(member);
    }
    let mut manifest: String<blaze_own::Bump<'a>> = String::from_str_in(dir.as_str(), bump);
    manifest.push_str("/Cargo.toml");
    let env = blaze_scope::crate_env::CrateEnv::of(facts, bump.alloc()).map_err(PackageRunError::Env)?;
    let dir: &'a str = dir.into_bump_str();
    let mut vars: Vec<(&'a str, &'a str), blaze_own::Bump<'a>> = Vec::new_in(bump);
    vars.push(("CARGO_MANIFEST_DIR", dir));
    vars.push(("CARGO_MANIFEST_PATH", manifest.into_bump_str()));
    // The package's own facts; a build script's `rustc-env` pairs are the compile's alone.
    for (name, value) in env.vars().filter(|(name, _)| name.starts_with("CARGO_PKG_")) {
        vars.push((bump.alloc_str(name), bump.alloc_str(value)));
    }
    vars.sort_unstable_by(|a, b| a.0.cmp(b.0));
    let vars: &'a [(&'a str, &'a str)] = vars.into_bump_slice();
    Ok(PackageRun { dir, checkout, vars })
}

/// The child pool addresses rows across the request. Each launch and precheck uses
/// the row's own target, frontend and temporary directory.
#[derive(Clone, Copy)]
struct Location {
    suite: SuiteId,
    row: u32,
}

struct Selected<'r, T> {
    suites: &'r mut [T],
    rows: &'r [Location],
}

impl Refuse for Selected<'_, Option<EntryCheck<'_, '_, '_>>> {
    fn refusal(&mut self, flat: u32) -> Result<Option<&str>, OneError> {
        let flat_idx = usize::try_from(flat).map_err(|_| OneError::NoRow { row: flat })?;
        let loc = self.rows.get(flat_idx).ok_or_else(|| OneError::NoRow { row: flat })?;
        let suite_idx = usize::try_from(loc.suite.0).map_err(|_| OneError::NoRow { row: flat })?;
        let check = self.suites.get_mut(suite_idx).and_then(|suite| suite.as_mut()).ok_or_else(|| OneError::NoRow { row: flat })?;
        check.refusal(loc.row)
    }
}

impl RunOne for Selected<'_, Option<Launched<'_, '_, '_, '_, '_, '_, '_, '_>>> {
    async fn run(&self, flat: u32, budget: Nanos, output: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
        let flat_idx = usize::try_from(flat).map_err(|_| OneError::NoRow { row: flat })?;
        let loc = self.rows.get(flat_idx).ok_or_else(|| OneError::NoRow { row: flat })?;
        let suite_idx = usize::try_from(loc.suite.0).map_err(|_| OneError::NoRow { row: flat })?;
        let launched = self.suites.get(suite_idx).and_then(|suite| suite.as_ref()).ok_or_else(|| OneError::NoRow { row: flat })?;
        launched.run(loc.row, budget, output, signals).await
    }

    fn pump_bins(&self, not_served: &mut dyn FnMut(u32, crate::test_bins::BinServeError)) -> Result<bool, OneError> {
        let Some(first) = self.suites.iter().find_map(|s| s.as_ref()) else { return Ok(false) };
        let Some(bins) = first.bins else { return Ok(false) };
        let mut bins = bins.borrow_mut();
        let pumped = bins.pump(first.cx, first.clock, first.ids, first.watch);
        for why in bins.not_served() {
            // A test's own failure names its spawning test; one naming no row of this run is
            // blaze's own fault and stops the command.
            match why.owner.and_then(|(suite, row)| self.flat_of(suite, row)) {
                Some(row) => not_served(row, why),
                None => return Err(OneError::BinServe(why)),
            }
        }
        pumped.map_err(OneError::BinServe)
    }

    fn flat_of(&self, suite: u32, row: u32) -> Option<u32> {
        self.rows
            .iter()
            .position(|loc| loc.suite.0 == suite && loc.row == row)
            .and_then(|idx| u32::try_from(idx).ok())
    }
}

/// Custom harnesses own their arguments. Standard harnesses can be ruled out before
/// walking their crate closures or looking up their cache heads.
pub(crate) fn suite_matches_plan(unit: TestUnit<'_>, plan: &blaze_run::plan::Config<'_>) -> Result<bool, DriveError> {
    if !unit.tests.harnessed() {
        return Ok(true);
    }
    for at in 0..unit.tests.len() {
        let row = record_row(unit.tests, at)?;
        if plan.matches_test(row.path, row.ignore.is_some()) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Cheap suite descriptor sufficient for `TestCache::open` and `TestLoop` planning without
/// linking native images or opening crate names records.
#[derive(Clone, Copy)]
pub(crate) struct SuiteSpec<'s> {
    pub unit: TestUnit<'s>,
    pub builder: Builder,
    /// Absent for a filtered suite, which retains its inventory index but has no cache slot.
    pub digests: Option<crate::test_cache::SuiteDigests>,
    /// Grants and host execution inputs hashed into `suite_id` and `test_id` (Rule 21).
    pub grants_digest: [u8; 32],
}

/// Outcome of the pure `TestCache` + `TestLoop` planning pass ([`prepare_suites`]).
pub(crate) enum PreparedSuites<'a, 'm, D: blaze_core::Driver> {
    /// Every targeted test hit `TestCache` (or was ignored/filtered/empty): `TestCache` has
    /// already committed and printed the closing line with zero code workers, zero launcher
    /// spawns, zero `$TMPDIR` syscalls, and zero native-image / names-record setup.
    Done(Status),
    /// At least one test requires execution; only suites where [`DirtySuites::is_suite_dirty`] is
    /// `true` need `Suite` materialization (`image_for`, `crates_of`, `names_in`, `package_run`).
    Dirty(DirtySuites<'a, 'm, D>),
}

/// State carried from the pure `TestCache` pass into dirty-test execution ([`DirtySuites::run`]).
pub(crate) struct DirtySuites<'a, 'm, D: blaze_core::Driver> {
    cache: crate::test_cache::TestCache<'a, 'm, D>,
    machine: TestLoop<'a, 'a>,
    pending_runs: Scratch<'a, Effect<'a>>,
    locations: &'a [Location],
    suite_meta: &'a [SuiteTuiMeta<'a>],
    suite_cone_meta: &'a [Option<(ContentId, crate::affected_tests::ConfigDigest)>],
    prior_not_kept: &'a [bool],
    dirty_suites: &'a [bool],
    checkout: crate::test_cache::CheckoutHash,
    steps_left: usize,
    most: usize,
    alloc: Alloc<'a>,
    grants_wire: Option<&'a str>,
    backing_heads: Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
    nocapture: bool,
    explicit_process_mode: bool,
}

impl<'a, 'm, D: blaze_core::Driver> DirtySuites<'a, 'm, D> {
    /// Attaches an encoded `__BLAZE_GRANTS` wire string to forward into every spawned test process.
    pub(crate) fn with_grants_wire(mut self, grants_wire: Option<&'a str>) -> Self {
        self.grants_wire = grants_wire;
        self
    }

    /// Attaches check's standing frozen `BZFZ` dependency head store so every suite's
    /// [`SharedLazyFront`] and workspace binary server serves pre-frozen dependency heads directly
    /// from CAS without re-lowering `core`/`alloc`/`std`/dep signatures.
    pub(crate) fn with_backing_heads(
        mut self,
        backing_heads: Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
    ) -> Self {
        self.backing_heads = backing_heads;
        self
    }

    /// Disables the live alt-screen TUI for `--nocapture`.
    pub(crate) fn with_nocapture(mut self, nocapture: bool) -> Self {
        self.nocapture = nocapture;
        self
    }

    /// Records whether the caller explicitly forced OS process isolation via `BLAZE_TEST_PROCESSES`.
    pub(crate) fn with_explicit_process_mode(mut self, explicit: bool) -> Self {
        self.explicit_process_mode = explicit;
        self
    }

    /// Whether suite `index` has at least one runnable test that missed `TestCache`.
    pub(crate) fn is_suite_dirty(&self, index: usize) -> bool {
        self.dirty_suites.get(index).copied().unwrap_or(false)
    }

    /// Number of initial `Effect::Run` dispatches queued in `pending_runs`.
    #[cfg(test)]
    pub(crate) fn pending_count(&self) -> usize {
        self.pending_runs.len()
    }
}

/// Opens `TestCache` and resolves all pure `Effect::Look` cache checks BEFORE materializing
/// per-suite native images/names records, spawning code workers, or creating `$TMPDIR` folders:
/// - When every targeted test hits `TestCache` (0 tests left to run), commits `TestCache` and
///   returns [`PreparedSuites::Done`] with ZERO worker/process spawns and ZERO setup overhead.
/// - When some tests are dirty, returns [`PreparedSuites::Dirty`] naming the exact subset of
///   suites that need execution so clean suites pay zero setup.
#[expect(clippy::too_many_arguments, reason = "pure cache-resolution edge takes the suite specs, run ids, and cache handles")]
pub(crate) fn prepare_suites<'a, 'm: 'a, D: blaze_core::Driver>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    out: &bstd::out::Out,
    specs: &[SuiteSpec<'a>],
    ids: &RunIds<'_>,
    certificate: &crate::start_list::Certificate,
    tools_digest: [u8; 32],
    config: LoopConfig<'a>,
    check_errors: u32,
    args: &[&str],
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    watch: &dyn Watch,
    bump: blaze_own::Bump<'a>,
) -> Result<PreparedSuites<'a, 'm, D>, DriveError> {
    let sel_cx = cx.span("blaze test: check test cache");
    let now = || Nanos(u64::try_from(clock.now().since_start().as_nanos()).unwrap_or(u64::MAX));
    let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
        watch.see(blaze_screen::Step::Says);
        for chunk in bytes.utf8_chunks() {
            out.write(&sel_cx, chunk.valid()).map_err(|_| DriveError::Print)?;
            if !chunk.invalid().is_empty() {
                out.write(&sel_cx, "\u{FFFD}").map_err(|_| DriveError::Print)?;
            }
        }
        Ok(())
    };
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Testing));
    let prepared = prepare_suites_with(specs, ids, certificate, tools_digest, config, check_errors, args, lent, &now, &mut print, bump)?;
    if matches!(prepared, PreparedSuites::Done(_)) {
        watch.see(blaze_screen::Step::Says);
    }
    Ok(prepared)
}

/// Sans-IO core of [`prepare_suites`]: resolves `TestCache` and pure `TestLoop` effects over an
/// injected clock and print sink so tests can verify the zero-spawn fast path deterministically.
#[expect(clippy::too_many_arguments, reason = "sans-IO test-cache preparation core")]
pub(crate) fn prepare_suites_with<'a, 'm: 'a, D: blaze_core::Driver>(
    specs: &[SuiteSpec<'a>],
    ids: &RunIds<'_>,
    certificate: &crate::start_list::Certificate,
    tools_digest: [u8; 32],
    config: LoopConfig<'a>,
    check_errors: u32,
    args: &[&str],
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    now: &dyn Fn() -> Nanos,
    print: &mut dyn FnMut(&[u8]) -> Result<(), DriveError>,
    bump: blaze_own::Bump<'a>,
) -> Result<PreparedSuites<'a, 'm, D>, DriveError> {
    prepare_suites_with_opts(
        specs,
        ids,
        certificate,
        tools_digest,
        config,
        check_errors,
        args,
        lent,
        crate::test_cache::OpenOpts::default(),
        now,
        print,
        bump,
    )
}

/// Sans-IO [`prepare_suites_with`] accepting explicit [`crate::test_cache::OpenOpts`] (per-checkout
/// head identity, `O(edited_items)` `changed_items`, and checkout-relative `ReadSource`).
#[expect(clippy::too_many_arguments, reason = "sans-IO test-cache preparation core with OpenOpts")]
pub(crate) fn prepare_suites_with_opts<'a, 'm: 'a, D: blaze_core::Driver>(
    specs: &[SuiteSpec<'a>],
    ids: &RunIds<'_>,
    certificate: &crate::start_list::Certificate,
    tools_digest: [u8; 32],
    config: LoopConfig<'a>,
    check_errors: u32,
    args: &[&str],
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    opts: crate::test_cache::OpenOpts<'a, '_>,
    now: &dyn Fn() -> Nanos,
    print: &mut dyn FnMut(&[u8]) -> Result<(), DriveError>,
    bump: blaze_own::Bump<'a>,
) -> Result<PreparedSuites<'a, 'm, D>, DriveError> {
    let alloc = bump.alloc();
    let checkout = opts.checkout;
    #[cfg(test)]
    let ignore_grants = opts.plant == crate::test_cache::TestCachePlant::IgnoreGrantsDigest;
    let (mut cache, heads_vec, postings_list, moved) =
        crate::test_cache::TestCache::open_with(lent, specs, ids, certificate, tools_digest, opts, alloc)?;
    let heads: &'a [Head<'a>] = bump.alloc_slice_copy(heads_vec.as_slice());
    let postings = crate::affected_tests::moved_postings(moved.as_slice(), postings_list.as_slice(), bump)
        .map_err(|error| LoopError::Postings { suite: SuiteId(u32::MAX), error })?;
    let capacity = specs.iter().filter(|spec| spec.digests.is_some())
        .try_fold(0usize, |n, spec| n.checked_add(spec.unit.tests.len()))
        .ok_or_else(|| DriveError::TooManyRows { count: usize::MAX })?;
    let mut locations_bump: Vec<Location, blaze_own::Bump<'a>> = Vec::with_capacity_in(capacity, bump);
    let mut prior_not_kept = Vec::with_capacity_in(capacity, bump);
    let mut owners_bump: Vec<SuiteId, blaze_own::Bump<'a>> = Vec::with_capacity_in(capacity, bump);
    let mut suite_meta_bump: Vec<SuiteTuiMeta<'a>, blaze_own::Bump<'a>> = Vec::with_capacity_in(specs.len(), bump);
    let mut suite_cone_meta_bump = Vec::with_capacity_in(specs.len(), bump);
    let mut rows = with alloc = alloc { Scratch::with_capacity(capacity) };
    let mut row_meta: Scratch<'a, (TestId, SuiteId, bool, bool)> = with alloc = alloc { Scratch::with_capacity(capacity) };
    let mut filtered = 0u32;
    for (index, spec) in specs.iter().enumerate() {
        let unit = spec.unit;
        let tests = unit.tests;
        let Some(digests) = spec.digests else {
            let count = u32::try_from(tests.len()).map_err(|_| DriveError::TooManyRows { count: tests.len() })?;
            filtered = filtered.checked_add(count).ok_or_else(|| DriveError::TooManyRows {
                count: usize::try_from(filtered).unwrap_or(usize::MAX).saturating_add(tests.len()),
            })?;
            suite_meta_bump.push(SuiteTuiMeta { package: unit.package, target: unit.target, total: 0 });
            suite_cone_meta_bump.push(None);
            continue;
        };
        let suite_id = SuiteId(u32::try_from(index).map_err(|_| DriveError::TooManyRows { count: specs.len() })?);
        #[cfg(test)]
        let effective_grants = if ignore_grants {
            crate::test_cache::grants_digest(None)
        } else {
            spec.grants_digest
        };
        #[cfg(not(test))]
        let effective_grants = spec.grants_digest;
        let cas_suite_id = crate::test_cache::suite_id(unit, &spec.builder, effective_grants);
        let cfg_digest = crate::affected_tests::ConfigDigest(digests.suite_cert);
        suite_cone_meta_bump.push(Some((cas_suite_id, cfg_digest)));
        let mut suite_selected = 0u32;
        for at in 0..tests.len() {
            let raw = record_row(tests, at)?;
            // Custom harnesses receive the raw arguments themselves.
            if tests.harnessed() && !config.plan.matches_test(raw.path, raw.ignore.is_some()) {
                filtered = filtered
                    .checked_add(1)
                    .ok_or_else(|| DriveError::TooManyRows { count: usize::try_from(u32::MAX).unwrap_or(usize::MAX).saturating_add(1) })?;
                continue;
            }
            let mut row = asked(unit, raw, &spec.builder, effective_grants, args, config.output);
            if specs.len() > 1 {
                let mut path: String<blaze_own::Bump<'a>> = String::new_in(bump);
                blaze_own::text::format_into(&mut path, format_args!("{}/{}/{}", unit.package, unit.target, row.path));
                row.path = path.into_bump_str();
            }
            suite_selected = suite_selected.saturating_add(1);
            with alloc = alloc {
                row_meta.push((row.test, suite_id, row.ignore.is_some(), row.bench));
                rows.push(row);
            }
            owners_bump.push(suite_id);
            prior_not_kept.push(heads.get(index).and_then(|head| head.row(row.test))
                .map_or(false, |prior| matches!(prior.kept.last, blaze_run::plan::Last::NotKept(_))));
            locations_bump.push(Location { suite: suite_id, row: u32::try_from(at).map_err(|_| DriveError::TooManyRows { count: tests.len() })? });
        }
        suite_meta_bump.push(SuiteTuiMeta { package: unit.package, target: unit.target, total: suite_selected });
    }
    let owners: &'a [SuiteId] = owners_bump.into_bump_slice();
    let locations: &'a [Location] = locations_bump.into_bump_slice();
    let suite_meta: &'a [SuiteTuiMeta<'a>] = suite_meta_bump.into_bump_slice();
    cache.set_owners(rows.as_slice(), owners);

    let most = STEPS_FIXED.saturating_add(STEPS_PER_TEST.saturating_mul(rows.len()));
    let mut machine = TestLoop::new(config, alloc)?;
    let mut out_effects: Scratch<'a, Effect<'a>> = with alloc = alloc { Scratch::new() };
    let mut effects: Scratch<'a, Effect<'a>> = with alloc = alloc { Scratch::new() };
    let mut pending_runs: Scratch<'a, Effect<'a>> = with alloc = alloc { Scratch::new() };
    let mut looked_misses: Scratch<'a, TestId> = with alloc = alloc { Scratch::new() };
    machine.begin_inventory(rows, owners, heads, postings, moved.as_slice(), filtered, now(), &mut out_effects)?;
    machine.step(Event::Checked { errors: check_errors }, now(), &mut out_effects)?;
    let mut steps_used = 0usize;
    let mut done = None;
    while !out_effects.is_empty() {
        if steps_used >= most {
            return Err(DriveError::Steps { most });
        }
        steps_used += 1;
        core::mem::swap(&mut out_effects, &mut effects);
        for effect in effects.iter() {
            match *effect {
                Effect::Open { suite } => return Err(DriveError::NoSuite { suite }),
                Effect::Moved { .. } => return Err(DriveError::NoHead { effect: "the moved asks" }),
                Effect::Look { suite, test, row } => {
                    let found = look_test_pass(&machine, &cache, suite, test, row, print, alloc)?;
                    if !found {
                        with alloc = alloc { looked_misses.push(test); }
                    }
                    machine.step(Event::Looked { test, found }, now(), &mut out_effects)?;
                }
                Effect::Run { suite, test, row, deadline } => with alloc = alloc {
                    pending_runs.push(Effect::Run { suite, test, row, deadline });
                },
                Effect::Kill { suite, test } => with alloc = alloc {
                    pending_runs.push(Effect::Kill { suite, test });
                },
                Effect::File { suite, test, address, slot, ref bytes, ref output } => {
                    if let Some(output) = output {
                        cache.put_pass_output(output.as_slice())?;
                    }
                    cache.file(suite, test, address, slot, bytes.as_slice())?;
                }
                Effect::Flaky { suite, finding } => cache.flaky(suite, finding.flaky.test)?,
                Effect::WriteHead { suite, ref bytes } => cache.head(suite, bytes.as_slice())?,
                Effect::WritePostings { suite, ref bytes } => cache.postings(suite, bytes.as_slice())?,
                Effect::Print { ref text } => print(text.as_slice())?,
                Effect::Done { status } => done = Some(status),
            }
        }
        effects.clear();
    }
    if let Some(status) = done {
        cache.commit(ids)?;
        return Ok(PreparedSuites::Done(status));
    }
    if pending_runs.is_empty() {
        return Err(DriveError::Stalled);
    }

    // Identify the exact subset of suites with at least one runnable test that missed `TestCache`
    // (including tests still queued behind `config.plan.width` inside `TestLoop`).
    looked_misses.sort_unstable();
    let mut dirty_bump: Vec<bool, blaze_own::Bump<'a>> = Vec::with_capacity_in(specs.len(), bump);
    dirty_bump.resize(specs.len(), false);
    for effect in pending_runs.iter() {
        if let Effect::Run { row, .. } = effect {
            let Ok(row_idx) = usize::try_from(*row) else { continue };
            let Some(loc) = locations.get(row_idx) else { continue };
            let Ok(suite_idx) = usize::try_from(loc.suite.0) else { continue };
            if let Some(flag) = dirty_bump.get_mut(suite_idx) {
                *flag = true;
            }
        }
    }
    for &(test_id, owner, is_ignored, is_bench) in row_meta.iter() {
        let Ok(suite_idx) = usize::try_from(owner.0) else { continue };
        if dirty_bump.get(suite_idx).copied().unwrap_or(false) {
            continue;
        }
        if is_bench && !config.plan.benches {
            continue;
        }
        if is_ignored && config.plan.ignored == blaze_run::plan::Ignored::Skip {
            continue;
        }
        let dirty = if config.plan.run_all {
            true
        } else {
            match heads.get(suite_idx).and_then(|head| head.row(test_id)) {
                None => true,
                Some(row) => match row.kept.last {
                    blaze_run::plan::Last::Failed | blaze_run::plan::Last::NotKept(_) => true,
                    blaze_run::plan::Last::Passed { .. } | blaze_run::plan::Last::Unsettled { .. } => {
                        looked_misses.binary_search(&test_id).is_ok()
                    }
                },
            }
        };
        if let Some(flag) = dirty_bump.get_mut(suite_idx).filter(|_| dirty) {
            *flag = true;
        }
    }
    Ok(PreparedSuites::Dirty(DirtySuites {
        cache,
        machine,
        pending_runs,
        locations,
        suite_meta,
        suite_cone_meta: suite_cone_meta_bump.into_bump_slice(),
        prior_not_kept: prior_not_kept.into_bump_slice(),
        dirty_suites: dirty_bump.into_bump_slice(),
        checkout,
        steps_left: most.saturating_sub(steps_used),
        most,
        alloc,
        grants_wire: None,
        backing_heads: None,
        nocapture: false,
        explicit_process_mode: false,
    }))
}

impl<'a, 'm> DirtySuites<'a, 'm, bstd::io::LentDriver> {
    /// Executes the remaining dirty tests across the materialized dirty suites (`Some(Suite)` for
    /// every suite where [`Self::is_suite_dirty`] is `true`, `None` for clean cached suites),
    /// spawning code workers only when `CODES == Pooled` and more than one dirty test runs in
    /// parallel, then commits `TestCache`.
    #[expect(clippy::too_many_arguments, reason = "the command supplies the dirty suites and specific runtime capabilities")]
    pub(crate) fn run<'h, 'id: 'h>(
        mut self,
        cx: &Cx,
        fs: &'a bstd::fs::Fs,
        env: Option<&bstd::env::Env>,
        host: &bstd::host::Host,
        clock: &bstd::clock::Clock,
        rng: &mut bstd::rng::Rng,
        out: &bstd::out::Out,
        err: &bstd::out::Out,
        suites: &[Option<Suite<'_, 'h>>],
        bins: &[crate::test_bins::BinSuite<'a, 'h>],
        ids: &ReadableRunIds<'id>,
        typed: crate::engine_body_record::TypedFrom<'id>,
        certificate: crate::start_list::Certificate,
        config: LoopConfig<'a>,
        args: &[&str],
        lent: &CommandLent,
        root: &Dir<ReadWrite>,
        procs: crate::job_texts::Procs<'_>,
        heap: &'static blaze_own::Heap,
        watch: &dyn Watch,
        frame: &Frame,
    ) -> Result<Status, DriveError> {
        let sel_cx = cx.span("blaze test: selected suites");
        let tables = heap.alloc();
        let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
            watch.see(blaze_screen::Step::Says);
            for chunk in bytes.utf8_chunks() {
                out.write(&sel_cx, chunk.valid()).map_err(|_| DriveError::Print)?;
                if !chunk.invalid().is_empty() {
                    out.write(&sel_cx, "\u{FFFD}").map_err(|_| DriveError::Print)?;
                }
            }
            Ok(())
        };
        // The command's one make watch (rule 75: its clock started here, at the edge), handed to
        // every maker, the serial turns' and each code worker's (rule 16: a large or slow make's line).
        let make_watch = crate::run_parent::command_make_watch();
        let want_workers = desired_code_workers(TestHost::THIS.unix_sandbox(), cx.workers(), self.pending_runs.len(), bins.len());
        let total_fronts = suites.len().saturating_add(bins.len());
        let snapshot = crate::store::StoreSnapshot::from_lent(lent).map_err(DriveError::PolyCodeSnapshot)?;
        let backing_poly_code = crate::engine_seeds::StandingPolyCodeBacking::handle(snapshot, heap.shared());
        let mut fronts: Scratch<'static, SuiteFront> = with alloc = heap.alloc() { Scratch::with_capacity(total_fronts) };
        with alloc = heap.alloc() {
            fronts.extend_from_iter((0..total_fronts).map(|_| {
                SuiteFront::new(heap.shared(), self.backing_heads.clone(), Some(backing_poly_code.clone()))
            }));
        }
        let backing_heads = self.backing_heads.as_ref();
        let status = match CODES {
            Codes::Pooled if want_workers > 1 && cx.workers() > 1 => {
                let sync_typed = typed.sync_over(*ids);
                pooled(cx, err, clock, rng, suites, bins, fronts.as_slice(), sync_typed, want_workers, root, procs, heap, make_watch, |pool, bin_suite_base, bin_child_base, prefetch_child_base, prefetch_slots| {
                    run_dirty(
                        &sel_cx, fs, env, host, clock, err, suites, fronts.as_slice(), backing_heads, heap.shared(), bins, ids, typed, certificate, config, args, lent,
                        tables, watch, make_watch, frame, self.alloc, Some((pool, bin_suite_base, bin_child_base, prefetch_child_base, prefetch_slots)), &mut self.machine, self.pending_runs,
                        self.steps_left, self.most, self.locations, self.prior_not_kept, self.suite_meta, self.nocapture, self.explicit_process_mode, &mut self.cache, self.grants_wire, &mut print,
                    )
                })
            }
            Codes::Serial | Codes::Pooled => {
                let no_pool: Option<TestPool<'_, '_, '_>> = None;
                run_dirty(
                    &sel_cx, fs, env, host, clock, err, suites, fronts.as_slice(), backing_heads, heap.shared(), bins, ids, typed, certificate, config, args, lent,
                    tables, watch, make_watch, frame, self.alloc, no_pool, &mut self.machine, self.pending_runs,
                    self.steps_left, self.most, self.locations, self.prior_not_kept, self.suite_meta, self.nocapture, self.explicit_process_mode, &mut self.cache, self.grants_wire, &mut print,
                )
            }
        }?;
        self.cache.commit(ids)?;
        // The command status aggregates all suites. Only a row's own verdict
        // can authorize reuse, and filtered or refused rows have no verdict.
        use crate::affected_tests::TestPassState;
        use blaze_run::plan::Outcome;
        let mut outcomes = with alloc = self.alloc { Scratch::with_capacity(self.machine.entries().len()) };
        for entry in self.machine.entries() {
            let flat = self.machine.ordinal(entry.test)?;
            let missing = || DriveError::One(OneError::NoRow { row: flat });
            let at = usize::try_from(flat).map_err(|_| missing())?;
            let location = self.locations.get(at).ok_or_else(missing)?;
            with alloc = self.alloc { outcomes.push(((location.suite.0, location.row), entry.outcome)); }
        }
        outcomes.sort_unstable_by_key(|&(key, _)| key);
        for (index, suite) in suites.iter().enumerate() {
            let Some(suite) = suite.as_ref() else { continue };
            let Some(&Some((cas_suite_id, cfg_digest))) = self.suite_cone_meta.get(index) else { continue };
            let mut cone_builder = crate::affected_tests::TestConeBuilder::new(self.alloc);
            let suite_u32 = u32::try_from(index).map_err(|_| DriveError::TooManyRows { count: suites.len() })?;
            let suite_anchor = lib_key_to_item_key(LibKey(suite.unit.key.0));
            let suite_digest = crate::affected_tests::ItemDigest(suite.unit.key.0.0);
            cone_builder.add_item(suite_anchor, suite_digest);
            for row_idx in 0..suite.unit.tests.len() {
                let row = record_row(suite.unit.tests, row_idx)?;
                let row_idx = u32::try_from(row_idx).map_err(|_| DriveError::TooManyRows { count: suite.unit.tests.len() })?;
                let test_item = lib_key_to_item_key(row.key);
                let item_digest = crate::affected_tests::ItemDigest(row.key.0.0);
                cone_builder.add_item(test_item, item_digest);
                cone_builder.add_edge(test_item, suite_anchor);
                let verdict = outcomes.binary_search_by_key(&(suite_u32, row_idx), |&(key, _)| key);
                let last_state = match verdict.map(|at| outcomes[at].1) {
                    Ok(Outcome::Cached(_) | Outcome::Passed { kept: Ok(()), .. }) => {
                        // Hash the same sorted, distinct nodes as the edge recorded above.
                        let mut cone = [(test_item, item_digest), (suite_anchor, suite_digest)];
                        cone.sort_unstable_by_key(|&(item, _)| item);
                        let count = if test_item == suite_anchor { 1 } else { 2 };
                        TestPassState::Passed {
                            pass_digest: crate::affected_tests::compute_test_pass_digest(test_item, cfg_digest, &cone[..count]),
                        }
                    }
                    Ok(Outcome::Passed { kept: Err(_), .. }) => TestPassState::NotKept,
                    Ok(Outcome::Failed { .. }) => TestPassState::Failed,
                    Ok(Outcome::Ignored | Outcome::Bench) | Err(_) => TestPassState::Unverified,
                };
                cone_builder.add_test(crate::affected_tests::TestConeEntry {
                    test_item,
                    test_id: TestId(row.key.0.0),
                    suite_idx: suite_u32,
                    row_idx,
                    last_state,
                });
            }
            let cone_map = cone_builder.build(cfg_digest, self.alloc);
            crate::affected_tests::save_suite_cone(lent, cas_suite_id, self.checkout, &cone_map, self.alloc)
                .map_err(|why| DriveError::CacheStore {
                    what: "writing affected-test reachability cone",
                    why,
                })?;
        }
        Ok(status)
    }
}

/// [`DirtySuites::run`] under `Codes::Pooled` (D194 piece 2): spawns up to `want_workers` code
/// workers via [`CodePool::start_multi_suite`] (sharing one [`MultiSuitePool`] across both test
/// suites and `CARGO_BIN_EXE_*` helper binaries), runs `run`, then shuts down the pool and joins
/// the scope within [`END_WAIT`].
#[expect(clippy::too_many_arguments, reason = "the command supplies the suites, helper binaries, workers' inputs, and the run")]
fn pooled<'h, 'id: 'h, 'p>(
    cx: &Cx,
    err: &bstd::out::Out,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    suites: &[Option<Suite<'_, 'h>>],
    bins: &[crate::test_bins::BinSuite<'_, 'h>],
    fronts: &[SuiteFront],
    typed: crate::engine_body_record::SyncTypedFrom<'id>,
    want_workers: usize,
    root: &Dir<ReadWrite>,
    procs: crate::job_texts::Procs<'p>,
    heap: &'static blaze_own::Heap,
    make_watch: blaze_ladder::run::make_one::MakeWatch<'static>,
    run: impl FnOnce(&MultiSuitePool<'_, 'p>, u32, usize, usize, usize) -> Result<Status, DriveError>,
) -> Result<Status, DriveError> {
    let pool_cx = cx.span("blaze test: the command's code workers");
    let hash_seed = rng.next_u64();
    let have = pool_cx.workers();
    let avail = usize::try_from(have.saturating_sub(1)).unwrap_or(0);
    let Some(most) = core::num::NonZeroUsize::new(avail.min(want_workers).min(MAX_CODE_WORKERS)) else {
        return Err(DriveError::NoCodeWorkers { have });
    };
    let bin_suite_base = u32::try_from(suites.len()).map_err(|_| DriveError::TooManyRows { count: suites.len() })?;
    let total_suites = suites.len().saturating_add(bins.len());
    let _ = u32::try_from(total_suites).map_err(|_| DriveError::TooManyRows { count: total_suites })?;

    let mut sides: Scratch<'static, Option<SuiteSource<'_>>> = with alloc = heap.alloc() { Scratch::with_capacity(total_suites) };
    for (index, suite) in suites.iter().enumerate() {
        let front = fronts.get(index);
        with alloc = heap.alloc() {
            sides.push(suite.as_ref().zip(front).map(|(suite, front)| SuiteSource {
                crates: suite.crates,
                builder: suite.builder,
                make_watch,
                front,
                impl_shelf: suite.names.impl_shelf,
            }));
        }
    }
    for (idx, bin) in bins.iter().enumerate() {
        let front = fronts.get(suites.len().saturating_add(idx));
        with alloc = heap.alloc() {
            sides.push(front.map(|front| SuiteSource {
                crates: bin.crates,
                builder: bin.builder,
                make_watch,
                front,
                impl_shelf: bin.names.impl_shelf,
            }));
        }
    }
    let test_children: usize = suites.iter().map(|suite| suite.as_ref().map_or(0, |suite| suite.unit.tests.len())).sum();
    let bin_children: usize = if bins.is_empty() { 0 } else { crate::test_bins::MAX_CONNS };
    let prefetch_child_base = test_children.saturating_add(bin_children);
    let prefetch_slots = most.get().saturating_sub(1);
    let total_children = prefetch_child_base.checked_add(prefetch_slots)
        .ok_or_else(|| DriveError::TooManyRows { count: prefetch_child_base })?;
    let mut config = MultiSuiteConfig::new(total_children, most.get(), hash_seed);
    config.code_wait = CODE_WAIT;

    // The scope is linear: nothing returns between it and its join.
    let scope = pool_cx.scope();
    let (started, ended) = {
        match CodePool::start_multi_suite(
            &pool_cx,
            &scope,
            PoolClock::Bstd(clock),
            root,
            sides.as_slice(),
            typed,
            procs,
            config,
            heap,
        ) {
            Ok(pool) => {
                let slots = prefetch_slots.min(pool.worker_count().saturating_sub(1));
                let ran = run(&pool, bin_suite_base, test_children, prefetch_child_base, slots);
                let ended = pool.shutdown(END_WAIT);
                (Ok(ran), Some(ended))
            }
            Err(err) => (Err(err), None),
        }
    };
    let ending = pool_cx.until(Deadline::after(clock.now().since_start(), END_WAIT));
    let joined = scope.join(&ending).map_err(DriveError::CodeWorkers);
    let result = started.map_err(multi_suite_drive_error).and_then(|ran| ran);
    let (workers, relay) = match ended {
        Some((workers, fault)) => (
            workers.map(|_| ()).map_err(DriveError::CodeWorkers),
            match fault {
                Some(error) => Err(DriveError::Relay(error)),
                None => Ok(()),
            },
        ),
        None => (Ok(()), Ok(())),
    };
    // Keep the original error (especially Interrupted, which controls the exit
    // status) and report every additional failure at its own shutdown step.
    let finish = |result: Result<Status, DriveError>, step: &str, close: Result<(), DriveError>| {
        match (result, close) {
            (result, Ok(())) => result,
            (Ok(_), Err(error)) => Err(error),
            (Err(primary), Err(error)) => {
                if let Err(write_error) = err.line(cx, format_args!("additional failure while {step}: {error}")) {
                    bstd::error::ignored(write_error, Ignore::SecondClose);
                }
                bstd::error::ignored(error, Ignore::SecondClose);
                Err(primary)
            }
        }
    };
    let result = finish(result, "joining code workers", workers);
    let result = finish(result, "closing the code relay", relay);
    finish(result, "joining the worker scope", joined)
}

/// Before the first run of a suite's test (row `flat`), loads that suite's verified pairs into
/// its suite cache, once per suite (`loaded`), on a host with a sandbox. A row or suite outside
/// the selection and a refused or malformed verified record are returned, never read as nothing
/// verified (rule 3); a suite with no suite cache (`None`: none was built for it) loads nothing.
fn load_suite_verified_once<D: blaze_core::Driver>(
    flat: u32,
    active_cache: &mut crate::test_cache::TestCache<'_, '_, D>,
    locations: &[Location],
    loaded: &mut [bool],
    suite_caches: &[Option<RefCell<suite_cache::SuiteCache<'_>>>],
) -> Result<(), DriveError> {
    if !TestHost::THIS.unix_sandbox() {
        return Ok(());
    }
    let loc = usize::try_from(flat).ok().and_then(|i| locations.get(i)).ok_or_else(|| DriveError::One(OneError::NoRow { row: flat }))?;
    let suite_idx = usize::try_from(loc.suite.0).map_err(|_| DriveError::NoSuite { suite: loc.suite })?;
    let done = loaded.get_mut(suite_idx).ok_or_else(|| DriveError::NoSuite { suite: loc.suite })?;
    if *done {
        return Ok(());
    }
    *done = true;
    let Some(sc) = suite_caches.get(suite_idx).ok_or_else(|| DriveError::NoSuite { suite: loc.suite })? else { return Ok(()) };
    let mut sc = sc.borrow_mut();
    let (closed_set, ws_set) = sc.verified_sets_mut();
    active_cache.load_verified(loc.suite, closed_set, ws_set)?;
    Ok(())
}

/// The lines a stopped run says of its cause, before its summary ([`run_dirty`]): the test whose
/// process blaze could not serve (`failed`), the binary server's own failure (`unowned`), or
/// the turn that held the command thread past a silence (`longest`). `Ok(true)` when a test's
/// or the server's failure was said: the command's error is then [`DriveError::OneStopped`].
#[expect(clippy::too_many_arguments, reason = "the stop's three causes and what names a row are each the run's own")]
fn say_stopped(
    cx: &Cx,
    err: &bstd::out::Out,
    status: &Result<Status, DriveError>,
    failed: Option<&(u32, OneError)>,
    unowned: Option<&OneError>,
    longest: Option<Turn>,
    locations: &[Location],
    suites: &[Option<Suite<'_, '_>>],
) -> Result<bool, DriveError> {
    let one = DriveError::One;
    if let (Err(DriveError::Run(_)), Some((row, failed))) = (status, failed) {
        let row_idx = usize::try_from(*row).map_err(|_| one(OneError::NoRow { row: *row }))?;
        let location = locations.get(row_idx).ok_or_else(|| one(OneError::NoRow { row: *row }))?;
        let suite_idx = usize::try_from(location.suite.0).map_err(|_| DriveError::NoSuite { suite: location.suite })?;
        let unit = suites.get(suite_idx).and_then(|suite| suite.as_ref()).ok_or_else(|| DriveError::NoSuite { suite: location.suite })?.unit;
        let tests = unit.tests;
        let loc_row = usize::try_from(location.row).map_err(|_| one(OneError::NoRow { row: location.row }))?;
        let path = record_row(tests, loc_row)?.path;
        err.line(cx, format_args!("blaze test: the test `{}/{}/{path}` could not be run: {failed}", unit.package, unit.target)).map_err(|_| DriveError::Print)?;
        return Ok(true);
    }
    if let (Err(DriveError::Run(_)), Some(failed)) = (status, unowned) {
        err.line(cx, format_args!("blaze test: workspace binary server failed: {failed}")).map_err(|_| DriveError::Print)?;
        return Ok(true);
    }
    if let (Err(DriveError::Run(RunError::ZygoteSilent { .. })), Some(turn)) = (status, longest) {
        let row_idx = usize::try_from(turn.row).map_err(|_| one(OneError::NoRow { row: turn.row }))?;
        let location = locations.get(row_idx).ok_or_else(|| one(OneError::NoRow { row: turn.row }))?;
        let suite_idx = usize::try_from(location.suite.0).map_err(|_| DriveError::NoSuite { suite: location.suite })?;
        let unit = suites.get(suite_idx).and_then(|suite| suite.as_ref()).ok_or_else(|| DriveError::NoSuite { suite: location.suite })?.unit;
        let loc_row = usize::try_from(location.row).map_err(|_| one(OneError::NoRow { row: location.row }))?;
        let path = record_row(unit.tests, loc_row)?.path;
        err.line(cx, format_args!(
            "blaze test: the command thread, which serves every test's process, was held {}.{} s in one turn of `{}/{}/{path}` (row {}): {}; while a turn runs no test is answered (test_drive.rs `OneEach`)",
            turn.nanos / 1_000_000_000, turn.nanos % 1_000_000_000 / 100_000_000, unit.package, unit.target, turn.row, turn.doing,
        )).map_err(|_| DriveError::Print)?;
    }
    Ok(false)
}

/// The command's error when its run stopped with `stop` ([`run_dirty`]): `stop` itself, or
/// [`DriveError::OneStopped`] holding it when [`say_stopped`] named the test. What failed after
/// the stop (saying it, its summary, saving the verified binary pairs) is ignored by name
/// ([`Ignore::AfterStop`]), never returned in the stop's place.
fn stopped(stop: DriveError, said: Result<bool, DriveError>, summed: Result<(), DriveError>, bin_saved: Result<(), DriveError>) -> DriveError {
    let one_stopped = match said {
        Ok(one_stopped) => one_stopped,
        Err(why) => {
            bstd::error::ignored(why, Ignore::AfterStop);
            false
        }
    };
    if let Err(why) = summed {
        bstd::error::ignored(why, Ignore::AfterStop);
    }
    if let Err(why) = bin_saved {
        bstd::error::ignored(why, Ignore::AfterStop);
    }
    match stop {
        DriveError::Run(run) if one_stopped => DriveError::OneStopped { run },
        stop => stop,
    }
}

/// The first error of a run's closing steps when the run itself did not stop ([`run_dirty`]):
/// saying a stop, its summary, saving the verified binary pairs, in that order. A later one is
/// ignored by name ([`Ignore::SecondClose`]), never written over the first (a `?` on each
/// dropped the later ones).
fn first_close(said: Result<bool, DriveError>, summed: Result<(), DriveError>, bin_saved: Result<(), DriveError>) -> Result<(), DriveError> {
    let mut first: Option<DriveError> = None;
    if let Err(why) = said {
        first = Some(why);
    }
    if let Err(why) = summed {
        if first.is_none() {
            first = Some(why);
        } else {
            bstd::error::ignored(why, Ignore::SecondClose);
        }
    }
    if let Err(why) = bin_saved {
        if first.is_none() {
            first = Some(why);
        } else {
            bstd::error::ignored(why, Ignore::SecondClose);
        }
    }
    match first {
        None => Ok(()),
        Some(why) => Err(why),
    }
}

/// Removes the command's temp directory even when setup fails before tests run.
struct MineCleanup<'c, 't> {
    cx: &'c Cx,
    temps: &'t Dir<ReadWrite>,
    path: &'t Path,
}

impl Drop for MineCleanup<'_, '_> {
    fn drop(&mut self) {
        let _ = crate::gc::remove_tree_best_effort(self.cx, self.temps, self.path);
    }
}

#[inline]
fn lib_key_to_item_key(key: LibKey) -> ItemKey {
    let mut b = [0u8; 16];
    b.copy_from_slice(&key.0.0[..16]);
    ItemKey(u128::from_be_bytes(b))
}

/// Live SFI/isolation probe wired into [`crate::jit_test_runner::HybridJitZygotes`] during
/// [`run_dirty`]: routes pure self-contained Lean-4 SFI verified `CodeRecord`s directly to the
/// zero-fork in-process executor while sending tests requiring OS process isolation to `OneEach`.
struct LiveRowSfiProbe<'r, 's, 'h, 'a> {
    suites: &'r [Option<Suite<'s, 'h>>],
    suite_caches: &'r [Option<RefCell<suite_cache::SuiteCache<'h>>>],
    roots_caches: &'r [Option<RefCell<RootsCache<'a>>>],
    locations: &'r [Location],
    prior_not_kept: &'r [bool],
    nocapture: bool,
    explicit_process_mode: bool,
    alloc: Alloc<'a>,
}

impl LiveRowSfiProbe<'_, '_, '_, '_> {
    /// Borrow the exact entry validated by EntryCheck, leaving it for the launcher
    /// if this row requires a process. The publication borrow cannot escape the call.
    fn with_pure_root<T>(&self, loc: Location, visit: impl FnOnce(&[u8]) -> T) -> Option<T> {
        let suite = usize::try_from(loc.suite.0).ok()?;
        let roots = self.roots_caches.get(suite)?.as_ref()?;
        let head = roots.borrow().rows.get(&loc.row)?.head();
        let cache = self.suite_caches.get(suite)?.as_ref()?.borrow();
        Some(visit(cache.cached_pure_code_for_root(head)?))
    }
}

impl crate::jit_test_runner::RowSfiProbe for LiveRowSfiProbe<'_, '_, '_, '_> {
    fn classify_row(&self, flat: u32) -> crate::jit_test_runner::IsolationRoute {
        use crate::jit_test_runner::{
            IsolatedReason, IsolationRoute, TestIsolationInput, classify_test_isolation,
            verify_sfi_test_record,
        };

        let Ok(index) = usize::try_from(flat) else {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        };
        let Some(loc) = self.locations.get(index).copied() else {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        };
        let Some(suite_idx) = usize::try_from(loc.suite.0).ok() else {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        };
        let Some(suite) = self.suites.get(suite_idx).and_then(|s| s.as_ref()) else {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        };
        let Ok(Some(row)) = suite.unit.tests.row(usize::try_from(loc.row).unwrap_or(usize::MAX)) else {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        };
        // SFI only reports an unwind. Message expectations require the launcher payload.
        if matches!(row.should_panic, blaze_scope::tests_record::ShouldPanic::WithMessage(_)) {
            return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
        }
        let eager_native = suite.native.ok().flatten().map_or(false, |send| {
            send.load_mode == crate::engine_native::NativeLoadMode::Eager || !suite.unit.tests.harnessed()
        });
        // A prior refusal of any kind requires the launcher to retrace or restore an image.
        let prior = self.prior_not_kept.get(index).copied().unwrap_or(true);
        let input = TestIsolationInput {
            path: row.path,
            harnessed: suite.unit.tests.harnessed(),
            eager_native,
            expose_bins: suite.unit.expose_bins,
            explicit_isolated_attr: false,
            mutates_env_or_cwd: false,
            spawns_subprocess: false,
            prior_not_kept: prior.then_some(NotKept::Untraced),
            nocapture: self.nocapture,
            explicit_process_mode: self.explicit_process_mode,
        };
        classify_test_isolation(&input, || {
            self.with_pure_root(loc, |bytes| verify_sfi_test_record(bytes, self.alloc).is_ok())
                .unwrap_or(false)
        })
    }

    fn run_in_process_row<'a>(
        &self,
        flat: u32,
        budget: Nanos,
        alloc: Alloc<'a>,
    ) -> Option<crate::jit_test_runner::TestExecOutcome<'a>> {
        let loc = usize::try_from(flat).ok().and_then(|idx| self.locations.get(idx)).copied()?;
        self.with_pure_root(loc, |bytes| crate::jit_test_runner::execute_sfi_code_record(bytes, budget, alloc))
    }
}

#[expect(clippy::too_many_arguments, reason = "the command supplies the dirty test loop, records, and specific runtime capabilities")]
fn run_dirty<'a, 'r, 'm, 'h, 'id: 'h, 'p, 's, 'n, D: blaze_core::Driver>(
    cx: &Cx,
    fs: &'a bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    err: &bstd::out::Out,
    suites: &[Option<Suite<'_, 'h>>],
    fronts: &[SuiteFront],
    backing_heads: Option<&blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
    shared_alloc: SharedAlloc<'static>,
    bins: &[crate::test_bins::BinSuite<'a, 'h>], ids: &ReadableRunIds<'id>, typed: crate::engine_body_record::TypedFrom<'h>, certificate: crate::start_list::Certificate, config: LoopConfig<'r>,
    args: &[&str], lent: &CommandLent, tables: Alloc<'static>, watch: &dyn Watch, make_watch: blaze_ladder::run::make_one::MakeWatch<'static>, frame: &Frame,
    alloc: Alloc<'a>, pool: Option<TestPool<'p, 's, 'n>>, machine: &mut TestLoop<'a, 'r>, pending_runs: Scratch<'a, Effect<'a>>,
    steps_left: usize, most: usize, locations: &[Location], prior_not_kept: &[bool], suite_meta: &[SuiteTuiMeta<'a>], nocapture: bool, explicit_process_mode: bool, cache: &mut crate::test_cache::TestCache<'a, 'm, D>,
    grants_wire: Option<&str>,
    print: &mut dyn FnMut(&[u8]) -> Result<(), DriveError>,
) -> Result<Status, DriveError> {
    let env = env.ok_or_else(|| DriveError::Missing(bstd::io::Missing { capability: "env" }))?;
    let one = DriveError::One;
    if TestHost::THIS == TestHost::WindowsArm64
        && (grants_wire.is_some() || !bins.is_empty()
            || suites.iter().flatten().any(|s| !s.unit.tests.harnessed() || matches!(s.native, Ok(Some(_)))))
    {
        return Err(one(OneError::Profile { why: Box::from("Windows ARM64 requires harnessed tests without grants, native libraries or binary helpers") }));
    }
    // 1. The records folder and this command's test folder, under the canonical home root
    // (`$BLAZE_HOME` overriding `$HOME/.blaze`, rule 75: read here, at the edge). Per-suite
    // subfolders are created lazily on first run.
    // Match the store's precedence, including USERPROFILE and LOCALAPPDATA on Windows.
    let home_root = crate::store::HomeRoot::from_env(Some(env)).map_err(|why| {
        let text = bstd::mem::format_in!(frame, "{why}");
        bstd::error::ignored(why, Ignore::HomeEnvironment);
        one(OneError::HomeEnvironment(Box::from(text.as_str())))
    })?.ok_or_else(|| one(OneError::NoHome))?;
    let home_blaze = home_root.open_dir(cx, fs).map_err(|why| one(OneError::Home(why)))?;
    let test = made_or_there(cx, &home_blaze, "test").map_err(one)?;
    let temps = made_or_there(cx, &test, "tmp").map_err(one)?;
    let command = blaze_own::text::format(frame, core::format_args!("{}-{}", host.pid(), clock.now().since_start().as_nanos()));
    let command_path = Path::new(command.as_str()).map_err(|why| one(OneError::Path(why)))?;
    let mine = temps.make_dir(cx, &command_path, Durable::No).map_err(|why| one(OneError::Temp(why)))?;
    let _mine_cleanup = MineCleanup { cx, temps: &temps, path: &command_path };
    let store = home_root.format_subpath(RECORDS, frame);
    let extents = home_root.format_subpath(blaze_paths::home::EXTENTS, frame);
    let boot = TestBoot {
        certificate,
        home: home_root,
        fs,
        path: extents.as_str(),
        // Linux opens the image after masking temporary mounts. Preserve confinement.
        #[cfg(target_os = "linux")]
        visible: blaze_sys::linux::confine::masked_prefix_len(extents.as_bytes()).is_none(),
        #[cfg(not(target_os = "linux"))]
        visible: true,
        dir: core::cell::OnceCell::new(),
        roots: RefCell::new(with alloc = alloc { Scratch::new() }),
    };
    // 2. The launcher beside this binary, the spawner, the command's environment.
    let exe = host.exe().map_err(DriveError::Missing)?;
    if TestHost::THIS == TestHost::WindowsArm64 && !crate::engine_start::windows_run::compiler_drive_path(&exe) {
        return Err(one(OneError::Profile { why: Box::from("the Windows ARM64 test launcher requires a local absolute compiler path") }));
    }
    let launcher = crate::own_process::launcher_beside(&exe, frame).map_err(|why| one(OneError::Launcher(why)))?;
    if TestHost::THIS.unix_sandbox() && !launcher_there(cx, fs, launcher.as_str(), frame).map_err(one)? {
        return Err(one(OneError::NoLauncher { launcher: Box::from(launcher.as_str()), exe: Box::from(&*exe) }));
    }
    let spawner = host.spawner().map_err(DriveError::Missing)?;
    let mut vars = with alloc = alloc { Scratch::new() };
    if TestHost::THIS.unix_sandbox() {
        with alloc = alloc { vars.extend_from_iter(env.each()); }
    }
    let sock_nonce = u64::try_from(clock.now().since_start().as_nanos()).unwrap_or(0)
        ^ (u64::from(host.pid()).rotate_left(32));
    let bin_fronts = fronts.get(suites.len()..).unwrap_or(&[]);
    let bin_pool = pool.map(|(pool, suite_base, child_base, ..)| crate::test_bins::BinPool {
        pool,
        suite_base,
        child_base,
        shared_alloc,
    });
    let bin_server = if !bins.is_empty() && TestHost::THIS.unix_sandbox() {
        Some(RefCell::new(
            crate::test_bins::BinServer::start(
                cx,
                fs,
                home_root,
                sock_nonce,
                launcher.as_str(),
                store.as_str(),
                bins,
                bin_fronts,
                bin_pool,
                lent,
                &certificate,
                typed,
                tables,
                make_watch,
                backing_heads,
                shared_alloc,
                frame,
                alloc,
            )
            .map_err(|err| one(OneError::Bins(err)))?,
        ))
    } else {
        None
    };
    let temps_root = home_root.format_subpath(TEMPS, frame);
    let mut dirs = with alloc = alloc { Scratch::with_capacity(suites.len()) };
    for (index, suite) in suites.iter().enumerate() {
        if suite.is_some() {
            let dir = LazySuiteDir::new(&mine, index);
            let temp = blaze_own::text::format(frame, core::format_args!("{}/{}/{index}", temps_root.as_str(), command.as_str()));
            with alloc = alloc { dirs.push(Some((dir, temp))); }
        } else {
            with alloc = alloc { dirs.push(None); }
        }
    }
    // 3. Lazy per-suite `SuiteCache` shells (`load_verified` deferred until a suite runs a test),
    // allocated ONLY for dirty suites.
    let mut child_base = 0usize;
    let entered_sink: RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>> = RefCell::new(with alloc = alloc { Scratch::new() });
    let read_sink: RefCell<Scratch<'a, (SuiteId, crate::test_cache::RecordedRead<'a>)>> = RefCell::new(with alloc = alloc { Scratch::new() });
    let mut suite_caches = with alloc = alloc { Scratch::with_capacity(suites.len()) };
    let mut roots_caches = with alloc = alloc { Scratch::with_capacity(suites.len()) };
    let share_front = pool.is_some() || backing_heads.is_some();
    for (index, suite) in suites.iter().enumerate() {
        match suite {
            Some(suite) => {
                let sf = share_front.then(|| fronts.get(index).map(SuiteFront::handle)).flatten();
                let sc = suite_cache::SuiteCache::new(suite.names, suite.builder, typed, tables, make_watch, sf);
                with alloc = alloc {
                    suite_caches.push(Some(RefCell::new(sc)));
                    roots_caches.push(Some(RefCell::new(RootsCache::new(alloc))));
                }
            }
            None => {
                with alloc = alloc {
                    suite_caches.push(None);
                    roots_caches.push(None);
                }
            }
        }
    }
    let prefetch = Cell::new(pool.filter(|&(_, _, _, _, slots)| slots != 0).map(|(code, _, _, base, slots)| SuitePrefetch::new(
        code, base, slots, suite_caches.as_slice(), lent, cx, tables,
    )));
    let mut launches = with alloc = alloc { Scratch::with_capacity(suites.len()) };
    let mut checks = with alloc = alloc { Scratch::with_capacity(suites.len()) };
    let pool_clock = PoolClock::Bstd(clock);
    for (index, ((suite, suite_cache), roots_cache)) in suites.iter().zip(suite_caches.iter()).zip(roots_caches.iter()).enumerate() {
        let Some(suite) = suite else {
            with alloc = alloc {
                launches.push(None);
                checks.push(None);
            }
            continue;
        };
        let unit = suite.unit;
        let tests = unit.tests;
        let suite_id = SuiteId(u32::try_from(index).map_err(|_| DriveError::TooManyRows { count: suites.len() })?);
        let Some((dir, temp)) = dirs.get(index).and_then(|entry| entry.as_ref()) else {
            return Err(DriveError::NoSuite { suite: suite_id });
        };
        let Some(suite_cache) = suite_cache.as_ref() else {
            return Err(DriveError::NoSuite { suite: suite_id });
        };
        let Some(roots_cache) = roots_cache.as_ref() else {
            return Err(DriveError::NoSuite { suite: suite_id });
        };
        with alloc = alloc {
            launches.push(Some(Launched {
                err, package: unit.package, target: unit.target,
                cx, clock: pool_clock, spawner: &spawner, launcher: launcher.as_str(), store: store.as_str(),
                temps: dir, temp: temp.as_str(), env: vars.as_slice(), place: suite.place, tests, names: suite.names, ids,
                builder: suite.builder, lent, tables, shared_alloc, watch,
                boot: &boot,
                suite_cert: cache.suite_cert(suite_id).ok_or_else(|| DriveError::NoSuite { suite: suite_id })?,
                args: if tests.harnessed() { &[] } else { args },
                native: suite.native.ok().flatten(),
                codes: pool.map(|(p, ..)| p),
                prefetch: &prefetch,
                suite: suite_id,
                child_base,
                entered_sink: &entered_sink,
                cache_alloc: alloc,
                suite_cache,
                bins: bin_server.as_ref(),
                expose_bins: unit.expose_bins,
                roots_cache,
                grants_wire,
            }));
        }
        child_base += tests.len();
        with alloc = alloc {
            checks.push(Some(EntryCheck {
                tests,
                names: suite.names,
                builder: suite.builder,
                tables,
                image: suite.native.map(|native| native.map_or(&[][..], |send| send.items)),
                roots_cache,
                roots_alloc: alloc,
                said: Covariant::new(cap::String::new(), alloc),
            }));
        }
    }
    let now = || Nanos(u64::try_from(clock.now().since_start().as_nanos()).unwrap_or(u64::MAX));
    let launched = Selected { suites: launches.as_mut_slice(), rows: locations };
    let mut refuse = Selected { suites: checks.as_mut_slice(), rows: locations };
    let signals = Signals::default();
    signals.arm();
    let one_each = OneEach::new(&launched, &signals, now, alloc, tables)?;
    let sfi_probe = LiveRowSfiProbe {
        suites,
        suite_caches: suite_caches.as_slice(),
        roots_caches: roots_caches.as_slice(),
        locations,
        prior_not_kept,
        nocapture,
        explicit_process_mode: explicit_process_mode || TestHost::THIS == TestHost::WindowsArm64,
        alloc,
    };
    let pool_width = usize::try_from(config.plan.width).unwrap_or(1).max(1);
    let zygotes = crate::jit_test_runner::HybridJitZygotes::new(one_each, &sfi_probe, pool_width, alloc);
    let mut runner = Runner::new(zygotes, &config.plan, TestHost::THIS, alloc);
    let mut verified_loaded = with alloc = alloc {
        let mut loaded = Scratch::with_capacity(suites.len());
        loaded.resize(suites.len(), false);
        loaded
    };
    let mut on_run = |flat: u32, active_cache: &mut crate::test_cache::TestCache<'a, 'm, D>| {
        load_suite_verified_once(flat, active_cache, locations, verified_loaded.as_mut_slice(), suite_caches.as_slice())
    };
    let mut tui_bridge = if watch.paths()
        && config.style.format == blaze_run::report::Format::Text
        && !config.list
        && !nocapture
    {
        let worker_slots = u16::try_from(config.plan.width).unwrap_or(u16::MAX);
        Some(TestTuiBridge::new(watch, locations, suite_meta, worker_slots, now().0, machine))
    } else {
        None
    };
    let status = drive_pending(
        machine,
        pending_runs,
        steps_left,
        most,
        &mut runner,
        &mut refuse,
        cache,
        &entered_sink,
        &read_sink,
        &mut on_run,
        print,
        tui_bridge.as_mut(),
        alloc,
    );
    watch.see(blaze_screen::Step::Says);
    // What a stop says is said before anything returns, and a refusal to say it is kept, never
    // returned in the run's place (a `?` here dropped `status`, the run's own error).
    let hybrid_stats = runner.zygotes().stats();
    let pool = runner.zygotes().inner();
    let said = say_stopped(cx, err, &status, pool.failed.as_ref(), pool.failed_unowned.as_ref(), pool.longest, locations, suites);
    // A stop still ends in a summary: the outcomes so far, counted and grouped, just above
    // the command's own error line; a summary that cannot be written is said.
    let summed = match &status {
        Ok(_) => Ok(()),
        Err(_) => match machine.stopped_summary() {
            Ok(text) => print(text.as_slice()),
            Err(why) => err.line(cx, format_args!("blaze test: the summary of the outcomes so far could not be written: {why}")).map_err(|_| DriveError::Print),
        },
    };
    // Persist verified binary stub pairs (`BZTV`) before dropping `bin_server` so even a failed
    // first run warms subsequent spawns of the same workspace binary under today's certificate.
    let bin_saved = match bin_server.as_ref() {
        Some(server) => server.borrow().save_verified(lent, &certificate),
        None => Ok(()),
    }.and_then(|()| {
        for root in boot.roots.borrow().iter() {
            crate::store::roots::keep_warm_boot_image(lent, &root.root_id, &root.keys)
                .map_err(|why| DriveError::CacheStore {
                    what: "pinning test BZEX01 warm boot image and walk frontier",
                    why: crate::test_cache::CacheError::Root(why),
                })?;
        }
        Ok(())
    });
    // Close the binary stub listener and drop any remaining connections before `_mine_cleanup`
    // removes `<mine>` (`v2/test/tmp/<pid>-<ns>`).
    drop(runner);
    drop(launched);
    drop(launches);
    let bin_saved = bin_saved.and_then(|()| {
        if let Some(mut state) = prefetch.into_inner() {
            // Withdraw all waiters before flushing. Drop remains the error-path
            // guard, but persistence failures on a successful run must surface.
            state.slots.clear();
            for suite in state.suites.iter_mut().flatten() {
                suite.store.finish().map_err(DriveError::One)?;
            }
        }
        Ok(())
    });
    drop(bin_server);
    drop(_mine_cleanup);
    let mut status = match status {
        Ok(status) => {
            first_close(said, summed, bin_saved)?;
            status
        }
        Err(stop) => return Err(stopped(stop, said, summed, bin_saved)),
    };
    status.execution.tests_zero_fork_jit = hybrid_stats.tests_zero_fork_jit;
    status.execution.tests_isolated_fallback = hybrid_stats.tests_isolated_fallback;
    for (index, sc) in suite_caches.iter().enumerate() {
        let Some(sc) = sc.as_ref() else { continue };
        let sc = sc.borrow();
        let suite_id = SuiteId(u32::try_from(index).map_err(|_| DriveError::TooManyRows { count: suites.len() })?);
        if sc.verified_dirty() {
            cache.record_verified(suite_id, sc.verified_closed_pairs(), sc.verified_workspace_pairs());
        }
        if sc.code_keys_dirty() {
            cache.record_code_keys(suite_id, sc.reached_code_keys(), sc.toolchain_code_keys());
        }
    }
    Ok(status)
}

#[cfg(test)]
mod package_run_tests {
    use super::{Frame, PackageRun, PackageRunError, package_run};
    use blaze_scope::crate_env::{CrateEnv, EnvFacts, SeenRoot};

    fn facts(seen: SeenRoot<'static>) -> EnvFacts<'static> {
        EnvFacts {
            crate_name: "tempo_hardfork",
            package: Some(("tempo-hardfork", "1.16.0")),
            bin: None,
            seen,
            read_folder: "/0/crates/hardfork/",
            build_script: false,
            script: None,
            test_or_bench: false,
            bin_exes: blaze_scope::crate_env::BinNames::NONE,
            meta: None,
        }
    }

    fn get<'a>(run: &PackageRun<'a>, name: &str) -> Option<&'a str> {
        run.vars.iter().find(|(set, _)| *set == name).map(|(_, value)| *value)
    }

    /// A member's tests run in its package's root under the checkout, told its package's
    /// variables: `CARGO_MANIFEST_DIR` is that real folder, `CARGO_MANIFEST_PATH` its manifest,
    /// `CARGO_PKG_*` the package's, sorted, each once. The workspace's root package runs in the
    /// checkout's root. PLANTED (the variable as compiled, D96): the compile-time
    /// `CARGO_MANIFEST_DIR` of the same facts is the seen root, never the machine's folder, so the
    /// run's value is not the compile's. A dependency's crate and a checkout with no root as text
    /// are refused by name.
    #[test]
    fn a_members_tests_run_in_its_package_root_told_its_package() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let member = SeenRoot::Member { dir: "crates/hardfork" };
        let run = package_run(Some("/w/tempo/"), facts(member), bump).unwrap_or_else(|why| panic!("{why}"));
        assert_eq!(run.dir, "/w/tempo/crates/hardfork", "the package's root under the checkout");
        assert_eq!(get(&run, "CARGO_MANIFEST_DIR"), Some("/w/tempo/crates/hardfork"));
        assert_eq!(get(&run, "CARGO_MANIFEST_PATH"), Some("/w/tempo/crates/hardfork/Cargo.toml"));
        assert_eq!(get(&run, "CARGO_PKG_NAME"), Some("tempo-hardfork"));
        assert_eq!(get(&run, "CARGO_PKG_VERSION"), Some("1.16.0"));
        assert_eq!((get(&run, "CARGO_PKG_VERSION_MAJOR"), get(&run, "CARGO_PKG_VERSION_MINOR"), get(&run, "CARGO_PKG_VERSION_PATCH")), (Some("1"), Some("16"), Some("0")));
        assert_eq!(get(&run, "CARGO_CRATE_NAME"), None, "only the package's facts and its folder: the crate's name is the compile's");
        assert!(run.vars.windows(2).all(|pair| pair[0].0 < pair[1].0), "sorted, each name once: {:?}", run.vars);

        // PLANTED: the compiled value of the same name is the seen root (D96), not this folder.
        let compiled = CrateEnv::of(facts(member), alloc).unwrap_or_else(|why| panic!("{why}"));
        let seen = compiled.get("CARGO_MANIFEST_DIR").unwrap_or_else(|_| panic!("known")).unwrap_or_else(|| panic!("set"));
        assert_ne!(Some(seen), get(&run, "CARGO_MANIFEST_DIR"), "planted: the compile's value would send a test's reads to {seen}");

        let root = package_run(Some("/w/one"), facts(SeenRoot::Member { dir: "" }), bump).unwrap_or_else(|why| panic!("{why}"));
        assert_eq!(root.dir, "/w/one", "the workspace's root package runs in the checkout's root");
        assert!(matches!(package_run(Some("/w/one"), facts(SeenRoot::Package), bump), Err(PackageRunError::NotMember { krate: "tempo_hardfork" })));
        assert!(matches!(package_run(None, facts(member), bump), Err(PackageRunError::NoRoot { krate: "tempo_hardfork" })));
    }
}

#[cfg(test)]
mod native_tests {
    use super::{Duration, NotKept, OneError, Signals, TEMPS, base_profile, current_until, may_load_test_image, with_native};
    use crate::engine_native::NativeSend;

    #[test]
    fn only_unkept_tests_probe_for_an_image() {
        use blaze_ladder::run::special::EntryForm;
        assert!(!may_load_test_image(Ok(()), EntryForm::Unit));
        assert!(!may_load_test_image(Ok(()), EntryForm::CMain));
        for reason in [NotKept::Foreign, NotKept::Untraced, NotKept::Unsandboxed] {
            assert!(may_load_test_image(Err(reason), EntryForm::Unit));
            assert!(!may_load_test_image(Err(reason), EntryForm::Comptime));
        }
    }

    const HEX: &str = "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff";

    fn send(hex: &'static str) -> NativeSend<'static> {
        NativeSend {
            library: blaze_launch::wire::RecordId([7; 32]),
            hex,
            words: &[],
            items: &[],
            load_mode: crate::engine_native::NativeLoadMode::Lazy,
        }
    }

    /// A test program whose image holds C gets one grant more than the test profile: its
    /// library, by literal path, mapped executable (what `dlopen` needs under `deny default`;
    /// t1545's `blst_p2_uncompress` was a test started without it). Without an image the profile
    /// is the test profile byte for byte; a path a profile string cannot hold is refused by name.
    #[test]
    fn the_native_library_is_the_one_file_mapped_executable() {
        let alloc = blaze_own::testing::heap().alloc();
        let tmp = std::format!("/h/{TEMPS}/1/0/3");
        let records = std::format!("/h/{}", blaze_paths::checkout::RECORDS);
        let plain = || base_profile(&tmp, None, alloc).unwrap_or_else(|why| panic!("{why}"));
        let bare = plain();
        let kept = bstd::test::expect_ok(with_native(plain(), &records, None));
        assert_eq!(kept.as_str(), bare.as_str(), "no image: the test profile unchanged");

        let granted = bstd::test::expect_ok(with_native(plain(), &records, Some(send(HEX))));
        let line = std::format!("(allow file-map-executable (literal \"{records}/{HEX}\"))\n");
        assert_eq!(granted.as_str().strip_prefix(bare.as_str()), Some(line.as_str()), "the test profile, then the one grant");
        assert_eq!(granted.as_str().matches("file-map-executable").count(), 1, "one file, nothing wider");

        // PLANTED: a store path with a quote would end the profile's string early.
        // Matched by variant with the rest bound: `matches!` left a must-handle `OneError` unread.
        match with_native(plain(), "/h/\"/records", Some(send(HEX))) {
            Err(OneError::Profile { .. }) => {}
            other => panic!("a quote in the store path is refused by name: {:?}", other.map(|profile| profile.len())),
        }
        match with_native(plain(), "/h/records", Some(send("../x"))) {
            Err(OneError::Profile { .. }) => {}
            other => panic!("a library name that is not hex is refused by name: {:?}", other.map(|profile| profile.len())),
        }
    }

    #[test]
    fn current_until_credits_in_progress_host_serve_time() {
        let signals = Signals::default();
        let started = Duration::from_secs(10);
        let allowance = Duration::from_secs(60);
        signals.stalled.set(5_000_000_000u64);
        // Simulate a 190 s compile inside `needs.serve` on the current turn before `sweep` rolls
        // `host_nanos` into `stalled`.
        signals.add_host_nanos(Duration::from_secs(190));
        let now = started + Duration::from_secs(195);
        let until = current_until(started, allowance, Duration::ZERO, &signals);
        assert!(
            !until.passed(now),
            "current_until must credit same-turn host_nanos so send deadline is never already expired"
        );
    }

    /// Regression proof for Ctrl-C during `blaze test`: `Signals::arm()` binds to the unified
    /// `CommandInterrupt` token (instead of calling `Held::hold()`, which set `SIGINT = SIG_IGN`),
    /// so a real OS `SIGINT` immediately flips `Signals::terminate(...)` to `true`, records
    /// `By::Interrupt`, and wakes `CancelToken::wake_fd()` in `< 1 ms`.
    #[cfg(unix)]
    #[test]
    fn signals_arm_receives_real_sigint_from_command_interrupt() {
        use blaze_sys::Fd;
        use blaze_sys::posix::io::{PollEvents, PollFd, poll};
        use blaze_sys::posix::signal as sig;
        use bstd::procs::{By, CommandInterrupt, CommandInterruptOpts};

        // Ensure SIGINT starts as SIG_DFL (e.g. if an older test runner spawned us with SIG_IGN).
        let _ = sig::reset_default(sig::SIGINT);

        let Ok(cmd) = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) }) else {
            panic!("install CommandInterrupt");
        };
        let signals = Signals::default();
        signals.arm();
        assert!(!signals.is_terminated());
        assert_eq!(signals.stopped_by(), None);

        let wake_fd = cmd.token().wake_fd().expect("CommandInterrupt self-pipe wake_fd");
        let _ = sig::raise_signal(sig::SIGINT);

        assert!(signals.is_terminated(), "real SIGINT must cancel test_drive::Signals immediately");
        assert!(signals.terminate(Duration::ZERO), "terminate() must observe SIGINT");
        assert_eq!(signals.stopped_by(), Some(By::Interrupt));
        let mut fds = [PollFd::new(Fd::new(wake_fd), PollEvents::IN)];
        let ready = poll(&mut fds, Some(blaze_sys::Timespec::ZERO)).expect("non-blocking poll on wake_fd");
        assert_eq!(ready, 1, "wake_fd must be immediately readable after SIGINT");
        drop(cmd);
    }
}

#[cfg(test)]
mod should_panic_tests {
    use super::{
        Address, Alloc, Answers, AtAddress, COMPLETION_FRAME_MAX, Cell, CompletionProtocol, Covariant, Effect,
        Event, Exit, FnName, Frame, Head, How, LoopConfig, Nanos, NotKept, OneEach, OneError, Output,
        Postings, ReadDigest, ReadName, RunError, RunOne, RunOutcome, Runner, Said, Scratch, Signals, Status,
        SuiteId, TestCompletion, TestHost, TestId, TestLoop, Zygotes, base_profile, cap, child_outcome,
        extract_panic_message, resolve_child_completion, with_boot_image, with_unwound,
    };
    use blaze_launch::wire::run::{PANIC_PAYLOAD_MAX, PanicPayload};
    use blaze_run::plan::ShouldPanic;

    fn resolved(protocol: CompletionProtocol, code: i32, marker: &[u8], stderr: &str) -> (How, Covariant<'static, cap::String>) {
        let heap = blaze_own::testing::heap().alloc();
        resolve_child_completion(protocol, child_outcome(Exit::Exited(code)), marker, heap).report(stderr, blaze_scope::tests_record::ShouldPanic::Yes, heap)
    }

    #[test]
    fn completion_requires_matching_return_and_exit_status() {
        use CompletionProtocol::{CompletionV1, LegacyUnwind};
        let mut buf = [0; COMPLETION_FRAME_MAX];
        let returned = &TestCompletion::NormalReturn.encode(&mut buf)[4..];
        assert_eq!(resolved(CompletionV1, 0, returned, "").0, How::Reported(Said::Returned));
        assert_eq!(resolved(CompletionV1, 0, b"", "").0, How::NoReport { code: 0, torn: 0 });
        assert_eq!(resolved(LegacyUnwind, 0, b"", "").0, How::Reported(Said::Returned));
        for protocol in [CompletionV1, LegacyUnwind] {
            assert_eq!(resolved(protocol, 101, b"", "").0, How::NoReport { code: 101, torn: 0 });
            for (code, marker) in [(1, returned), (101, returned), (0, &b"1"[..]), (101, &b"1junk"[..]), (0, &returned[..5])] {
                assert_eq!(resolved(protocol, code, marker, "").0, How::NoReport {
                    code,
                    torn: u64::try_from(marker.len()).unwrap(),
                });
            }
        }
    }

    #[test]
    fn only_legacy_unwind_without_text_uses_stderr() {
        use CompletionProtocol::{CompletionV1, LegacyUnwind};
        let misleading = "thread 'main' panicked at test.rs:1:2:\nwrong message\n";
        let panic = How::Reported(Said::Panicked { at: None });
        let mut buf = [0; COMPLETION_FRAME_MAX];
        let payload = TestCompletion::Panicked(Some(PanicPayload::new("actual message")));
        let marker = &payload.encode(&mut buf)[4..];
        for protocol in [CompletionV1, LegacyUnwind] {
            for stderr in ["", misleading] {
                let (how, text) = resolved(protocol, 101, marker, stderr);
                assert_eq!(how, panic);
                assert_eq!(text.as_str(), "actual message");
            }
        }
        let heap = blaze_own::testing::heap().alloc();
        let expected = blaze_scope::tests_record::ShouldPanic::WithMessage("");
        let exit = child_outcome(Exit::Exited(101));
        for protocol in [LegacyUnwind, CompletionV1] {
            let missing = resolve_child_completion(protocol, exit, b"1", heap);
            assert_eq!(missing.report("", expected, heap).0, How::NoReport { code: 101, torn: 0 });
        }
        let empty = TestCompletion::Panicked(Some(PanicPayload::new("")));
        let present = resolve_child_completion(CompletionV1, exit, &empty.encode(&mut buf)[4..], heap);
        assert_eq!(present.report("", expected, heap).0, panic);
        let non_string = &TestCompletion::Panicked(None).encode(&mut buf)[4..];
        let (how, text) = resolved(CompletionV1, 101, non_string, misleading);
        assert_eq!(how, panic);
        assert!(text.is_empty());
        let (how, text) = resolved(LegacyUnwind, 101, b"1", misleading);
        assert_eq!(how, panic);
        assert_eq!(text.as_str(), "wrong message");
    }

    #[test]
    fn truncated_payload_is_valid_but_an_oversized_file_is_not() {
        let mut buf = [0; COMPLETION_FRAME_MAX];
        let long = "x".repeat(PANIC_PAYLOAD_MAX + 1);
        let payload = TestCompletion::Panicked(Some(PanicPayload::new(&long)));
        let marker = &payload.encode(&mut buf)[4..];
        let (how, text) = resolved(CompletionProtocol::CompletionV1, 101, marker, "");
        assert_eq!(how, How::Reported(Said::Panicked { at: None }));
        assert_eq!(text.as_str(), &long[..PANIC_PAYLOAD_MAX]);
        // A valid maximum-sized marker followed by junk must not pass as a truncated panic.
        buf.copy_within(4.., 0);
        let (how, text) = resolved(CompletionProtocol::CompletionV1, 101, &buf, "");
        assert_eq!(how, How::NoReport { code: 101, torn: u64::try_from(COMPLETION_FRAME_MAX).unwrap() });
        assert!(text.is_empty());
    }

    struct DummyAnswers;

    impl Answers for DummyAnswers {
        fn answer<'s>(
            &'s mut self,
            _suite: SuiteId,
            test: TestId,
            _entered: &[FnName],
            _reads: &[ReadName],
            _digests: &mut cap::Vec<(ReadName, ReadDigest)>,
        ) -> Result<(Address, AtAddress<'s>), RunError> using alloc: Alloc<'_> {
            Ok((Address(test.0), AtAddress::EMPTY))
        }
    }

    struct ScriptedCase {
        path: &'static str,
        should_panic: ShouldPanic<'static>,
        how: How,
        panic_text: &'static str,
        output: &'static [u8],
    }

    struct Scripted<'a> {
        cases: &'a [ScriptedCase],
    }

    impl RunOne for Scripted<'_> {
        async fn run(&self, row: u32, _: Nanos, output: &mut Output<'_>, _: &Signals) -> Result<RunOutcome, OneError> {
            let heap = blaze_own::testing::heap().alloc();
            let index = usize::try_from(row).unwrap_or(usize::MAX);
            let Some(case) = self.cases.get(index) else {
                return Err(OneError::NoRow { row });
            };
            output.push(case.output);
            let mut text = Covariant::new(cap::String::new(), heap);
            with alloc = heap { text.push_str(case.panic_text); }
            Ok(RunOutcome {
                how: case.how,
                keep: Err(NotKept::Untraced),
                keep_detail: None,
                panic_text: text,
                entered: with alloc = heap { Scratch::new() },
                reads: with alloc = heap { Scratch::new() },
            })
        }
    }

    fn run_cases(cases: &[ScriptedCase]) -> Result<(Status, Covariant<'static, cap::String>), RunError> {
        let g = blaze_own::testing::heap().alloc();
        let budget = Nanos(10_000_000_000);
        let config = LoopConfig {
            plan: blaze_run::plan::Config {
                width: 2,
                deadline: budget,
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([2; 32]),
            suites: 1,
        };
        let mut asked: Scratch<'static, blaze_run::plan::Asked<'_>> = with alloc = g { Scratch::new() };
        let mut owners: Scratch<'static, SuiteId> = with alloc = g { Scratch::new() };
        for (row, case) in cases.iter().enumerate() {
            let mut bytes = [0u8; 32];
            bytes[0] = 0x77;
            bytes[1] = u8::try_from(row).unwrap_or(u8::MAX);
            with alloc = g {
                asked.push(blaze_run::plan::Asked {
                    test: TestId(bytes),
                    path: case.path,
                    ignore: None,
                    bench: false,
                    should_panic: case.should_panic,
                });
                owners.push(SuiteId(0));
            }
        }
        let owners_slice = owners.as_slice();
        let heads = [Head::EMPTY];
        let signals = Signals::default();
        let scripted = Scripted { cases };
        let tick = Cell::new(0u64);
        let clock = || {
            let next = tick.get().saturating_add(1_000);
            tick.set(next);
            Nanos(next)
        };
        let pool = match OneEach::new(&scripted, &signals, clock, g, g) {
            Ok(pool) => pool,
            Err(err) => panic!("OneEach: {err}"),
        };
        let mut runner = Runner::new(pool, &config.plan, TestHost::Macos, g);
        let mut machine = TestLoop::new(config, g)?;
        let mut out: Scratch<'static, Effect<'static>> = with alloc = g { Scratch::new() };
        let mut effects: Scratch<'static, Effect<'static>> = with alloc = g { Scratch::new() };
        machine.begin_inventory(asked, owners_slice, &heads, Postings::EMPTY, &[], 0, runner.zygotes().now(), &mut out)?;
        machine.step(Event::Checked { errors: 0 }, runner.zygotes().now(), &mut out)?;
        let mut text = Covariant::new(cap::String::new(), g);
        let mut answers = DummyAnswers;
        for _ in 0..10_000 {
            core::mem::swap(&mut out, &mut effects);
            let mut done = None;
            for effect in effects.iter() {
                match effect {
                    Effect::Run { .. } | Effect::Kill { .. } => runner.effect(effect)?,
                    Effect::Print { text: bytes } => {
                        if let Ok(valid) = core::str::from_utf8(bytes.as_slice()) {
                            with alloc = g { text.push_str(valid); }
                        }
                    }
                    Effect::Done { status } => done = Some(*status),
                    Effect::Open { .. } | Effect::Moved { .. } | Effect::Look { .. }
                    | Effect::File { .. } | Effect::Flaky { .. } | Effect::WriteHead { .. }
                    | Effect::WritePostings { .. } => {}
                }
            }
            effects.clear();
            if let Some(status) = done {
                runner.finish()?;
                return Ok((status, text));
            }
            if !out.is_empty() {
                continue;
            }
            runner.step(&mut machine, &mut answers, &mut out)?;
        }
        Err(RunError::NothingOwed)
    }

    #[test]
    fn extract_panic_message_handles_rust_formats_and_noise() {
        let modern = "thread '<unnamed>' panicked at src/queue.rs:367:35:\nfinalized L1 queue invariant violated: gap 5 -> 7\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n";
        assert_eq!(extract_panic_message(modern), Some("finalized L1 queue invariant violated: gap 5 -> 7"));

        let with_tid = "debug line before\nthread '<unnamed>' (4219) panicked at src/lib.rs:10:5:\nexpected boom\nstack backtrace:\n   0: foo\n";
        assert_eq!(extract_panic_message(with_tid), Some("expected boom"));

        let multiline = "thread 'main' panicked at src/lib.rs:4:5:\nassertion `left == right` failed\n  left: 1\n right: 2\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n";
        assert_eq!(extract_panic_message(multiline), Some("assertion `left == right` failed\n  left: 1\n right: 2"));

        let two_panics = "thread 'bg' panicked at src/bg.rs:1:1:\nbackground boom\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\nthread '<unnamed>' panicked at src/main.rs:9:5:\nmain boom\n";
        assert_eq!(extract_panic_message(two_panics), Some("main boom"));

        let empty_payload = "thread '<unnamed>' panicked at src/lib.rs:2:5:\n\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n";
        assert_eq!(extract_panic_message(empty_payload), Some(""));

        let legacy = "thread 'main' panicked at 'legacy boom', src/lib.rs:3:5\n";
        assert_eq!(extract_panic_message(legacy), Some("legacy boom"));

        let silenced_or_c_abort = "normal stderr mentioning expected substring\nAbort trap: 6\n";
        assert_eq!(extract_panic_message(silenced_or_c_abort), None);
    }

    #[test]
    fn should_panic_expected_sigabrt_and_normal_panic_verdicts() {
        let cases = [
            // 1a. #[should_panic] passes when panicking.
            ScriptedCase {
                path: "m::should_panic_ok",
                should_panic: ShouldPanic::Yes,
                how: How::Reported(Said::Panicked { at: None }),
                panic_text: "anything",
                output: b"thread '<unnamed>' panicked at src/lib.rs:1:1:\nanything\n",
            },
            // 1b. #[should_panic] fails when returning normally.
            ScriptedCase {
                path: "m::should_panic_did_not_panic",
                should_panic: ShouldPanic::Yes,
                how: How::Reported(Said::Returned),
                panic_text: "",
                output: b"",
            },
            // 2a. #[should_panic(expected = "...")] passes when payload contains expected text.
            ScriptedCase {
                path: "m::expected_matches",
                should_panic: ShouldPanic::WithText("finalized L1 queue invariant violated"),
                how: How::Reported(Said::Panicked { at: None }),
                panic_text: "finalized L1 queue invariant violated: discontinuity",
                output: b"thread '<unnamed>' panicked at src/queue.rs:367:35:\nfinalized L1 queue invariant violated: discontinuity\n",
            },
            // 2b. #[should_panic(expected = "...")] fails when payload has a different message.
            ScriptedCase {
                path: "m::expected_wrong_text",
                should_panic: ShouldPanic::WithText("expected foo"),
                how: How::Reported(Said::Panicked { at: None }),
                panic_text: "actual bar",
                output: b"thread '<unnamed>' panicked at src/lib.rs:2:1:\nactual bar\n",
            },
            // 2c. #[should_panic(expected = "...")] fails when returning normally.
            ScriptedCase {
                path: "m::expected_did_not_panic",
                should_panic: ShouldPanic::WithText("expected foo"),
                how: How::Reported(Said::Returned),
                panic_text: "",
                output: b"",
            },
            // 3a. Real SIGABRT (C abort / double-panic / allocator abort) fails even with #[should_panic].
            ScriptedCase {
                path: "m::real_sigabrt_under_should_panic",
                should_panic: ShouldPanic::Yes,
                how: How::Signal { number: 6 },
                panic_text: "",
                output: b"",
            },
            // 3b. Explicit exit(101) without unwinding fails even with #[should_panic].
            ScriptedCase {
                path: "m::exit_101_without_unwind",
                should_panic: ShouldPanic::Yes,
                how: How::NoReport { code: 101, torn: 0 },
                panic_text: "",
                output: b"",
            },
            // 4. Normal test that panics still fails and reports its panic message and output cleanly.
            ScriptedCase {
                path: "m::normal_test_panics",
                should_panic: ShouldPanic::No,
                how: How::Reported(Said::Panicked { at: None }),
                panic_text: "boom in normal test",
                output: b"thread '<unnamed>' panicked at src/lib.rs:9:5:\nboom in normal test\n",
            },
        ];

        let (status, report) = match run_cases(&cases) {
            Ok(pair) => pair,
            Err(err) => panic!("run_cases: {err}"),
        };
        assert_eq!((status.passed, status.failed), (2, 6), "{report}");
        assert!(!report.contains("FAILED m::should_panic_ok"), "{report}");
        assert!(!report.contains("FAILED m::expected_matches"), "{report}");
        assert!(report.contains("m::should_panic_did_not_panic") && report.contains("did not panic"), "{report}");
        assert!(report.contains("m::expected_wrong_text") && report.contains("without the expected text: actual bar"), "{report}");
        assert!(report.contains("m::expected_did_not_panic") && report.contains("did not panic"), "{report}");
        assert!(
            report.contains("m::real_sigabrt_under_should_panic") && report.contains("ended by signal 6 (SIGABRT)"),
            "{report}"
        );
        assert!(report.contains("m::exit_101_without_unwind") && report.contains("exited with code 101"), "{report}");
        assert!(report.contains("m::normal_test_panics") && report.contains("panicked: boom in normal test"), "{report}");
    }

    #[test]
    fn with_boot_image_allows_exact_readonly_literal_and_rejects_unsafe_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let base = bstd::test::expect_ok(base_profile("/h/.blaze/test/tmp/1/0/3", None, alloc));
        let image = std::format!("/h/{}/0123456789abcdef", blaze_paths::home::EXTENTS);
        let profile = match with_boot_image(base, &image) {
            Ok(profile) => profile,
            Err(why) => panic!("safe boot image path refused: {why:?}"),
        };
        assert!(profile.as_str().ends_with(&std::format!("(allow file-read-data file-read-metadata (literal \"{image}\"))\n")));
        for bad in ["/h/\"bad", "/h/\\bad", "/h/bad\n"] {
            let base = bstd::test::expect_ok(base_profile("/h/.blaze/test/tmp/1/0/3", None, alloc));
            match with_boot_image(base, bad) {
                Err(OneError::Profile { .. }) => {}
                Err(other) => panic!("unsafe path `{bad}` refused otherwise: {other:?}"),
                Ok(_) => panic!("unsafe path `{bad}` was granted"),
            }
        }
    }

    #[test]
    fn with_unwound_allows_exact_marker_and_rejects_unsafe_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let base = bstd::test::expect_ok(base_profile("/h/.blaze/test/tmp/1/0/3", None, alloc));
        let marker = "/h/.blaze/test/tmp/1/0/unwound-3";
        let frame = Frame::new(bstd::mem::Tag::Other).expect("test marker frame");
        let target = CompletionProtocol::CompletionV1.launch_target(marker, &frame);
        assert_eq!(target.as_str(), "completion-v1:/h/.blaze/test/tmp/1/0/unwound-3");
        assert_eq!(CompletionProtocol::LegacyUnwind.launch_target(marker, &frame).as_str(), marker);
        let profile = bstd::test::expect_ok(with_unwound(base, Some(marker)));
        assert!(!profile.as_str().contains("completion-v1:"));
        assert!(profile.as_str().ends_with("(allow file-write* (literal \"/h/.blaze/test/tmp/1/0/unwound-3\"))\n"));
        let base = bstd::test::expect_ok(base_profile("/h/.blaze/test/tmp/1/0/3", None, alloc));
        match with_unwound(base, Some("/h/\"bad/unwound-3")) {
            Err(OneError::Profile { .. }) => {}
            Err(other) => panic!("a marker with a quote, refused otherwise: {other:?}"),
            Ok(_) => panic!("a marker with a quote was granted"),
        }
    }
}

#[cfg(test)]
mod zero_spawn_tests {
    use super::{
        Alloc, Builder, By, Cell, ContentId, Covariant, Cx, DriveError, Duration, Effect, Event, FnName, Head,
        Heard, How, ItemKey, LibKey, LoopConfig, Nanos, NotKept, OneEach, OneError, Output, Postings,
        PreparedSuites, ReadDigest, RefCell, Refuse, RootsCache, RunError, RunOne, RunOutcome, Runner, Said,
        Scratch, Signals, Start, Status, SuiteId, SuiteSpec, TestHost, TestId, TestLoop, TestRows, TestUnit,
        Zygotes, cap, drive_pending, format_test_provider, next_turn, prepare_suites_with,
        prepare_suites_with_opts, suite_matches_plan,
    };
    use blaze_cas::plain::{Lent, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_drive::{Cell as DriveCell, Kind, Name, Tool};
    use blaze_emit::{Isa, Os};
    use blaze_id::CrateItemKey;
    use blaze_ladder::run::OverflowChecks;
    use blaze_toolchain::ToolchainId;

    use crate::run_ids::{
        Answer, Asked as IdsAsked, BodyFacts, BodyReads, BodyScratch, ByNeed, Checked, CrateTable, Most, Place, Proof, ProofFold,
        ReadableRunIds, ReadsFrom, RunIds, RunIdsError, Seen, Today, Unread, WorkspaceBody,
    };
    use crate::store::plain_place::{Facts, StoreAlloc, after_answer, config, open, test_cx};

    const S0: u8 = 0x41;
    const S1: u8 = 0x42;

    struct TwoCrates;

    impl CrateTable<'static> for TwoCrates {
        fn len(&self) -> usize {
            2
        }
        fn key(&self, at: usize) -> CrateItemKey {
            let b = if at == 0 { S0 } else { S1 };
            CrateItemKey(ContentId([b; 32]))
        }
        fn name(&self, at: usize) -> &'static str {
            if at == 0 { "suite_a" } else { "suite_b" }
        }
        fn place(&self, _at: usize) -> Place {
            Place::Checkout
        }
        fn each_dep(&self, _at: usize, _each: &mut dyn FnMut(usize)) {}
    }

    struct CleanBody {
        chk0: Name,
        key0: ContentId,
        chk1: Name,
        key1: ContentId,
    }

    impl Today for CleanBody {
        fn out(&self, _name: Name) -> Result<Option<ContentId>, blaze_engine::last::LastError> {
            Ok(Some(ContentId([0x77; 32])))
        }
        fn cell(&self, _name: Name, _cell: DriveCell) -> Option<ContentId> {
            None
        }
    }

    impl Answer for CleanBody {
        fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
            Ok(false)
        }
        fn skipped(&self, _file: Name) -> bool {
            false
        }
        fn body(&mut self, _cx: &Cx, check: Name, _tool: Tool, known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
            out.clear();
            let Some((text, file)) = known else { return Ok(None) };
            let key = if check == self.chk0 {
                self.key0
            } else if check == self.chk1 {
                self.key1
            } else {
                return Ok(None);
            };
            Ok(Some(BodyFacts { key, checked: Checked::Clean, text, file }))
        }
    }

    struct StandingProofs;

    impl BodyReads for StandingProofs {
        fn proof(&self, check: Name, _most: u32) -> Result<Proof, Unread> {
            let mut fold = ProofFold::new(check);
            let digest = ContentId([0x33; 32]);
            fold.read(&[0x12; 32], &digest, &digest);
            Ok(fold.finish())
        }
    }

    fn item_of(byte: u8, low: u64) -> ItemKey {
        let mut b = [byte; 16];
        if let Some(tail) = b.get_mut(8..16) {
            tail.copy_from_slice(&low.to_be_bytes());
        }
        ItemKey(u128::from_be_bytes(b))
    }

    fn test_builder() -> Result<Builder, crate::run_parent::ParentError> {
        let producer = blaze_ids::producer::Producers::for_tests(b"test_drive zero spawn").get::<blaze_ids::producer::CodeBuilder>();
        let isa = Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true };
        crate::run_parent::builder_for("2024", OverflowChecks::On, blaze_ladder::run::Panic::Unwind, producer, isa)
    }

    fn open_sim_lent(sim: Sim, nonce: u64, alloc: Alloc<'static>) -> Option<Lent<Sim, StoreAlloc>> {
        let name = FileName::new("store")?;
        let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
        Some(bstd::test::expect_ok(open(sim, cfg, alloc)))
    }

    fn build_ids<'a>(
        cx: &Cx,
        tools: &[Tool; blaze_drive::key::KINDS],
        chk0: Name,
        key0: ContentId,
        chk1: Name,
        key1: ContentId,
        proofs: &'a StandingProofs,
        asked: &'a IdsAsked,
        bump: blaze_own::Bump<'a>,
    ) -> ReadableRunIds<'a> {
        let file0 = Name::file(b"a/src/lib.rs");
        let file1 = Name::file(b"b/src/lib.rs");
        let bodies = [
            WorkspaceBody { item: item_of(S0, 1), check: chk0, text: key0, file: file0 },
            WorkspaceBody { item: item_of(S1, 1), check: chk1, text: key1, file: file1 },
        ];
        let mut ans = CleanBody { chk0, key0, chk1, key1 };
        let ids = bstd::test::expect_ok(RunIds::new(cx, ToolchainId(blaze_toolchain::PINNED.0), &TwoCrates, tools, &bodies, &[], &mut ans, None, Most::USUAL, bump));
        bstd::test::expect_ok(ids.reading::<ByNeed>(ReadsFrom::new(proofs, asked, Most::USUAL)))
    }

    struct NoRefusal;

    impl Refuse for NoRefusal {
        fn refusal(&mut self, _row: u32) -> Result<Option<&str>, OneError> {
            Ok(None)
        }
    }

    fn instance_name_bytes(item: ItemKey) -> [u8; 20] {
        let mut out = [0u8; 20];
        if let Some(head) = out.get_mut(..16) {
            head.copy_from_slice(&item.0.to_le_bytes());
        }
        out
    }

    struct CountingPureRun<'s, 'a> {
        spawns: Cell<u32>,
        syms: [FnName; 2],
        items: [ItemKey; 2],
        keys: [[u8; 32]; 2],
        entered_sink: &'s RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>>,
        alloc: Alloc<'a>,
    }

    impl RunOne for CountingPureRun<'_, '_> {
        async fn run(&self, row: u32, _budget: Nanos, output: &mut Output<'_>, _signals: &Signals) -> Result<RunOutcome, OneError> {
            self.spawns.set(self.spawns.get().saturating_add(1));
            output.push(b"test stdout\n");
            output.stderr.push(b"test stderr\n");
            let idx = usize::try_from(row).unwrap_or(0);
            let sym = self.syms.get(idx).copied().unwrap_or(FnName([0; 32]));
            let tabled = self.items.get(idx).copied().unwrap_or(ItemKey(0));
            let code_key = self.keys.get(idx).copied().unwrap_or([0; 32]);
            let suite = SuiteId(row);
            let mut name = with alloc = self.alloc { Scratch::with_capacity(20) };
            with alloc = self.alloc {
                name.extend_from_slice(&instance_name_bytes(tabled));
                self.entered_sink.borrow_mut().push((
                    suite,
                    crate::test_cache::EnteredFn {
                        symbol: sym,
                        code_key,
                        tabled,
                        name,
                    },
                ));
            }
            let heap = blaze_own::testing::heap().alloc();
            let mut entered = with alloc = heap { Scratch::new() };
            with alloc = heap { entered.push(sym); }
            Ok(RunOutcome {
                how: How::Reported(Said::Returned),
                keep: Ok(()),
                keep_detail: None,
                panic_text: Covariant::new(cap::String::new(), heap),
                entered,
                reads: with alloc = heap { Scratch::new() },
            })
        }
    }

    #[test]
    fn filtered_suites_keep_indices_without_opening_or_advancing_cache() {
        use blaze_run::plan::{FailFast, Filter, Ignored};
        use blaze_scope::tests_record::{MAGIC, TestsRecord};
        use bstd::test::expect_ok;

        #[repr(align(16))]
        struct OneRow([u8; 132]);
        fn record(path: &[u8; 4], ignored: bool) -> OneRow {
            let mut bytes = OneRow([0; 132]);
            bytes.0[..4].copy_from_slice(&MAGIC);
            bytes.0[4..8].copy_from_slice(&1u32.to_le_bytes());
            bytes.0[8..12].copy_from_slice(&1u32.to_le_bytes());
            bytes.0[12..16].copy_from_slice(&128u32.to_le_bytes());
            bytes.0[16..20].copy_from_slice(&4u32.to_le_bytes());
            bytes.0[100..104].copy_from_slice(&4u32.to_le_bytes());
            bytes.0[120] = u8::from(ignored);
            bytes.0[128..].copy_from_slice(path);
            bytes
        }

        let heap = blaze_own::testing::heap().alloc();
        let ids = RunIds::empty_for_tests();
        let cert = crate::start_list::Certificate::for_tests([0xaa; 32]);
        let tools = [0xbb; 32];
        let builder = expect_ok(test_builder());
        let Some(lent) = open_sim_lent(Sim::new(23, Faults::default()), 1, heap) else { panic!("sim store") };
        let hit = record(b"keep", false);
        let miss = record(b"skip", true);
        let unit = TestUnit {
            at: 0, key: CrateItemKey(ContentId([S0; 32])), package: "pkg", target: "a",
            tests: TestRows::Harness(expect_ok(TestsRecord::open(&hit.0))),
            edition: blaze_surface::Edition::E2024, expose_bins: false,
        };
        let other = TestUnit {
            at: 1, key: CrateItemKey(ContentId([S1; 32])), target: "b",
            tests: TestRows::Harness(expect_ok(TestsRecord::open(&miss.0))), ..unit
        };
        let cfg = LoopConfig {
            plan: blaze_run::plan::Config {
                width: 1, deadline: Nanos(10_000_000_000), run_all: false,
                ignored: Ignored::Skip, benches: false, filter: Filter::Exact("keep"),
                skip: &[], fail_fast: FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet, list: false,
            run: blaze_run::CheckoutKey([0xaa; 32]), suites: 2,
        };
        assert!(expect_ok(suite_matches_plan(unit, &cfg.plan)));
        assert!(!expect_ok(suite_matches_plan(other, &cfg.plan)));
        let mut plan = cfg.plan;
        plan.filter = Filter::Substring("ee");
        assert!(expect_ok(suite_matches_plan(unit, &plan)));
        plan.skip = &["eep"];
        assert!(!expect_ok(suite_matches_plan(unit, &plan)));
        plan.filter = Filter::All;
        plan.skip = &[];
        plan.ignored = Ignored::Only;
        assert!(!expect_ok(suite_matches_plan(unit, &plan)));
        assert!(expect_ok(suite_matches_plan(other, &plan)));
        let custom = TestUnit { tests: TestRows::Main(LibKey(ContentId([1; 32]))), ..unit };
        assert!(expect_ok(suite_matches_plan(custom, &plan)));

        let specs = [unit, other].map(|unit| SuiteSpec {
            unit, builder, grants_digest: crate::test_cache::grants_digest(None),
            digests: expect_ok(suite_matches_plan(unit, &cfg.plan))
                .then(|| crate::test_cache::test_suite_digests(unit.key, &builder, &ids, tools)),
        });
        let tick = Cell::new(0u64);
        let clock = || {
            tick.set(tick.get() + 1_000);
            Nanos(tick.get())
        };
        {
            let PreparedSuites::Dirty(mut dirty) = expect_ok(prepare_suites_with_opts(
                &specs, &ids, &cert, tools, cfg, 0, &[], &lent, crate::test_cache::OpenOpts::default(),
                &clock, &mut |_| Ok(()), blaze_own::testing::bump(),
            )) else { panic!("the matching test must run once") };
            assert_eq!(dirty.machine.path_of_row(0), Some("pkg/a/keep"));
            assert_eq!(dirty.pending_count(), 1);
            assert!(dirty.is_suite_dirty(0) && !dirty.is_suite_dirty(1));
            assert_eq!(dirty.suite_meta[1].total, 0);
            assert!(dirty.suite_cone_meta[1].is_none());
            assert!(dirty.cache.suite_cert(SuiteId(1)).is_none());
            let entered = RefCell::new(with alloc = dirty.alloc { Scratch::new() });
            let reads = RefCell::new(with alloc = dirty.alloc { Scratch::new() });
            let runs = CountingPureRun {
                spawns: Cell::new(0), syms: [FnName([7; 32]); 2], items: [item_of(S0, 1); 2],
                keys: [[8; 32]; 2], entered_sink: &entered, alloc: dirty.alloc,
            };
            let signals = Signals::default();
            let pool = expect_ok(OneEach::new(&runs, &signals, &clock, dirty.alloc, heap));
            let mut runner = Runner::new(pool, &cfg.plan, TestHost::Macos, dirty.alloc);
            let status = expect_ok(drive_pending(
                &mut dirty.machine, dirty.pending_runs, dirty.steps_left, dirty.most, &mut runner,
                &mut NoRefusal, &mut dirty.cache, &entered, &reads, &mut |_, _| Ok(()),
                &mut |_| Ok(()), None, dirty.alloc,
            ));
            assert_eq!((runs.spawns.get(), status.passed), (1, 1));
            expect_ok(dirty.cache.commit(&ids));
        }

        // Even the suite with an existing head must cost zero CAS traffic when excluded.
        let mut none = cfg;
        none.plan.filter = Filter::Exact("absent");
        let skipped = specs.map(|spec| SuiteSpec { digests: None, ..spec });
        let before = lent.counts();
        let PreparedSuites::Done(status) = expect_ok(prepare_suites_with(
            &skipped, &ids, &cert, tools, none, 0, &[], &lent, &clock, &mut |_| Ok(()), blaze_own::testing::bump(),
        )) else { panic!("no selected test") };
        assert!(status.matched_none);
        assert_eq!(before, lent.counts());

        let mut summary = Covariant::new(cap::String::new(), heap);
        let mut print = |bytes: &[u8]| {
            with alloc = heap { summary.push_str(expect_ok(core::str::from_utf8(bytes))); }
            Ok(())
        };
        let PreparedSuites::Done(status) = expect_ok(prepare_suites_with(
            &specs, &ids, &cert, tools, cfg, 0, &[], &lent, &clock, &mut print, blaze_own::testing::bump(),
        )) else { panic!("selected pass must still be cached") };
        assert_eq!((status.passed, status.execution.tests_skipped_unaffected), (1, 1));
        assert!(summary.contains("1 filtered out"), "{summary}");
    }

    /// Verifies the zero-spawn `TestCache` fast path end-to-end:
    /// 1. Cold run returns `PreparedSuites::Dirty` with both suites dirty; driving it runs both
    ///    tests and persists `SuiteState` + `BZTH` + `BZPS` + `BZTR` into simulated CAS.
    /// 2. Repeat run where all targeted tests hit `TestCache` returns `PreparedSuites::Done`
    ///    directly with ZERO worker/process spawns and ZERO suite materializations, printing the
    ///    exact `test result: ok. ran 0:` / `2 reused from kept results` summary and replaying
    ///    both output streams from the persisted passes.
    /// 3. Partial edit moving only suite 0's body key returns `PreparedSuites::Dirty` with
    ///    `is_suite_dirty(0) == true` and `is_suite_dirty(1) == false` (`pending_count() == 1`),
    ///    so unchanged suite 1 skips all native-image / names-record setup.
    #[test]
    fn cached_passes_replay_output_without_spawning_and_partial_edit_dirties_one_suite() {
        let heap = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let Ok(builder) = test_builder() else { panic!("builder_for must succeed") };
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
        let tools_digest = crate::test_cache::tools_digest(&tools);
        let chk0 = Name::new(Kind::BodyCheck, ContentId([0x61; 32]));
        let chk1 = Name::new(Kind::BodyCheck, ContentId([0x62; 32]));
        let item0 = item_of(S0, 1);
        let item1 = item_of(S1, 1);
        let sym0 = FnName([0x91; 32]);
        let sym1 = FnName([0x92; 32]);

        let unit0 = TestUnit {
            at: 0,
            key: CrateItemKey(ContentId([S0; 32])),
            package: "pkg_a",
            target: "a",
            tests: TestRows::Main(LibKey(ContentId([0x81; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let unit1 = TestUnit {
            at: 1,
            key: CrateItemKey(ContentId([S1; 32])),
            package: "pkg_b",
            target: "b",
            tests: TestRows::Main(LibKey(ContentId([0x82; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let make_specs = |ids: &RunIds<'_>| {
            let gd = crate::test_cache::grants_digest(None);
            [
                SuiteSpec { unit: unit0, builder, digests: Some(crate::test_cache::test_suite_digests(unit0.key, &builder, ids, tools_digest)), grants_digest: gd },
                SuiteSpec { unit: unit1, builder, digests: Some(crate::test_cache::test_suite_digests(unit1.key, &builder, ids, tools_digest)), grants_digest: gd },
            ]
        };
        let make_config = |root_byte: u8| LoopConfig {
            plan: blaze_run::plan::Config {
                width: 2,
                deadline: Nanos(10_000_000_000),
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Show,
            list: false,
            run: blaze_run::CheckoutKey([root_byte; 32]),
            suites: 2,
        };

        let proofs = StandingProofs;
        let asked1 = IdsAsked::default();
        let ids1 = build_ids(&cx, &tools, chk0, ContentId([0x11; 32]), chk1, ContentId([0x22; 32]), &proofs, &asked1, blaze_own::testing::bump());
        let specs1 = make_specs(&ids1);
        let name0 = instance_name_bytes(item0);
        let name1 = instance_name_bytes(item1);
        let Some(code_key0) = blaze_ladder::body_ids::instance_key(blaze_code::record::Symbol(sym0.0), item0, &name0, &ids1, &builder, &builder.producer, heap).map(|k| k.0.0) else { panic!("instance_key 0") };
        let Some(code_key1) = blaze_ladder::body_ids::instance_key(blaze_code::record::Symbol(sym1.0), item1, &name1, &ids1, &builder, &builder.producer, heap).map(|k| k.0.0) else { panic!("instance_key 1") };

        let cert1 = crate::start_list::Certificate::for_tests([0xaa; 32]);
        let Some(lent1) = open_sim_lent(Sim::new(11, Faults::default()), 1, heap) else { panic!("open sim lent 1") };

        // 1. Cold run: both suites are dirty, execute both via mock `RunOne` (no OS spawns), commit cache.
        let tick = Cell::new(0u64);
        let clock = || {
            let next = tick.get().saturating_add(1_000);
            tick.set(next);
            Nanos(next)
        };
        {
            let mut cold_out = Covariant::new(cap::String::new(), heap);
            let mut cold_print = |bytes: &[u8]| -> Result<(), DriveError> {
                if let Ok(text) = core::str::from_utf8(bytes) {
                    with alloc = heap { cold_out.push_str(text); }
                }
                Ok(())
            };
            let cfg1 = make_config(0xaa);
            let prepared1 = prepare_suites_with(&specs1, &ids1, &cert1, tools_digest, cfg1, 0, &[], &lent1, &clock, &mut cold_print, blaze_own::testing::bump());
            let Ok(PreparedSuites::Dirty(mut dirty1)) = prepared1 else { panic!("cold run must be Dirty") };
            assert!(dirty1.is_suite_dirty(0) && dirty1.is_suite_dirty(1), "both suites dirty on cold run");
            assert_eq!(dirty1.pending_count(), 2);

            let entered_sink: RefCell<Scratch<'_, (SuiteId, crate::test_cache::EnteredFn<'_>)>> = RefCell::new(with alloc = dirty1.alloc { Scratch::new() });
            let read_sink: RefCell<Scratch<'_, (SuiteId, crate::test_cache::RecordedRead<'_>)>> = RefCell::new(with alloc = dirty1.alloc { Scratch::new() });
            {
                let mock_runs = CountingPureRun {
                    spawns: Cell::new(0),
                    syms: [sym0, sym1],
                    items: [item0, item1],
                    keys: [code_key0, code_key1],
                    entered_sink: &entered_sink,
                    alloc: dirty1.alloc,
                };
                let signals = Signals::default();
                let Ok(pool) = OneEach::new(&mock_runs, &signals, &clock, dirty1.alloc, heap) else { panic!("OneEach") };
                let mut runner = Runner::new(pool, &cfg1.plan, TestHost::Macos, dirty1.alloc);
                let mut refuse = NoRefusal;
                let mut on_run = |_row: u32, _cache: &mut crate::test_cache::TestCache<'_, '_, Sim>| Ok::<(), DriveError>(());
                let cold_status = drive_pending(
                    &mut dirty1.machine,
                    dirty1.pending_runs,
                    dirty1.steps_left,
                    dirty1.most,
                    &mut runner,
                    &mut refuse,
                    &mut dirty1.cache,
                    &entered_sink,
                    &read_sink,
                    &mut on_run,
                    &mut cold_print,
                    None,
                    dirty1.alloc,
                );
                let status = match cold_status {
                    Ok(status) => status,
                    Err(err) => panic!("cold drive failed: {err}"),
                };
                assert_eq!((status.passed, status.failed), (2, 0), "{cold_out}");
                assert_eq!(
                    status.execution,
                    crate::jit_test_runner::TestExecutionStats {
                        tests_executed: 2,
                        tests_isolated_fallback: 2,
                        tests_passed: 2,
                        ..Default::default()
                    },
                );
                assert_eq!(mock_runs.spawns.get(), 2, "cold run executes both tests");
            }
            if let Err(err) = dirty1.cache.commit(&ids1) {
                panic!("commit cold cache failed: {err}");
            }
            assert_eq!(cold_out.matches("test stdout\ntest stderr").count(), 2, "{cold_out}");
        }
        if let Err(err) = after_answer(&cx, &lent1, 0) {
            panic!("after_answer failed: {err}");
        }

        // 2. Repeat run after restart: all tests hit `TestCache` -> `PreparedSuites::Done` with
        // ZERO spawns, ZERO suite materialization, exact output line & exit status.
        let Some(lent2) = open_sim_lent(lent1.into_store().into_driver(), 2, heap) else { panic!("reopen sim lent 2") };
        let mut warm_out = Covariant::new(cap::String::new(), heap);
        let mut warm_print = |bytes: &[u8]| -> Result<(), DriveError> {
            if let Ok(text) = core::str::from_utf8(bytes) {
                with alloc = heap { warm_out.push_str(text); }
            }
            Ok(())
        };
        let prepared2 = prepare_suites_with(&specs1, &ids1, &cert1, tools_digest, make_config(0xaa), 0, &[], &lent2, &clock, &mut warm_print, blaze_own::testing::bump());
        match prepared2 {
            Ok(PreparedSuites::Done(status)) => {
                assert_eq!(status, Status {
                    execution: crate::jit_test_runner::TestExecutionStats { tests_skipped_unaffected: 2, ..Default::default() },
                    passed: 2, failed: 0, ignored: 0, not_run: 0, check_errors: 0, matched_none: false,
                });
                assert!(warm_out.contains("test result: ok. ran 0:"), "missing ran 0 summary: {warm_out}");
                assert!(warm_out.contains("2 reused from kept results"), "missing reused count: {warm_out}");
                assert_eq!(warm_out.matches("test stdout\ntest stderr").count(), 2, "missing replayed pass output: {warm_out}");
            }
            Ok(PreparedSuites::Dirty(_)) => panic!("all-cached run must return PreparedSuites::Done without spawning workers"),
            Err(err) => panic!("warm prepare failed: {err}"),
        }

        // 2b. Regression for #1604: warm all-cached run with check_errors > 0 MUST NOT return
        //     false green (`status.passed()` must be false, `test result: ok` must never print).
        let mut err_out = Covariant::new(cap::String::new(), heap);
        let mut err_print = |bytes: &[u8]| -> Result<(), DriveError> {
            if let Ok(text) = core::str::from_utf8(bytes) {
                with alloc = heap { err_out.push_str(text); }
            }
            Ok(())
        };
        let prepared_err = prepare_suites_with(&specs1, &ids1, &cert1, tools_digest, make_config(0xaa), 1, &[], &lent2, &clock, &mut err_print, blaze_own::testing::bump());
        match prepared_err {
            Ok(PreparedSuites::Done(status)) => {
                assert_eq!(status, Status {
                    execution: crate::jit_test_runner::TestExecutionStats { tests_skipped_unaffected: 2, ..Default::default() },
                    passed: 2, failed: 0, ignored: 0, not_run: 0, check_errors: 1, matched_none: false,
                });
                assert!(!status.passed(), "warm cached run with check_errors > 0 must fail");
                assert!(!err_out.contains("test result: ok"), "must never print ok on check error: {err_out}");
                assert!(err_out.contains("test result: FAILED. ran 0:"), "missing FAILED summary: {err_out}");
                assert!(err_out.contains("; the check found 1 error"), "missing check error count: {err_out}");
            }
            Ok(PreparedSuites::Dirty(_)) => panic!("all-cached run must return PreparedSuites::Done"),
            Err(err) => panic!("warm prepare with check_errors failed: {err}"),
        }

        // 3. Partial edit: only suite 0's body key moves (`0x11` -> `0x99`); suite 1 stays identical.
        let asked2 = IdsAsked::default();
        let ids2 = build_ids(&cx, &tools, chk0, ContentId([0x99; 32]), chk1, ContentId([0x22; 32]), &proofs, &asked2, blaze_own::testing::bump());
        let specs2 = make_specs(&ids2);
        let cert2 = crate::start_list::Certificate::for_tests([0xbb; 32]);
        let mut partial_out = Covariant::new(cap::String::new(), heap);
        let mut partial_print = |bytes: &[u8]| -> Result<(), DriveError> {
            if let Ok(text) = core::str::from_utf8(bytes) {
                with alloc = heap { partial_out.push_str(text); }
            }
            Ok(())
        };
        let prepared3 = prepare_suites_with(&specs2, &ids2, &cert2, tools_digest, make_config(0xbb), 0, &[], &lent2, &clock, &mut partial_print, blaze_own::testing::bump());
        match prepared3 {
            Ok(PreparedSuites::Dirty(dirty3)) => {
                assert!(dirty3.is_suite_dirty(0), "changed suite 0 must be dirty");
                assert!(!dirty3.is_suite_dirty(1), "unchanged suite 1 must NOT be dirty (zero setup)");
                assert_eq!(dirty3.pending_count(), 1, "only 1 dirty test queued");
                assert_eq!(
                    asked2.bodies(),
                    1,
                    "untouched suite 1 must hit per-suite SuiteCert in O(1) without opening its BodyCheck proof",
                );
            }
            Ok(PreparedSuites::Done(status)) => panic!("edited suite 0 must not be Done: {status:?}"),
            Err(err) => panic!("partial prepare failed: {err}"),
        }
    }

    #[test]
    fn roots_cache_hands_validated_roots_from_check_to_launch_without_recomputing() {
        let heap = blaze_own::testing::heap();
        let cache = RefCell::new(RootsCache::<u32>::new(heap.alloc()));
        assert!(!cache.borrow().contains(9));
        // EntryCheck inserts validated roots once; a repeated check hits without recomputing.
        cache.borrow_mut().insert(9, 42);
        assert!(cache.borrow().contains(9));
        // Launch takes the cached entry once, leaving the slot empty for any later retry.
        assert_eq!(cache.borrow_mut().take(9), Some(42));
        assert!(!cache.borrow().contains(9));
        assert_eq!(cache.borrow_mut().take(9), None);
    }

    /// Regression for the `blaze test` SIGTERM storm: when a termination signal arrives while
    /// 2 of 10 queued tests are running (width = 2), `drive_pending` must stop and drop ONLY
    /// those 2 running children, return `DriveError::Interrupted { stopped: 2 }`, and NEVER
    /// start any of the remaining 8 queued tests.
    #[test]
    fn termination_signal_stops_only_running_children_and_never_starts_remaining_tests() {
        const TOTAL: u32 = 10;
        const WIDTH: u32 = 2;

        struct DropCount<'c>(&'c Cell<u32>);
        impl Drop for DropCount<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }

        struct InterruptibleRuns {
            started: Cell<u32>,
            dropped: Cell<u32>,
            tick: Cell<u64>,
        }

        impl RunOne for InterruptibleRuns {
            async fn run(&self, _row: u32, _budget: Nanos, _: &mut Output<'_>, signals: &Signals) -> Result<RunOutcome, OneError> {
                let _guard = DropCount(&self.dropped);
                self.started.set(self.started.get() + 1);
                signals.started.set(true);
                if self.started.get() >= WIDTH {
                    // Simulate SIGTERM arriving while the first batch of `WIDTH` tests is running.
                    signals.set_terminated_for_test();
                }
                loop {
                    next_turn().await;
                    self.tick.set(self.tick.get().saturating_add(1_000_000));
                }
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
        let proofs = StandingProofs;
        let asked_ids = IdsAsked::default();
        let chk0 = Name::new(Kind::BodyCheck, ContentId([0x61; 32]));
        let chk1 = Name::new(Kind::BodyCheck, ContentId([0x62; 32]));
        let ids = build_ids(&cx, &tools, chk0, ContentId([0x11; 32]), chk1, ContentId([0x22; 32]), &proofs, &asked_ids, blaze_own::testing::bump());
        let cert = crate::start_list::Certificate::for_tests([0xaa; 32]);
        let lent = match open_sim_lent(Sim::new(77, Faults::default()), 1, heap) {
            Some(lent) => lent,
            None => panic!("open sim lent"),
        };
        let mut cache = match crate::test_cache::TestCache::open(&lent, &[], &ids, &cert, [0; 32], heap) {
            Ok((cache, _, _, _)) => cache,
            Err(err) => panic!("an empty suite list opens over a fresh store: {err:?}"),
        };
        let config = LoopConfig {
            plan: blaze_run::plan::Config {
                width: WIDTH,
                deadline: Nanos(60_000_000_000),
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([0x44; 32]),
            suites: 1,
        };
        let mut asked: Scratch<'static, blaze_run::plan::Asked<'_>> = with alloc = heap { Scratch::new() };
        let mut owners: Scratch<'static, SuiteId> = with alloc = heap { Scratch::new() };
        for row in 0..TOTAL {
            let mut bytes = [0u8; 32];
            bytes[0] = 0x77;
            bytes[1] = u8::try_from(row).unwrap_or(u8::MAX);
            with alloc = heap {
                asked.push(blaze_run::plan::Asked {
                    test: TestId(bytes),
                    path: "m::queued",
                    ignore: None,
                    bench: false,
                    should_panic: blaze_run::plan::ShouldPanic::No,
                });
                owners.push(SuiteId(0));
            }
        }
        let heads = [Head::EMPTY];
        let runs = InterruptibleRuns { started: Cell::new(0), dropped: Cell::new(0), tick: Cell::new(0) };
        let signals = Signals::default();
        let clock = || Nanos(runs.tick.get());
        let pool = match OneEach::new(&runs, &signals, &clock, heap, heap) {
            Ok(pool) => pool,
            Err(err) => panic!("OneEach: {err:?}"),
        };
        let mut runner = Runner::new(pool, &config.plan, TestHost::Macos, heap);
        let mut machine = TestLoop::new(config, heap).expect("test loop");
        let mut pending: Scratch<'static, Effect<'static>> = with alloc = heap { Scratch::new() };
        machine
            .begin_inventory(asked, owners.as_slice(), &heads, Postings::EMPTY, &[], 0, runner.zygotes().now(), &mut pending)
            .expect("begin inventory");
        machine.step(Event::Checked { errors: 0 }, runner.zygotes().now(), &mut pending).expect("checked");

        let entered_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::EnteredFn<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let read_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::RecordedRead<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let mut refuse = NoRefusal;
        let mut on_run = |_row: u32, _cache: &mut crate::test_cache::TestCache<'_, '_, Sim>| Ok::<(), DriveError>(());
        let mut printed = Covariant::new(cap::String::new(), heap);
        let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
            if let Ok(s) = core::str::from_utf8(bytes) {
                with alloc = heap { printed.push_str(s); }
            }
            Ok(())
        };
        let result = drive_pending(
            &mut machine,
            pending,
            10_000,
            10_000,
            &mut runner,
            &mut refuse,
            &mut cache,
            &entered_sink,
            &read_sink,
            &mut on_run,
            &mut print,
            None,
            heap,
        );
        // Matched by variant with the rest bound: `matches!` left a must-handle `DriveError` unread.
        match result {
            Err(DriveError::Interrupted { by: By::Interrupt, stopped: WIDTH }) => {}
            other => panic!("expected DriveError::Interrupted {{ by: By::Interrupt, stopped: {WIDTH} }}, got {other:?}"),
        }
        assert_eq!(runs.started.get(), WIDTH, "remaining queued tests must never start after termination signal");
        assert_eq!(runs.dropped.get(), WIDTH, "all running children must be stopped/dropped on abort");
        assert!(printed.is_empty(), "interrupted tests must not spam failure/signal reports: {printed}");
    }

    /// Regression proof for Ctrl-C during `blaze test`: with the ONE unified `CommandInterrupt`
    /// installed (instead of `Held::hold()`, which set `SIGINT = SIG_IGN`), a real OS `SIGINT`
    /// cancels `Signals` immediately via `CancelToken`, makes `Signals::wake_fd()` readable,
    /// aborts only the running children through `Runner` + `TestLoop` + `drive_pending`, and
    /// returns `DriveError::Interrupted { by: By::Interrupt, stopped: WIDTH }`.
    #[cfg(unix)]
    #[test]
    fn real_sigint_cancels_test_drive_via_command_interrupt_token() {
        use blaze_core::sim::Sim;
        use blaze_run::plan::Asked;
        use blaze_sys::posix::signal as sig;
        use bstd::procs::{CommandInterrupt, CommandInterruptOpts};

        // Ensure SIGINT starts as SIG_DFL (e.g. if an older test runner spawned us with SIG_IGN).
        let _ = sig::reset_default(sig::SIGINT);

        const TOTAL: u32 = 8;
        const WIDTH: u32 = 2;

        struct LiveSigintZygotes<'s> {
            signals: &'s Signals,
            started: u32,
            running: u32,
            killed: u32,
            tick: u64,
            sent_sigint: bool,
            ready_pending: bool,
            heard_ready: bool,
        }

        impl Zygotes for LiveSigintZygotes<'_> {
            fn start(&mut self, _suite: SuiteId, _width: u32) -> Result<Start, RunError> {
                self.ready_pending = true;
                Ok(Start::Running)
            }

            fn ask(&mut self, _row: u32, _test: TestId, _budget: Nanos) -> Result<(), RunError> {
                self.started += 1;
                self.running += 1;
                if self.started == WIDTH && !self.sent_sigint {
                    self.sent_sigint = true;
                    let _ = sig::raise_signal(sig::SIGINT);
                }
                Ok(())
            }

            fn end(&mut self) -> Result<(), RunError> {
                Ok(())
            }

            fn kill(&mut self) -> Result<(), RunError> {
                self.killed += self.running;
                self.running = 0;
                Ok(())
            }

            fn wait(&mut self, _until: Nanos) -> Result<(), RunError> {
                self.tick += 1_000_000;
                if self.ready_pending {
                    self.ready_pending = false;
                    self.heard_ready = true;
                }
                Ok(())
            }

            fn heard_len(&self) -> usize {
                usize::from(self.heard_ready)
            }

            fn heard(&self, at: usize) -> Option<Heard<'_>> {
                if self.heard_ready && at == 0 { Some(Heard::Ready) } else { None }
            }

            fn clear(&mut self) {
                self.heard_ready = false;
            }

            fn now(&self) -> Nanos {
                Nanos(self.tick)
            }

            fn parked(&self, _row: u32) -> Nanos {
                Nanos(0)
            }

            fn terminated(&mut self) -> Result<bool, RunError> {
                Ok(self.signals.terminate(Duration::from_nanos(self.now().0)))
            }

            fn stopped_by(&self) -> Option<By> {
                self.signals.stopped_by()
            }
        }

        struct NoRefusal;
        impl Refuse for NoRefusal {
            fn refusal(&mut self, _: u32) -> Result<Option<&str>, OneError> {
                Ok(None)
            }
        }

        let cmd_interrupt = match CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) }) {
            Ok(guard) => guard,
            Err(err) => panic!("install CommandInterrupt: {err:?}"),
        };

        let heap = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
        let proofs = StandingProofs;
        let asked_ids = IdsAsked::default();
        let chk0 = Name::new(Kind::BodyCheck, ContentId([0x61; 32]));
        let chk1 = Name::new(Kind::BodyCheck, ContentId([0x62; 32]));
        let ids = build_ids(&cx, &tools, chk0, ContentId([0x11; 32]), chk1, ContentId([0x22; 32]), &proofs, &asked_ids, blaze_own::testing::bump());
        let cert = crate::start_list::Certificate::for_tests([0xab; 32]);
        let lent = match open_sim_lent(Sim::new(78, Faults::default()), 1, heap) {
            Some(lent) => lent,
            None => panic!("open sim lent"),
        };
        let mut cache = match crate::test_cache::TestCache::open(&lent, &[], &ids, &cert, [0; 32], heap) {
            Ok((cache, _, _, _)) => cache,
            Err(err) => panic!("empty test cache: {err:?}"),
        };
        let config = LoopConfig {
            plan: blaze_run::plan::Config {
                width: WIDTH,
                deadline: Nanos(60_000_000_000),
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([9; 32]),
            suites: 1,
        };
        let mut asked = with alloc = heap { Scratch::with_capacity(bstd::int::idx(TOTAL)) };
        let mut owners = with alloc = heap { Scratch::with_capacity(bstd::int::idx(TOTAL)) };
        for i in 0..TOTAL {
            with alloc = heap {
                asked.push(Asked {
                    test: TestId([u8::try_from(i).expect("fixture index") + 1; 32]),
                    path: "t",
                    ignore: None,
                    bench: false,
                    should_panic: blaze_run::plan::ShouldPanic::No,
                });
                owners.push(SuiteId(0));
            }
        }
        let heads = [Head::EMPTY];
        let signals = Signals::default();
        let token = cmd_interrupt.token();
        signals.arm_token_for_test(token);
        assert!(token.wake_fd().is_some(), "CommandInterrupt must expose wake_fd for poll() wakeup");
        let pool = LiveSigintZygotes {
            signals: &signals,
            started: 0,
            running: 0,
            killed: 0,
            tick: 0,
            sent_sigint: false,
            ready_pending: false,
            heard_ready: false,
        };
        let mut runner = Runner::new(pool, &config.plan, TestHost::Macos, heap);
        let mut machine = match TestLoop::new(config, heap) {
            Ok(machine) => machine,
            Err(err) => panic!("test loop: {err:?}"),
        };
        let mut pending: Scratch<'static, Effect<'static>> = with alloc = heap { Scratch::new() };
        if machine
            .begin_inventory(asked, owners.as_slice(), &heads, Postings::EMPTY, &[], 0, runner.zygotes().now(), &mut pending)
            .is_err()
        {
            panic!("begin inventory");
        }
        if machine.step(Event::Checked { errors: 0 }, runner.zygotes().now(), &mut pending).is_err() {
            panic!("checked");
        }

        let entered_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::EnteredFn<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let read_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::RecordedRead<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let mut refuse = NoRefusal;
        let mut on_run = |_row: u32, _cache: &mut crate::test_cache::TestCache<'_, '_, Sim>| Ok::<(), DriveError>(());
        let mut print = |_bytes: &[u8]| -> Result<(), DriveError> { Ok(()) };
        let result = drive_pending(
            &mut machine,
            pending,
            10_000,
            10_000,
            &mut runner,
            &mut refuse,
            &mut cache,
            &entered_sink,
            &read_sink,
            &mut on_run,
            &mut print,
            None,
            heap,
        );
        match result {
            Err(DriveError::Interrupted { by: By::Interrupt, stopped: WIDTH }) => {}
            other => panic!("expected DriveError::Interrupted {{ by: By::Interrupt, stopped: {WIDTH} }}, got {other:?}"),
        }
        assert_eq!(runner.zygotes().started, WIDTH, "remaining tests must not start after real SIGINT");
        assert_eq!(runner.zygotes().killed, WIDTH, "running children must be killed on real SIGINT");
        drop(cmd_interrupt);
    }

    /// End-to-end driver proof through `prepare_suites_with_opts` + `drive_pending`:
    /// 1. Suite 0 reads `fixtures/a.json` (`FileBytes`); Suite 1 is impure (`NotKept::Clock`).
    /// 2. After cold commit, a warm repeat reuses Suite 0 with 0 runs while Suite 1 ALWAYS reruns!
    /// 3. Editing `fixtures/a.json` invalidates Suite 0 (even with identical code `cert`); reverting
    ///    it hits `TestCache::look` directly!
    #[test]
    fn read_invalidation_and_impure_clock_rerun_end_to_end_through_prepare_suites() {
        use blaze_run::oscall::ReadKind;
        use crate::test_cache::{CheckoutHash, OpenOpts, ReadSource, RecordedRead, TestCachePlant, digest_file_bytes};

        struct FixtureSrc<'a>(&'a [u8]);
        impl ReadSource for FixtureSrc<'_> {
            fn eval(&self, kind: ReadKind, target: &str) -> Option<ReadDigest> {
                if kind == ReadKind::FileBytes && target == "fixtures/a.json" {
                    Some(digest_file_bytes(Some(self.0)))
                } else {
                    None
                }
            }
        }

        struct ReadAndClockRuns<'s, 'a> {
            spawns: Cell<u32>,
            syms: [FnName; 2],
            items: [ItemKey; 2],
            keys: [[u8; 32]; 2],
            entered_sink: &'s RefCell<Scratch<'a, (SuiteId, crate::test_cache::EnteredFn<'a>)>>,
            read_sink: &'s RefCell<Scratch<'a, (SuiteId, RecordedRead<'a>)>>,
            alloc: Alloc<'a>,
        }

        impl RunOne for ReadAndClockRuns<'_, '_> {
            async fn run(&self, row: u32, _budget: Nanos, _output: &mut Output<'_>, _signals: &Signals) -> Result<RunOutcome, OneError> {
                self.spawns.set(self.spawns.get().saturating_add(1));
                let idx = usize::try_from(row).unwrap_or(0);
                let sym = self.syms.get(idx).copied().unwrap_or(FnName([0; 32]));
                let tabled = self.items.get(idx).copied().unwrap_or(ItemKey(0));
                let code_key = self.keys.get(idx).copied().unwrap_or([0; 32]);
                let suite = SuiteId(row);
                let mut name = with alloc = self.alloc { Scratch::with_capacity(20) };
                with alloc = self.alloc {
                    name.extend_from_slice(&instance_name_bytes(tabled));
                    self.entered_sink.borrow_mut().push((
                        suite,
                        crate::test_cache::EnteredFn { symbol: sym, code_key, tabled, name },
                    ));
                }
                let heap = blaze_own::testing::heap().alloc();
                let mut entered = with alloc = heap { Scratch::new() };
                with alloc = heap { entered.push(sym); }
                let mut reads = with alloc = heap { Scratch::new() };
                let keep = if row == 0 {
                    let rname = ReadKind::FileBytes.read_name("fixtures/a.json");
                    with alloc = heap { reads.push(rname); }
                    with alloc = self.alloc {
                        self.read_sink.borrow_mut().push((
                            suite,
                            RecordedRead {
                                kind: ReadKind::FileBytes,
                                target: with alloc = self.alloc { Covariant::new(cap::String::from_str("fixtures/a.json"), self.alloc) },
                            },
                        ));
                    }
                    Ok(())
                } else {
                    Err(NotKept::Clock)
                };
                Ok(RunOutcome {
                    how: How::Reported(Said::Returned),
                    keep,
                    keep_detail: None,
                    panic_text: Covariant::new(cap::String::new(), heap),
                    entered,
                    reads,
                })
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let Ok(builder) = test_builder() else { panic!("builder") };
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
        let tools_digest = crate::test_cache::tools_digest(&tools);
        let chk0 = Name::new(Kind::BodyCheck, ContentId([0x61; 32]));
        let chk1 = Name::new(Kind::BodyCheck, ContentId([0x62; 32]));
        let item0 = item_of(S0, 1);
        let item1 = item_of(S1, 1);
        let sym0 = FnName([0x91; 32]);
        let sym1 = FnName([0x92; 32]);
        let unit0 = TestUnit {
            at: 0,
            key: CrateItemKey(ContentId([S0; 32])),
            package: "pkg_a",
            target: "a",
            tests: TestRows::Main(LibKey(ContentId([0x81; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let unit1 = TestUnit {
            at: 1,
            key: CrateItemKey(ContentId([S1; 32])),
            package: "pkg_b",
            target: "b",
            tests: TestRows::Main(LibKey(ContentId([0x82; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let proofs = StandingProofs;
        let asked = IdsAsked::default();
        let ids = build_ids(&cx, &tools, chk0, ContentId([0x11; 32]), chk1, ContentId([0x22; 32]), &proofs, &asked, blaze_own::testing::bump());
        let gd = crate::test_cache::grants_digest(None);
        let specs = [
            SuiteSpec { unit: unit0, builder, digests: Some(crate::test_cache::test_suite_digests(unit0.key, &builder, &ids, tools_digest)), grants_digest: gd },
            SuiteSpec { unit: unit1, builder, digests: Some(crate::test_cache::test_suite_digests(unit1.key, &builder, &ids, tools_digest)), grants_digest: gd },
        ];
        let name0 = instance_name_bytes(item0);
        let name1 = instance_name_bytes(item1);
        let Some(code_key0) = blaze_ladder::body_ids::instance_key(blaze_code::record::Symbol(sym0.0), item0, &name0, &ids, &builder, &builder.producer, heap).map(|k| k.0.0) else { panic!("ck0") };
        let Some(code_key1) = blaze_ladder::body_ids::instance_key(blaze_code::record::Symbol(sym1.0), item1, &name1, &ids, &builder, &builder.producer, heap).map(|k| k.0.0) else { panic!("ck1") };
        let cert = crate::start_list::Certificate::for_tests([0xaa; 32]);
        let checkout = CheckoutHash::of_path("/work/e2e-reads");
        let cfg = LoopConfig {
            plan: blaze_run::plan::Config {
                width: 2,
                deadline: Nanos(10_000_000_000),
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([0xaa; 32]),
            suites: 2,
        };

        let tick = Cell::new(0u64);
        let clock = || {
            let next = tick.get().saturating_add(1_000);
            tick.set(next);
            Nanos(next)
        };
        let Some(lent1) = open_sim_lent(Sim::new(301, Faults::default()), 1, heap) else { panic!("lent1") };

        // 1. Cold run: both suite 0 (reads fixtures/a.json) and suite 1 (NotKept::Clock) execute.
        let src_v1 = FixtureSrc(b"{\"v\":1}");
        {
            let mut out = Covariant::new(cap::String::new(), heap);
            let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
                if let Ok(s) = core::str::from_utf8(bytes) {
                    with alloc = heap { out.push_str(s); }
                }
                Ok(())
            };
            let opts = OpenOpts { checkout, changed_items: None, reads: &src_v1, plant: TestCachePlant::None };
            let Ok(PreparedSuites::Dirty(mut dirty)) = prepare_suites_with_opts(&specs, &ids, &cert, tools_digest, cfg, 0, &[], &lent1, opts, &clock, &mut print, blaze_own::testing::bump()) else {
                panic!("cold must be dirty");
            };
            let entered_sink: RefCell<Scratch<'_, (SuiteId, crate::test_cache::EnteredFn<'_>)>> = RefCell::new(with alloc = dirty.alloc { Scratch::new() });
            let read_sink: RefCell<Scratch<'_, (SuiteId, RecordedRead<'_>)>> = RefCell::new(with alloc = dirty.alloc { Scratch::new() });
            {
                let runs = ReadAndClockRuns {
                    spawns: Cell::new(0),
                    syms: [sym0, sym1],
                    items: [item0, item1],
                    keys: [code_key0, code_key1],
                    entered_sink: &entered_sink,
                    read_sink: &read_sink,
                    alloc: dirty.alloc,
                };
                let signals = Signals::default();
                let Ok(pool) = OneEach::new(&runs, &signals, &clock, dirty.alloc, heap) else { panic!("OneEach") };
                let mut runner = Runner::new(pool, &cfg.plan, TestHost::Macos, dirty.alloc);
                let mut refuse = NoRefusal;
                let mut on_run = |_row: u32, _cache: &mut crate::test_cache::TestCache<'_, '_, Sim>| Ok::<(), DriveError>(());
                let res = drive_pending(&mut dirty.machine, dirty.pending_runs, dirty.steps_left, dirty.most, &mut runner, &mut refuse, &mut dirty.cache, &entered_sink, &read_sink, &mut on_run, &mut print, None, dirty.alloc);
                bstd::test::expect_ok(res);
                assert_eq!(runs.spawns.get(), 2);
            }
            bstd::test::expect_ok(dirty.cache.commit(&ids));
        }
        bstd::test::expect_ok(after_answer(&cx, &lent1, 0));

        // 2. Warm reopen with unchanged fixture: Suite 0 is CACHED (!is_suite_dirty(0)),
        //    Suite 1 (NotKept::Clock) ALWAYS reruns (is_suite_dirty(1) == true)!
        let Some(lent2) = open_sim_lent(lent1.into_store().into_driver(), 2, heap) else { panic!("lent2") };
        {
            let mut out = Covariant::new(cap::String::new(), heap);
            let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
                if let Ok(s) = core::str::from_utf8(bytes) {
                    with alloc = heap { out.push_str(s); }
                }
                Ok(())
            };
            let opts = OpenOpts { checkout, changed_items: None, reads: &src_v1, plant: TestCachePlant::None };
            let Ok(PreparedSuites::Dirty(dirty)) = prepare_suites_with_opts(&specs, &ids, &cert, tools_digest, cfg, 0, &[], &lent2, opts, &clock, &mut print, blaze_own::testing::bump()) else {
                panic!("impure clock suite must keep PreparedSuites::Dirty");
            };
            assert!(!dirty.is_suite_dirty(0), "unchanged fixture suite 0 must hit cache");
            assert!(dirty.is_suite_dirty(1), "NotKept::Clock suite 1 must ALWAYS rerun");
            assert_eq!(dirty.pending_count(), 1);
        }

        // 3. Edit fixtures/a.json (identical code cert!): BOTH suite 0 (edited fixture) and
        //    suite 1 (NotKept::Clock) are dirty!
        let src_v2 = FixtureSrc(b"{\"v\":2}");
        {
            let mut out = Covariant::new(cap::String::new(), heap);
            let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
                if let Ok(s) = core::str::from_utf8(bytes) {
                    with alloc = heap { out.push_str(s); }
                }
                Ok(())
            };
            let opts = OpenOpts { checkout, changed_items: None, reads: &src_v2, plant: TestCachePlant::None };
            let Ok(PreparedSuites::Dirty(dirty)) = prepare_suites_with_opts(&specs, &ids, &cert, tools_digest, cfg, 0, &[], &lent2, opts, &clock, &mut print, blaze_own::testing::bump()) else {
                panic!("edited fixture must be dirty");
            };
            assert!(dirty.is_suite_dirty(0), "edited fixture must invalidate reading suite 0");
            assert!(dirty.is_suite_dirty(1), "NotKept::Clock suite 1 must still rerun");
            assert_eq!(dirty.pending_count(), 2);
        }
    }

    #[test]
    fn test_provider_value_is_deterministic_per_test_key_and_keeps_os_wall_clock() {
        let heap = blaze_own::testing::heap().alloc();
        let key_a = LibKey(ContentId([0x11; 32]));
        let key_b = LibKey(ContentId([0x22; 32]));
        let a1 = with alloc = heap { format_test_provider(key_a) };
        let a2 = with alloc = heap { format_test_provider(key_a) };
        let b1 = with alloc = heap { format_test_provider(key_b) };
        assert_eq!(a1.as_str(), a2.as_str(), "provider seed must be deterministic for one test key");
        assert_ne!(a1.as_str(), b1.as_str(), "distinct test keys must produce distinct provider seeds");
        assert!(a1.starts_with("1:"), "expected D177 version 1 prefix, got {}", a1.as_str());
        assert!(a1.ends_with(":os"), "wall clock must remain on :os, got {}", a1.as_str());
        assert_eq!(a1.len(), 2 + 64 + 3, "expected 1:<64 hex>:os, got {}", a1.as_str());
        let hex_part = &a1.as_str()[2..66];
        assert!(hex_part.bytes().all(|b| b.is_ascii_hexdigit()), "seed must be 64 hex chars: {hex_part}");
    }
}

#[cfg(test)]
mod doctest_drive_tests {
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::out::Out;
    use bstd::path::Path;
    use bstd::test::BUDGET;

    const TEST_CFG: &[(&str, Option<&str>)] = &[("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];

    struct BufSink {
        buf: std::sync::Arc<std::sync::Mutex<std::vec::Vec<u8>>>,
    }

    impl bstd::out::OutSink for BufSink {
        fn write_chunk(&self, _cx: &bstd::Cx, bytes: &[u8]) -> Result<(), &'static str> {
            let mut g = self.buf.lock().map_err(|_| "buf sink poisoned")?;
            g.extend_from_slice(bytes);
            Ok(())
        }
    }

    fn setup_sim_world(seed: u64, manifest: &str, lib_rs: &str) -> (Io, blaze_toolchain::ToolchainId) {
        let mut world = SimWorld::new(seed, Limits::USUAL);
        world.env = vec![("HOME".into(), "/h".into())];
        let io = Io::simulated(world);
        let heap = blaze_own::testing::heap();
        let (toolchain, files) = blaze_world::fixture::shelf(
            crate::graph::TRIPLE,
            blaze_world::fixture::STD,
            TEST_CFG,
            heap.alloc(),
        );
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        for (name, bytes) in files {
            let p = Path::new(&format!("h/{}/{name}", crate::toolchain::SHELF)).expect("shelf path");
            fs.root().publish(&cx, &p, Content::bytes(&bytes), Durable::No).expect("write shelf");
        }
        fs.root()
            .publish(&cx, &Path::new("ws/Cargo.toml").expect("manifest"), Content::bytes(manifest.as_bytes()), Durable::No)
            .expect("write manifest");
        fs.root()
            .publish(&cx, &Path::new("ws/src/lib.rs").expect("lib"), Content::bytes(lib_rs.as_bytes()), Durable::No)
            .expect("write lib");
        (io, toolchain)
    }

    fn run_sim_doctests(
        io: &Io,
        toolchain: blaze_toolchain::ToolchainId,
        pkg: &str,
    ) -> (crate::doctest::DoctestSummary, std::string::String) {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let env = io.env();
        let host = io.need_host().expect("host");
        let clock = io.need_clock().expect("clock");
        let mut rng = io.need_rng().expect("rng");
        let heap = blaze_own::testing::heap();
        let out_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let err_buf = std::sync::Arc::new(std::sync::Mutex::new(std::vec::Vec::new()));
        let out = Out::with_sink_in(
            bstd::out::Stream::Out,
            bstd::term::Tty::NotTerminal,
            BufSink { buf: std::sync::Arc::clone(&out_buf) },
            heap.shared(),
        );
        let err = Out::with_sink_in(
            bstd::out::Stream::Err,
            bstd::term::Tty::NotTerminal,
            BufSink { buf: std::sync::Arc::clone(&err_buf) },
            heap.shared(),
        );
        let mut phases = std::boxed::Box::new(crate::Phases::new(clock.clone()));
        let mut flags = crate::Flags::empty();
        flags.dir = Some("ws");
        flags.workers = core::num::NonZeroU32::new(1);
        flags.driver = Some(crate::engine_ready_edit::Driver::Phases);
        let summary = match crate::doctest::run_doctests_for_checkout_with_toolchain(
            &cx, &fs, env.as_ref(), None, &host, &clock, &mut rng, &out, &err, &mut phases, heap, &flags, &[pkg], false, None, toolchain,
        ) {
            Ok(summary) => summary,
            Err(error) => panic!("run_doctests_for_checkout failed: {error}"),
        };
        let text = out_buf
            .lock()
            .map(|g| std::string::String::from_utf8_lossy(&g).into_owned())
            .unwrap_or_default();
        (summary, text)
    }

    /// Issue #2917 regression: a `compile_fail` doctest that unexpectedly compiles MUST FAIL
    /// loudly and NEVER be silently reported green, while a genuinely failing `compile_fail`,
    /// a valid `no_run` calling the library crate, an `ignore` doctest, and `[lib] doctest = false`
    /// all behave accurately through Blaze's own check pipeline (zero `rustdoc`, zero `rustc`).
    #[test]
    fn failing_compile_fail_doctest_is_never_silently_reported_green() {
        let manifest = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

        // 1. Exact Issue #2917 repro: `compile_fail` doctest that compiles cleanly -> MUST FAIL!
        let bad_lib = "\
/// ```compile_fail
/// let x: u32 = 1; // compiles, so this doctest must FAIL
/// ```
pub fn f() {}
#[test]
fn unit() {}
";
        let (io_bad, tc_bad) = setup_sim_world(29171, manifest, bad_lib);
        let (summary_bad, output_bad) = run_sim_doctests(&io_bad, tc_bad, "demo");
        assert_eq!(summary_bad.total, 1, "must extract the compile_fail doctest");
        assert_eq!(summary_bad.passed, 0, "unexpectedly-compiling compile_fail must not pass: {output_bad}");
        assert_eq!(summary_bad.failed, 1, "unexpectedly-compiling compile_fail must FAIL: {output_bad}");
        assert_eq!(summary_bad.not_run, 0, "must actually check, not skip: {output_bad}");
        assert!(!summary_bad.ok(), "summary must fail (never false green)");
        assert!(output_bad.contains("FAILED doctest demo::src/lib.rs:1"), "{output_bad}");
        assert!(output_bad.contains("compile_fail doctest compiled unexpectedly"), "{output_bad}");

        // 2. Control: a genuinely failing `compile_fail` + valid `no_run` calling `demo::add` + `ignore`.
        let good_lib = "\
/// ```compile_fail
/// let x: u32 = \"not a u32\";
/// ```
///
/// ```no_run
/// let sum: u32 = demo::add(1, 2);
/// let _ = sum;
/// ```
///
/// ```ignore
/// this_is_ignored();
/// ```
pub fn add(a: u32, b: u32) -> u32 { a + b }
";
        let (io_good, tc_good) = setup_sim_world(29172, manifest, good_lib);
        let (summary_good, output_good) = run_sim_doctests(&io_good, tc_good, "demo");
        assert_eq!(summary_good.total, 3, "{output_good}");
        assert_eq!(summary_good.passed, 2, "compile_fail + no_run must pass: {output_good}");
        assert_eq!(summary_good.failed, 0, "expected 0 failures: {output_good}");
        assert_eq!(summary_good.ignored, 1, "expected 1 ignored: {output_good}");
        assert_eq!(summary_good.not_run, 0, "expected 0 not_run: {output_good}");
        assert!(summary_good.ok(), "{output_good}");

        // 3. Opt-out: `[lib] doctest = false` skips doctest extraction completely.
        let opt_out_manifest = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ndoctest = false\n";
        let (io_opt_out, tc_opt_out) = setup_sim_world(29173, opt_out_manifest, bad_lib);
        let (summary_opt_out, output_opt_out) = run_sim_doctests(&io_opt_out, tc_opt_out, "demo");
        assert_eq!(summary_opt_out.total, 0, "doctest = false must skip extraction: {output_opt_out}");
        assert!(summary_opt_out.ok());
        assert!(output_opt_out.is_empty(), "0 doctests must print nothing extra: {output_opt_out}");
    }
}

#[cfg(all(test, unix))]
mod process_per_test_tests {
    use core::sync::atomic::{AtomicUsize, Ordering};

    use blaze_core::sim::{Faults, Sim};
    use blaze_run::plan::{Asked, Config, FailFast, Filter, Ignored, ShouldPanic};
    use blaze_run::zygote::ProcessMode;
    use blaze_sys::posix::proc as sys_proc;

    use super::{
        Cell, ContentId, Covariant, Cx, Deadline, DriveError, Duration, Effect, Event, Head, How, LoopConfig,
        Nanos, OneEach, OneError, Output, ParentDeath, Piped, Postings, RefCell, Refuse, RunIds, RunOne,
        RunOutcome, RunSpec, Runner, Said, Scratch, Signals, Started, Status, Streams, SuiteId, TestHost,
        TestId, TestLoop, Waited, Zygotes, cap, child_outcome, drive_pending, failure_short_label, list, next_turn,
    };

    /// Forks a real OS child process that swaps `counter` to `42` and returns `(prev, after)`
    /// via `blaze_sys::posix::proc::fork_atomic_swap` without touching any uncompiled JIT slot.
    fn probe_static_in_forked_child(counter: &AtomicUsize) -> (usize, usize) {
        match sys_proc::fork_atomic_swap(counter, 42) {
            Ok(pair) => pair,
            Err(err) => panic!("fork_atomic_swap failed: {err:?}"),
        }
    }

    /// Runs `script` in a real isolated OS child process (`/bin/sh -c`) via `bstd::procs::Spawner`,
    /// capturing stdout/stderr into `output` and returning the exact `How` (exit 0 or signal).
    fn run_sh_in_child(script: &str, output: &mut Output<'_>) -> How {
        let io = match bstd::io::Io::native(bstd::io::NativeWorld {
            root: std::path::Path::new("/tmp"),
            threads: 1,
            env: bstd::env::Vars::given(std::vec::Vec::new()),
            args: bstd::args::ArgList::given(std::vec::Vec::new()),
            host_name: std::sync::Arc::from(""),
            seed: Some(1),
            above: 0,
            limits: bstd::io::Limits::USUAL,
        }) {
            Ok(io) => io,
            Err(err) => panic!("Io::native: {err:?}"),
        };
        let cx = match io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) {
            Ok(cx) => cx,
            Err(err) => panic!("io.cx: {err:?}"),
        };
        let host = match io.need_host() {
            Ok(host) => host,
            Err(err) => panic!("need_host: {err:?}"),
        };
        let spawner = match host.spawner() {
            Ok(spawner) => spawner,
            Err(err) => panic!("spawner: {err:?}"),
        };
        let spec = RunSpec {
            program: "/bin/sh",
            arg0: None,
            args: &["-c", script],
            env: &[],
            dir: "/tmp",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, pipes } = match spawner.start(&cx, &spec) {
            Ok(started) => started,
            Err(err) => panic!("spawn /bin/sh: {err:?}"),
        };
        let until = Deadline::after(child.now(), Duration::from_secs(5));
        let mut chunk = [0u8; 4096];
        for pipe in [pipes.stdout, pipes.stderr].into_iter().flatten() {
            loop {
                match pipe.read(&mut chunk, until) {
                    Ok(Piped::Bytes(n)) => {
                        if let Some(slice) = chunk.get(..n) {
                            output.push(slice);
                        }
                    }
                    Ok(Piped::Closed | Piped::Deadline) => break,
                    Err(err) => panic!("read child pipe: {err:?}"),
                }
            }
        }
        let waited = match child.wait(until) {
            Ok(w) => w,
            Err(err) => panic!("wait /bin/sh: {err:?}"),
        };
        match waited {
            Waited::Ended(exit) => child_outcome(exit),
            Waited::Running(running) => match running.kill() {
                Ok(_) => How::TimedOut { after: Nanos(5_000_000_000) },
                Err(err) => panic!("kill timed-out /bin/sh: {err:?}"),
            },
        }
    }

    fn drive_with_config<'p, R: RunOne>(
        runs: &R,
        paths: &[&'p str],
        plan: Config<'p>,
    ) -> (Status, Covariant<'static, cap::String>, u32) {
        let heap = blaze_own::testing::heap().alloc();
        let config = LoopConfig {
            plan,
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: false,
            run: blaze_run::CheckoutKey([0x55; 32]),
            suites: 1,
        };
        let mut asked: Scratch<'static, Asked<'_>> = with alloc = heap { Scratch::with_capacity(paths.len()) };
        let mut owners: Scratch<'static, SuiteId> = with alloc = heap { Scratch::with_capacity(paths.len()) };
        for (idx, &path) in paths.iter().enumerate() {
            let mut bytes = [0u8; 32];
            bytes[0] = 0x66;
            bytes[1] = u8::try_from(idx).unwrap_or(u8::MAX);
            with alloc = heap {
                asked.push(Asked { test: TestId(bytes), path, ignore: None, should_panic: ShouldPanic::No, bench: false });
                owners.push(SuiteId(0));
            }
        }
        let heads = [Head::EMPTY];
        let tick = Cell::new(0u64);
        let clock = || {
            let next = tick.get().saturating_add(1_000_000);
            tick.set(next);
            Nanos(next)
        };
        let signals = Signals::default();
        let pool = match OneEach::new(runs, &signals, clock, heap, heap) {
            Ok(pool) => pool,
            Err(err) => panic!("OneEach: {err:?}"),
        };
        let mut runner = Runner::new(pool, &config.plan, TestHost::THIS, heap);
        let mut machine = match TestLoop::new(config, heap) {
            Ok(m) => m,
            Err(err) => panic!("TestLoop: {err:?}"),
        };
        let mut out: Scratch<'static, Effect<'static>> = with alloc = heap { Scratch::new() };
        let now = runner.zygotes().now();
        if let Err(err) = machine.begin_inventory(asked, owners.as_slice(), &heads, Postings::EMPTY, &[], 0, now, &mut out) {
            panic!("begin_inventory: {err:?}");
        }
        if let Err(err) = machine.step(Event::Checked { errors: 0 }, runner.zygotes().now(), &mut out) {
            panic!("checked: {err:?}");
        }
        struct NoRefusal;
        impl Refuse for NoRefusal {
            fn refusal(&mut self, _: u32) -> Result<Option<&str>, OneError> {
                Ok(None)
            }
        }
        let lent = {
            let name = match blaze_core::FileName::new("store") {
                Some(name) => name,
                None => panic!("store filename"),
            };
            let cfg = crate::store::plain_place::config(
                name,
                &blaze_cas::plain::Settings::default(),
                crate::store::plain_place::Facts { boot: Some(1), nonce: 1 },
                heap,
            );
            match crate::store::plain_place::open(Sim::new(91, Faults::default()), cfg, heap) {
                Ok(lent) => lent,
                Err(err) => panic!("open sim lent: {err:?}"),
            }
        };
        let mut cache = {
            let cx = crate::store::plain_place::test_cx();
            let tools: [blaze_drive::Tool; blaze_drive::key::KINDS] =
                core::array::from_fn(|at| blaze_drive::Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
            let asked_ids = crate::run_ids::Asked::default();
            struct EmptyCrates;
            impl crate::run_ids::CrateTable<'static> for EmptyCrates {
                fn len(&self) -> usize { 0 }
                fn key(&self, _: usize) -> blaze_id::CrateItemKey { blaze_id::CrateItemKey(ContentId([0; 32])) }
                fn name(&self, _: usize) -> &'static str { "" }
                fn place(&self, _: usize) -> crate::run_ids::Place { crate::run_ids::Place::Checkout }
                fn each_dep(&self, _: usize, _: &mut dyn FnMut(usize)) {}
            }
            struct EmptyAns;
            impl crate::run_ids::Today for EmptyAns {
                fn out(&self, _: blaze_drive::Name) -> Result<Option<ContentId>, blaze_engine::last::LastError> {
                    Ok(None)
                }
                fn cell(&self, _: blaze_drive::Name, _: blaze_drive::Cell) -> Option<ContentId> { None }
            }
            impl crate::run_ids::Answer for EmptyAns {
                fn open(&mut self, _: &Cx, _: blaze_drive::Name, _: &mut dyn FnMut(crate::run_ids::Seen<'_>) -> Result<(), crate::run_ids::RunIdsError<'static>>) -> Result<bool, crate::run_ids::RunIdsError<'static>> { Ok(false) }
                fn skipped(&self, _: blaze_drive::Name) -> bool { false }
                fn body(&mut self, _: &Cx, _: blaze_drive::Name, _: blaze_drive::Tool, _: Option<(ContentId, blaze_drive::Name)>, _: &mut crate::run_ids::BodyScratch<'_>) -> Result<Option<crate::run_ids::BodyFacts>, crate::run_ids::RunIdsError<'static>> { Ok(None) }
            }
            struct EmptyProofs;
            impl crate::run_ids::BodyReads for EmptyProofs {
                fn proof(&self, check: blaze_drive::Name, _: u32) -> Result<crate::run_ids::Proof, crate::run_ids::Unread> {
                    Ok(crate::run_ids::ProofFold::new(check).finish())
                }
            }
            let mut ans = EmptyAns;
            let ids = match RunIds::new(
                &cx,
                blaze_toolchain::ToolchainId(blaze_toolchain::PINNED.0),
                &EmptyCrates,
                &tools,
                &[],
                &[],
                &mut ans,
                None,
                crate::run_ids::Most::USUAL,
                blaze_own::testing::bump(),
            ) {
                Ok(ids) => ids,
                Err(err) => panic!("RunIds::new: {err:?}"),
            };
            let rids = match ids.reading::<crate::run_ids::ByNeed>(crate::run_ids::ReadsFrom::new(
                &EmptyProofs,
                &asked_ids,
                crate::run_ids::Most::USUAL,
            )) {
                Ok(rids) => rids,
                Err(err) => panic!("ids.reading: {err:?}"),
            };
            let cert = crate::start_list::Certificate::for_tests([0xbb; 32]);
            match crate::test_cache::TestCache::open(&lent, &[], &rids, &cert, [0; 32], heap) {
                Ok((cache, _, _, _)) => cache,
                Err(err) => panic!("open empty test cache: {err:?}"),
            }
        };
        let entered_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::EnteredFn<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let read_sink: RefCell<Scratch<'static, (SuiteId, crate::test_cache::RecordedRead<'static>)>> = RefCell::new(with alloc = heap { Scratch::new() });
        let mut refuse = NoRefusal;
        let mut on_run = |_row: u32, _cache: &mut crate::test_cache::TestCache<'_, '_, Sim>| Ok::<(), DriveError>(());
        let mut printed = Covariant::new(cap::String::new(), heap);
        let mut print = |bytes: &[u8]| -> Result<(), DriveError> {
            if let Ok(s) = core::str::from_utf8(bytes) {
                with alloc = heap { printed.push_str(s); }
            }
            Ok(())
        };
        let status = match drive_pending(
            &mut machine,
            out,
            10_000,
            10_000,
            &mut runner,
            &mut refuse,
            &mut cache,
            &entered_sink,
            &read_sink,
            &mut on_run,
            &mut print,
            None,
            heap,
        ) {
            Ok(status) => status,
            Err(err) => panic!("drive_pending failed: {err:?}"),
        };
        (status, printed, machine.fail_fast_skipped())
    }

    /// Issue #1443 proof 1: real process-per-test isolation prevents a test mutating a global
    /// `static AtomicUsize` and process environment variable from leaking into a sibling test.
    #[test]
    fn process_per_test_isolates_static_state_and_env_across_real_child_processes() {
        static SHARED_STATIC: AtomicUsize = AtomicUsize::new(0);

        struct StaticAndEnvIsolationRuns {
            seen_before: [Cell<usize>; 2],
        }

        impl RunOne for StaticAndEnvIsolationRuns {
            async fn run(&self, row: u32, _budget: Nanos, output: &mut Output<'_>, _signals: &Signals) -> Result<RunOutcome, OneError> {
                // 1. Real forked child mutates `SHARED_STATIC` (0 -> 42) and reports the value
                //    it observed BEFORE mutating; sibling child must also observe 0!
                let (prev, after) = probe_static_in_forked_child(&SHARED_STATIC);
                if let Some(slot) = self.seen_before.get(usize::try_from(row).unwrap_or(usize::MAX)) {
                    slot.set(prev);
                }
                assert_eq!(after, 42, "child {row} must see its own static mutation");
                // 2. Real spawned child process mutates an environment variable and cwd in row 0;
                //    row 1 verifies that neither mutation leaked across processes.
                let script = if row == 0 {
                    "export BLAZE_ISSUE_1443_LEAK=mutated_by_row_0; cd /; test \"$BLAZE_ISSUE_1443_LEAK\" = \"mutated_by_row_0\" && test \"$(pwd)\" = \"/\""
                } else {
                    "test -z \"${BLAZE_ISSUE_1443_LEAK:-}\" && test \"$(pwd -P)\" != \"/\""
                };
                let sh_how = run_sh_in_child(script, output);
                let final_how = if prev == 0 && after == 42 && matches!(sh_how, How::Reported(Said::Returned)) {
                    How::Reported(Said::Returned)
                } else {
                    How::NoReport { code: 1, torn: 0 }
                };
                next_turn().await;
                Ok(RunOutcome::untraced(final_how))
            }
        }

        // Run sequentially (`width = 1`) so row 0 finishes its mutations BEFORE row 1 even starts!
        let runs = StaticAndEnvIsolationRuns { seen_before: [Cell::new(usize::MAX), Cell::new(usize::MAX)] };
        let plan = Config {
            width: 1,
            deadline: Nanos(10_000_000_000),
            run_all: false,
            ignored: Ignored::Skip,
            benches: false,
            filter: Filter::All,
            skip: &[],
            fail_fast: FailFast::Off,
        };
        let (status, report, _) = drive_with_config(&runs, &["m::mutates_static_and_env", "m::sees_clean_static_and_env"], plan);
        assert!(status.passed(), "both isolated tests must pass: {report}");
        assert_eq!((status.passed, status.failed), (2, 0), "{report}");
        assert_eq!(runs.seen_before[0].get(), 0, "row 0 must start with clean static 0");
        assert_eq!(runs.seen_before[1].get(), 0, "row 1 must NOT observe row 0's static mutation");
        assert_eq!(SHARED_STATIC.load(Ordering::SeqCst), 0, "parent static must remain untouched");
    }

    /// Issue #1443 proof 2: a test that aborts with a genuine OS `SIGABRT` fails ONLY that single
    /// test with its exact signal name (`SIGABRT`) and captured output, while sibling tests still
    /// run and pass (Rule 20).
    #[test]
    fn real_sigabrt_crash_fails_only_crashing_test_with_signal_name_and_siblings_pass() {
        struct SigabrtAndSiblingsRuns {
            started: Cell<u32>,
        }

        impl RunOne for SigabrtAndSiblingsRuns {
            async fn run(&self, row: u32, _budget: Nanos, output: &mut Output<'_>, _signals: &Signals) -> Result<RunOutcome, OneError> {
                self.started.set(self.started.get().saturating_add(1));
                let script = if row == 0 {
                    "printf 'diagnostic before SIGABRT in row 0\\n'; kill -ABRT $$"
                } else {
                    "printf 'sibling passed\\n'"
                };
                let how = run_sh_in_child(script, output);
                next_turn().await;
                Ok(RunOutcome::untraced(how))
            }
        }

        let runs = SigabrtAndSiblingsRuns { started: Cell::new(0) };
        let plan = Config {
            width: 2,
            deadline: Nanos(10_000_000_000),
            run_all: false,
            ignored: Ignored::Skip,
            benches: false,
            filter: Filter::All,
            skip: &[],
            fail_fast: FailFast::Off,
        };
        let (status, report, skipped) = drive_with_config(
            &runs,
            &["m::aborts_with_sigabrt", "m::sibling_one", "m::sibling_two"],
            plan,
        );
        assert_eq!(runs.started.get(), 3, "all 3 tests must run under default keep-going: {report}");
        assert_eq!((status.passed, status.failed, status.not_run), (2, 1, 0), "{report}");
        assert_eq!(skipped, 0);
        assert!(!status.passed());
        assert!(report.contains("FAILED m::aborts_with_sigabrt after ") && report.contains("ended by signal 6 (SIGABRT)"), "{report}");
        assert!(report.contains("diagnostic before SIGABRT in row 0"), "captured output missing: {report}");
        assert!(report.contains("FAILED m::aborts_with_sigabrt: ended by signal 6 (SIGABRT)"), "{report}");
        assert!(report.contains("1 SIGABRT: m::aborts_with_sigabrt"), "signal cause grouping missing: {report}");
        assert!(!report.contains("FAILED m::sibling_one") && !report.contains("FAILED m::sibling_two"), "{report}");
        // Verify live TUI short labels report exact signal names.
        assert_eq!(failure_short_label(blaze_run::plan::Failure::Signal { number: 6 }), "SIGABRT");
        assert_eq!(failure_short_label(blaze_run::plan::Failure::Signal { number: 11 }), "SIGSEGV");
        assert_eq!(failure_short_label(blaze_run::plan::Failure::Signal { number: 9 }), "SIGKILL");
    }

    /// Issue #1443 proof 3: `BLAZE_TEST_PROCESSES=one` opt-out cleanly serializes execution to one
    /// process slot (`width = 1`), and `--fail-fast` halts starting remaining queued tests after
    /// the first real `SIGABRT` failure while `--no-fail-fast` runs all siblings.
    #[test]
    fn blaze_test_processes_one_and_fail_fast_work_cleanly_through_one_each() {
        struct TrackedRuns {
            fail_row: Option<u32>,
            started: Cell<u32>,
            live: Cell<u32>,
            peak: Cell<u32>,
        }

        impl RunOne for TrackedRuns {
            async fn run(&self, row: u32, _budget: Nanos, output: &mut Output<'_>, _signals: &Signals) -> Result<RunOutcome, OneError> {
                self.started.set(self.started.get().saturating_add(1));
                let now_live = self.live.get().saturating_add(1);
                self.live.set(now_live);
                self.peak.set(self.peak.get().max(now_live));
                next_turn().await;
                let script = if self.fail_row == Some(row) {
                    "printf 'aborting under fail-fast\\n'; kill -ABRT $$"
                } else {
                    "true"
                };
                let how = run_sh_in_child(script, output);
                self.live.set(self.live.get().saturating_sub(1));
                Ok(RunOutcome::untraced(how))
            }
        }

        let heap = blaze_own::testing::heap().alloc();
        let names = &["m::t0", "m::t1", "m::t2", "m::t3"];

        // 1. `BLAZE_TEST_PROCESSES=one` opt-out caps concurrency to 1 slot even on an 8-core host.
        let mut args = crate::test_args::parse(&[], heap).expect("parse empty");
        let mode = crate::test_args::apply_env(&mut args, Some("one"), None, None).expect("BLAZE_TEST_PROCESSES=one");
        assert_eq!(mode, ProcessMode::One);
        let cfg_one = args.config(8).expect("config");
        assert_eq!(cfg_one.width, 1);
        let serial_runs = TrackedRuns { fail_row: None, started: Cell::new(0), live: Cell::new(0), peak: Cell::new(0) };
        let (status, report, skipped) = drive_with_config(&serial_runs, names, cfg_one);
        assert!(status.passed(), "BLAZE_TEST_PROCESSES=one must pass all tests: {report}");
        assert_eq!((status.passed, status.failed, skipped), (4, 0, 0));
        assert_eq!(serial_runs.started.get(), 4);
        assert_eq!(serial_runs.peak.get(), 1, "BLAZE_TEST_PROCESSES=one must never overlap > 1 process");

        // 2. `--fail-fast` with `BLAZE_TEST_PROCESSES=one` stops after row 0's SIGABRT and never starts rows 1..3.
        let mut args_ff = crate::test_args::parse(&["--fail-fast"], heap).expect("parse --fail-fast");
        crate::test_args::apply_env(&mut args_ff, Some("one"), None, None).expect("apply one");
        let cfg_ff = args_ff.config(8).expect("config ff");
        let ff_runs = TrackedRuns { fail_row: Some(0), started: Cell::new(0), live: Cell::new(0), peak: Cell::new(0) };
        let (status_ff, report_ff, skipped_ff) = drive_with_config(&ff_runs, names, cfg_ff);
        assert!(!status_ff.passed());
        assert_eq!((status_ff.passed, status_ff.failed), (0, 1), "{report_ff}");
        assert_eq!(ff_runs.started.get(), 1, "remaining queued tests must not start under --fail-fast: {report_ff}");
        assert_eq!(skipped_ff, 3, "exact skipped count under --fail-fast");
        assert!(report_ff.contains("ended by signal 6 (SIGABRT)"), "{report_ff}");
        assert!(report_ff.contains("note  3 queued tests not started (--fail-fast)"), "{report_ff}");

        // 3. Default (`--no-fail-fast`, ProcessMode::PerTest) runs all 4 tests concurrently across cores.
        let mut args_par = crate::test_args::parse(&["--no-fail-fast"], heap).expect("parse --no-fail-fast");
        let mode_par = crate::test_args::apply_env(&mut args_par, None, None, None).expect("default per-test");
        assert_eq!(mode_par, ProcessMode::PerTest);
        let cfg_par = args_par.config(4).expect("config par");
        assert_eq!(cfg_par.width, 4);
        let par_runs = TrackedRuns { fail_row: Some(0), started: Cell::new(0), live: Cell::new(0), peak: Cell::new(0) };
        let (status_par, report_par, skipped_par) = drive_with_config(&par_runs, names, cfg_par);
        assert!(!status_par.passed());
        assert_eq!((status_par.passed, status_par.failed, skipped_par), (3, 1, 0), "{report_par}");
        assert_eq!(par_runs.started.get(), 4);
        assert!(par_runs.peak.get() >= 2, "process-per-test default must schedule concurrently across slots");
    }

    #[test]
    fn list_preserves_check_errors_in_status() {
        let world = bstd::io::SimWorld::new(77, bstd::io::Limits::USUAL);
        let io = bstd::io::Io::simulated(world);
        let cx = io.cx(core::time::Duration::from_secs(5), 1 << 20).expect("cx");
        let out = io.need_out().expect("out");
        let config = LoopConfig {
            plan: Config {
                width: 1,
                deadline: Nanos(1_000_000_000),
                run_all: false,
                ignored: blaze_run::plan::Ignored::Skip,
                benches: false,
                filter: blaze_run::plan::Filter::All,
                skip: &[],
                fail_fast: blaze_run::plan::FailFast::Off,
            },
            style: blaze_run::report::Style::text(80, false),
            output: crate::test_args::OutputMode::Quiet,
            list: true,
            run: blaze_run::CheckoutKey([0x77; 32]),
            suites: 0,
        };
        let failed = match list(&cx, &[], config, 2, &out, cx.frame()) {
            Ok(status) => status,
            Err(err) => panic!("list with check errors failed: {err}"),
        };
        assert_eq!(failed.check_errors, 2);
        assert!(!failed.passed(), "list with check_errors > 0 must not pass");

        let ok = match list(&cx, &[], config, 0, &out, cx.frame()) {
            Ok(status) => status,
            Err(err) => panic!("list clean control failed: {err}"),
        };
        assert_eq!(ok.check_errors, 0);
        assert!(ok.passed(), "list with check_errors == 0 must pass");
    }
}
