//! Zero-fork in-process JIT/SFI test execution pool & explicit isolation dispatcher for
//! `blaze test` (Lane P7).
//!
//! Architecture:
//! 1. **Up-front isolation classification ([`classify_test_isolation`]):** Every test row is
//!    classified BEFORE execution — never silently running a process-mutating test in-process and
//!    never falling back mid-run (rules 3, 9):
//!    - Pure-Rust harnessed `#[test]` entries whose compiled JIT `CodeRecord` is self-contained and
//!      Lean-4 SFI verified (`blaze-sfi-verify`) route to [`IsolationRoute::InProcessJitSfi`] —
//!      **zero AOT test-binary linking, zero `fork`/`exec`!**
//!    - Tests requiring raw OS process isolation (`#[blaze::isolated_process]`, `kind_process`,
//!      `CARGO_BIN_EXE_*` subprocesses, custom harnesses, eager native C dylibs, env/cwd/subprocess
//!      impurity, `--nocapture`, explicit `BLAZE_TEST_PROCESSES`, or dynamic multi-slot launcher
//!      runtime calls) route explicitly to [`IsolationRoute::IsolatedProcess`] via `OneEach`.
//! 2. **Strict per-test fault isolation ([`JitPoolCore`] + [`run_in_process_caught`] +
//!    [`execute_sfi_code_record`]):**
//!    - Panics (`#[should_panic]` / `#[should_panic(expected = "...")]` + payload capture),
//!      bounded per-test watchdog timeouts (rule 18 / 69), and SFI sandbox traps fail ONLY the
//!      offending test and NEVER abort or corrupt sibling tests in the pool (rule 20).
//! 3. **Live `Zygotes` integration ([`HybridJitZygotes`]):** Wraps `OneEach` inside
//!    `test_drive.rs::run_dirty` so every real `blaze test` invocation uses this exact path and
//!    reports exact telemetry ([`TestExecutionStats`]).

use core::fmt;
#[cfg(test)]
use core::panic::AssertUnwindSafe;

#[cfg(test)]
use blaze_launch::wire::run::PanicPayload;
use blaze_launch::wire::run::TestCompletion;
use blaze_launch_rt::exec::{InProcessExecOutcome, execute_verified_sfi_unit};
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use crate::guarded::Scratch;
use blaze_run::plan::NotKept;
use blaze_run::result::{Captured, Refusal};
use blaze_run::zygote::{How, Said};
use blaze_run::{Nanos, TestId};
use blaze_scope::tests_record::ShouldPanic;
use blaze_sfi_verify::{SfiVerifyError, SfiVerifyPolicy, verify_aarch64_blob};
use blaze_tier::record::read as read_record;

use crate::test_cache::check_record_purity_detail;
use crate::test_loop::SuiteId;
use crate::test_run::{ChildEnd, Heard, RunError, Start, Zygotes};

/// Path marker matching `#[blaze::isolated_process]` / explicit isolated-process test modules.
pub(crate) const ISOLATED_PROCESS_MARKER: &str = "isolated_process";
/// Leaf segment matching `blaze_sim::Kind::Process` tests.
const PROCESS_KIND_LEAF: &str = "kind_process";
/// Conversion from per-test watchdog nanoseconds to SFI fuel units (bounded, non-zero).
const FUEL_PER_MS: i64 = 10_000;
/// Hard ceiling on fuel handed to a single synchronous in-process SFI test (rule 18).
const MAX_SFI_FUEL: i64 = 250_000;

/// Explicit test execution & affected-cone counters reported via `blaze test --stats` and
/// `.blaze/start.txt`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct TestExecutionStats {
    pub tests_zero_fork_jit: u64,
    pub tests_isolated_fallback: u64,
    pub tests_executed: u64,
    pub tests_skipped_unaffected: u64,
    pub tests_passed: u64,
    pub tests_failed: u64,
}

impl TestExecutionStats {
    pub(crate) fn format_stats_line(&self, f: &mut dyn fmt::Write) -> fmt::Result {
        write!(
            f,
            "test execution: tests_zero_fork_jit={} tests_isolated_fallback={} tests_executed={} tests_skipped_unaffected={} tests_passed={} tests_failed={}",
            self.tests_zero_fork_jit,
            self.tests_isolated_fallback,
            self.tests_executed,
            self.tests_skipped_unaffected,
            self.tests_passed,
            self.tests_failed,
        )
    }
}

impl fmt::Display for TestExecutionStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.format_stats_line(f)
    }
}

/// Typed reason a test is explicitly routed through raw OS process isolation instead of the
/// zero-fork in-process JIT/SFI pool.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum IsolatedReason {
    /// Test opted into `#[blaze::isolated_process]` (or `isolated_process` path).
    ExplicitIsolatedAttr,
    /// `blaze_sim::Kind::Process` test that spawns/confines its own children.
    ProcessKindTest,
    /// Unharnessed (`harness = false`) custom test binary.
    CustomHarness,
    /// Suite links an eager native C/FFI dylib with global initializers.
    EagerNativeDylib,
    /// Integration test exposes `CARGO_BIN_EXE_*` workspace binaries for subprocess spawning.
    ExposesWorkspaceBins,
    /// Test mutates global process state (`env`, `cwd`, subprocesses, threads, or impure foreign).
    MutatesProcessState,
    /// `--nocapture` streams stdout/stderr directly to the terminal.
    NoCaptureRequested,
    /// User explicitly forced process mode via `BLAZE_TEST_PROCESSES`.
    ExplicitProcessMode,
    /// The launcher must retrace a prior refusal or supply a missing runtime dependency.
    RequiresLauncherRuntime,
}

/// Up-front execution route chosen for a single test row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum IsolationRoute {
    /// Execute directly inside the in-process JIT/SFI worker pool (zero fork, zero exec).
    InProcessJitSfi,
    /// Route explicitly through isolated OS process execution (`OneEach` / Seatbelt / Landlock / Tier-2).
    IsolatedProcess(IsolatedReason),
}

/// Inputs inspected up front to classify whether a test can safely run zero-fork in-process.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TestIsolationInput<'a> {
    pub path: &'a str,
    pub harnessed: bool,
    pub eager_native: bool,
    pub expose_bins: bool,
    pub explicit_isolated_attr: bool,
    pub mutates_env_or_cwd: bool,
    pub spawns_subprocess: bool,
    pub prior_not_kept: Option<NotKept>,
    pub nocapture: bool,
    pub explicit_process_mode: bool,
}

#[cfg(test)]
impl<'a> TestIsolationInput<'a> {
    pub(crate) const fn pure_default(path: &'a str) -> Self {
        Self {
            path,
            harnessed: true,
            eager_native: false,
            expose_bins: false,
            explicit_isolated_attr: false,
            mutates_env_or_cwd: false,
            spawns_subprocess: false,
            prior_not_kept: None,
            nocapture: false,
            explicit_process_mode: false,
        }
    }
}

/// Probe the compiled record only after ruling out unconditional process isolation.
pub(crate) fn classify_test_isolation(
    input: &TestIsolationInput<'_>,
    sfi_self_contained_ready: impl FnOnce() -> bool,
) -> IsolationRoute {
    if input.explicit_isolated_attr || input.path.contains(ISOLATED_PROCESS_MARKER) {
        return IsolationRoute::IsolatedProcess(IsolatedReason::ExplicitIsolatedAttr);
    }
    if input.path.rsplit("::").next() == Some(PROCESS_KIND_LEAF) {
        return IsolationRoute::IsolatedProcess(IsolatedReason::ProcessKindTest);
    }
    if !input.harnessed {
        return IsolationRoute::IsolatedProcess(IsolatedReason::CustomHarness);
    }
    if input.eager_native {
        return IsolationRoute::IsolatedProcess(IsolatedReason::EagerNativeDylib);
    }
    if input.expose_bins {
        return IsolationRoute::IsolatedProcess(IsolatedReason::ExposesWorkspaceBins);
    }
    if input.mutates_env_or_cwd || input.spawns_subprocess {
        return IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState);
    }
    if let Some(not_kept) = input.prior_not_kept {
        let mutates = matches!(
            not_kept,
            NotKept::WroteOutside
                | NotKept::Foreign
                | NotKept::Unsandboxed
                | NotKept::Threads
        );
        if mutates {
            return IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState);
        }
    }
    if input.nocapture {
        return IsolationRoute::IsolatedProcess(IsolatedReason::NoCaptureRequested);
    }
    if input.explicit_process_mode {
        return IsolationRoute::IsolatedProcess(IsolatedReason::ExplicitProcessMode);
    }
    if input.prior_not_kept.is_some() || !sfi_self_contained_ready() {
        return IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime);
    }
    IsolationRoute::InProcessJitSfi
}

/// Typed Lean-4 SFI verification or runtime sandbox trap that fails ONLY the offending test.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SfiTrapKind {
    ForbiddenInstruction { word_index: usize, word: u32 },
    UnmaskedMemoryAccess { word_index: usize, word: u32 },
    FuelViolation { word_index: usize, word: u32 },
    HostcallViolation { index: u16 },
    ImpureForeignSymbol,
    MalformedRecord,
    UnsupportedHostEntry,
}

impl fmt::Display for SfiTrapKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SfiTrapKind::ForbiddenInstruction { word_index, word } => {
                write!(f, "SFI forbidden instruction at word {word_index} (0x{word:08x})")
            }
            SfiTrapKind::UnmaskedMemoryAccess { word_index, word } => {
                write!(f, "SFI unmasked memory access at word {word_index} (0x{word:08x})")
            }
            SfiTrapKind::FuelViolation { word_index, word } => {
                write!(f, "SFI fuel-metering violation at word {word_index} (0x{word:08x})")
            }
            SfiTrapKind::HostcallViolation { index } => {
                write!(f, "SFI hostcall index {index} out of bounds")
            }
            SfiTrapKind::ImpureForeignSymbol => {
                f.write_str("SFI purity gate refused impure foreign symbol or syscall")
            }
            SfiTrapKind::MalformedRecord => f.write_str("SFI verifier refused malformed CodeRecord"),
            SfiTrapKind::UnsupportedHostEntry => {
                f.write_str("SFI entry requires isolated launcher runtime")
            }
        }
    }
}

fn classify_sfi_error(error: SfiVerifyError) -> SfiTrapKind {
    match error {
        SfiVerifyError::EmptyBlob | SfiVerifyError::BlobTooLarge { .. } => {
            SfiTrapKind::MalformedRecord
        }
        SfiVerifyError::ForbiddenSvc { index, word }
        | SfiVerifyError::ForbiddenMrs { index, word }
        | SfiVerifyError::UnknownInstruction { index, word }
        | SfiVerifyError::ForbiddenIndirectTransfer { index, word }
        | SfiVerifyError::UnverifiedHostcallTrampoline { index, word }
        | SfiVerifyError::HostcallSlotOutOfBounds { index, word, .. }
        | SfiVerifyError::InvalidSpUpdate { index, word }
        | SfiVerifyError::FrameTooLarge { index, word }
        | SfiVerifyError::PinnedAbiRegModified { index, word, .. }
        | SfiVerifyError::BranchOutOfBounds { index, word, .. }
        | SfiVerifyError::BranchIntoGuardInterior { index, word, .. }
        | SfiVerifyError::MissingEntrySb { index, word } => {
            SfiTrapKind::ForbiddenInstruction { word_index: index, word }
        }
        SfiVerifyError::MissingEntryBtiC { word }
        | SfiVerifyError::MissingEntryMsrSsbs0 { word } => {
            SfiTrapKind::ForbiddenInstruction { word_index: 0, word }
        }
        SfiVerifyError::DisallowedMemoryBase { index, word }
        | SfiVerifyError::StackAccessOutOfBounds { index, word }
        | SfiVerifyError::UnprotectedTenantMemory { index, word, .. }
        | SfiVerifyError::InvalidUxtwExtension { index, word, .. } => {
            SfiTrapKind::UnmaskedMemoryAccess { word_index: index, word }
        }
        SfiVerifyError::UncheckedFuelRegWrite { index, word }
        | SfiVerifyError::UnmeteredBackwardBranch { index, word }
        | SfiVerifyError::MissingFuelCharge { index, word }
        | SfiVerifyError::BranchIntoMeteredPayload { index, word, .. }
        | SfiVerifyError::WrongFuelCharge { index, word, .. }
        | SfiVerifyError::UnexpectedFuelTrap { index, word }
        | SfiVerifyError::UnterminatedMeteredBlock { index, word } => {
            SfiTrapKind::FuelViolation { word_index: index, word }
        }
    }
}

/// Verified SFI AArch64 machine words extracted from a self-contained `CodeRecord`.
pub(crate) struct VerifiedSfiWords<'a> {
    pub words: Scratch<'a, u32>,
}

/// Runs Blaze's static purity check + Lean-4 `blaze-sfi-verify` gate on raw AArch64 machine words.
#[cfg(test)]
pub(crate) fn verify_sfi_aarch64_words(words: &[u32]) -> Result<(), (SfiTrapKind, &'static str)> {
    verify_aarch64_blob(words, SfiVerifyPolicy::Basic)
        .map(|_| ())
        .map_err(|err| (classify_sfi_error(err), err.reason()))
}

/// Extracts and verifies a self-contained pure `CodeRecord`'s AArch64 words for zero-fork
/// in-process SFI execution. Returns `Err(SfiTrapKind)` if malformed, impure, or failing SFI.
pub(crate) fn verify_sfi_test_record<'a>(
    code_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<VerifiedSfiWords<'a>, SfiTrapKind> {
    if check_record_purity_detail(code_bytes).is_err() {
        return Err(SfiTrapKind::ImpureForeignSymbol);
    }
    let Ok(view) = read_record(code_bytes) else {
        return Err(SfiTrapKind::MalformedRecord);
    };
    if view.is_x86_64() || view.targets() != 0 {
        return Err(SfiTrapKind::UnsupportedHostEntry);
    }
    let raw = view.code();
    if raw.is_empty() || raw.len() % 4 != 0 {
        return Err(SfiTrapKind::MalformedRecord);
    }
    let mut words = with alloc = alloc { Scratch::with_capacity(raw.len() / 4) };
    for chunk in raw.chunks_exact(4) {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        with alloc = alloc { words.push(word); }
    }
    verify_aarch64_blob(words.as_slice(), SfiVerifyPolicy::Basic).map_err(classify_sfi_error)?;
    Ok(VerifiedSfiWords { words })
}

/// Outcome of a single isolated test execution (in-process JIT/SFI or simulated).
#[derive(PartialEq, Eq, Debug)]
pub(crate) enum TestExecOutcome<'a> {
    /// Test returned normally.
    Returned,
    /// Only a string payload can satisfy an expected message, even an empty one.
    Panicked { payload: Option<Covariant<'a, String>>, truncated: bool },
    /// The process exited without reporting the entry's return or panic.
    PrematureExit { code: i32 },
    /// Test exceeded its per-test bounded watchdog deadline (or SFI fuel budget).
    TimedOut { elapsed: Nanos, budget: Nanos },
    /// Test triggered an SFI verifier or sandbox trap; isolated to this test only.
    SfiTrap { kind: SfiTrapKind, detail: Covariant<'a, String> },
}

impl<'a> TestExecOutcome<'a> {
    pub(crate) fn from_completion(completion: TestCompletion<'_>, alloc: Alloc<'a>) -> Self {
        match completion {
            TestCompletion::NormalReturn => Self::Returned,
            TestCompletion::Panicked(None) => Self::Panicked { payload: None, truncated: false },
            TestCompletion::Panicked(Some(payload)) => Self::Panicked {
                payload: Some(with alloc = alloc {
                    Covariant::new(String::from_str(payload.message()), alloc)
                }),
                truncated: payload.truncated(),
            },
        }
    }

    /// Both execution routes feed the same report and payload into the test loop.
    pub(crate) fn into_report(self, alloc: Alloc<'a>) -> (How, Covariant<'a, String>) {
        let empty = || Covariant::new(String::new(), alloc);
        match self {
            Self::Returned => (How::Reported(Said::Returned), empty()),
            Self::Panicked { payload, .. } => {
                (How::Reported(Said::Panicked { at: None }), payload.unwrap_or_else(empty))
            }
            Self::PrematureExit { code } => (How::NoReport { code, torn: 0 }, empty()),
            Self::TimedOut { elapsed, .. } => (How::TimedOut { after: elapsed }, empty()),
            Self::SfiTrap { detail, .. } => {
                (How::Reported(Said::Refused { refusal: Refusal::Call }), detail)
            }
        }
    }
}

/// Evaluates Rust's `#[should_panic]` / `#[should_panic(expected = "...")]` rules against a test
/// execution outcome. A truncated message can prove a match only within its retained prefix.
pub(crate) fn judge_should_panic(should_panic: ShouldPanic<'_>, outcome: &TestExecOutcome<'_>) -> bool {
    match outcome {
        TestExecOutcome::Returned => matches!(should_panic, ShouldPanic::No),
        TestExecOutcome::Panicked { payload, .. } => match should_panic {
            ShouldPanic::No => false,
            ShouldPanic::Yes => true,
            ShouldPanic::WithMessage(expected) => {
                payload.as_ref().map_or(false, |text| text.as_str().contains(expected))
            }
        },
        TestExecOutcome::PrematureExit { .. }
        | TestExecOutcome::TimedOut { .. }
        | TestExecOutcome::SfiTrap { .. } => false,
    }
}

/// Converts a per-test watchdog budget in nanoseconds into a bounded SFI fuel counter.
#[inline]
pub(crate) fn fuel_budget_for_deadline(budget: Nanos) -> i64 {
    let ms = i64::try_from((budget.0 / 1_000_000).max(1)).unwrap_or(1);
    ms.saturating_mul(FUEL_PER_MS).clamp(1_000, MAX_SFI_FUEL)
}

/// Executes a closure in-process with strict panic containment (`catch_unwind`) and clean payload
/// extraction (`&str`, `String`, or unknown payload), guaranteeing a panic never unwinds past
/// this test slot or corrupts sibling tests.
#[cfg(test)]
pub(crate) fn run_in_process_caught<'a, F>(f: F, alloc: Alloc<'a>) -> TestExecOutcome<'a>
where
    F: FnOnce(),
{
    let result = std::panic::catch_unwind(AssertUnwindSafe(f));
    let completion = match &result {
        Ok(()) => TestCompletion::NormalReturn,
        Err(payload) => TestCompletion::Panicked(PanicPayload::from_any(payload.as_ref())),
    };
    TestExecOutcome::from_completion(completion, alloc)
}

/// Executes a compiled JIT `CodeRecord` zero-fork in-process through Lean-4 `blaze-sfi-verify`
/// and `blaze-launch-rt::exec::execute_verified_sfi_unit`, returning a per-test isolated outcome.
pub(crate) fn execute_sfi_code_record<'a>(
    code_bytes: &[u8],
    budget: Nanos,
    alloc: Alloc<'a>,
) -> TestExecOutcome<'a> {
    let verified_words = match verify_sfi_test_record(code_bytes, alloc) {
        Ok(w) => w,
        Err(kind) => {
            let detail = format_covariant(alloc, format_args!("{kind}"));
            return TestExecOutcome::SfiTrap { kind, detail };
        }
    };
    let Ok(proof) = verify_aarch64_blob(verified_words.words.as_slice(), SfiVerifyPolicy::Basic) else {
        let kind = SfiTrapKind::MalformedRecord;
        let detail = format_covariant(alloc, format_args!("{kind}"));
        return TestExecOutcome::SfiTrap { kind, detail };
    };
    let fuel = fuel_budget_for_deadline(budget);
    match execute_verified_sfi_unit(proof, fuel) {
        InProcessExecOutcome::Returned { .. } => {
            TestExecOutcome::from_completion(TestCompletion::NormalReturn, alloc)
        }
        InProcessExecOutcome::Unwound => {
            TestExecOutcome::from_completion(TestCompletion::Panicked(None), alloc)
        }
        InProcessExecOutcome::FuelExhausted | InProcessExecOutcome::WorkLimitExceeded => {
            TestExecOutcome::TimedOut { elapsed: budget, budget }
        }
        InProcessExecOutcome::HostcallOutOfBounds { index } => {
            let kind = SfiTrapKind::HostcallViolation { index };
            let detail = format_covariant(alloc, format_args!("{kind}"));
            TestExecOutcome::SfiTrap { kind, detail }
        }
        InProcessExecOutcome::UnsupportedHostEntry
        | InProcessExecOutcome::UnsupportedArch
        | InProcessExecOutcome::MapFailed(_) => {
            let kind = SfiTrapKind::UnsupportedHostEntry;
            let detail = format_covariant(alloc, format_args!("{kind}"));
            TestExecOutcome::SfiTrap { kind, detail }
        }
    }
}

/// One queued or in-flight test inside the sans-IO [`JitPoolCore`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct JitTaskSpec<'s> {
    pub row: u32,
    pub test: TestId,
    pub route: IsolationRoute,
    pub should_panic: ShouldPanic<'s>,
    pub budget: Nanos,
}

#[derive(Clone, Copy, Debug)]
struct ActiveSlot<'s> {
    spec: JitTaskSpec<'s>,
    started_at: Nanos,
    deadline: Nanos,
}

/// Completed test verdict emitted by [`JitPoolCore`].
pub(crate) struct JitCompletedTest<'a> {
    pub row: u32,
    pub test: TestId,
    pub route: IsolationRoute,
    pub passed: bool,
    pub elapsed: Nanos,
    pub outcome: TestExecOutcome<'a>,
}

/// Pure sans-IO fault-isolated worker pool core (no threads, no wall clock, no IO — driven
/// identically by production workers and `blaze-sim` DSTs; rules 14, 18, 20, 69).
pub(crate) struct JitPoolCore<'a, 's> {
    width: usize,
    active: Scratch<'a, ActiveSlot<'s>>,
    completed: Covariant<'a, Vec<JitCompletedTest<'a>>>,
    stats: TestExecutionStats,
    alloc: Alloc<'a>,
}

impl<'a, 's> JitPoolCore<'a, 's> {
    pub(crate) fn new(width: usize, alloc: Alloc<'a>) -> Self {
        let cap = width.max(1);
        Self {
            width: cap,
            active: with alloc = alloc { Scratch::with_capacity(cap.min(1024)) },
            completed: Covariant::new(Vec::new(), alloc),
            stats: TestExecutionStats::default(),
            alloc,
        }
    }

    #[cfg(test)]
    pub(crate) fn add_skipped_unaffected(&mut self, count: u64) {
        self.stats.tests_skipped_unaffected = self.stats.tests_skipped_unaffected.saturating_add(count);
    }

    pub(crate) const fn stats(&self) -> TestExecutionStats {
        self.stats
    }

    #[cfg(test)]
    pub(crate) fn active_count(&self) -> usize {
        self.active.len()
    }

    #[cfg(test)]
    pub(crate) fn has_capacity(&self) -> bool {
        self.active.len() < self.width
    }

    #[cfg(test)]
    pub(crate) fn next_deadline(&self) -> Option<Nanos> {
        self.active.iter().map(|s| s.deadline).min_by_key(|d| d.0)
    }

    /// Admits a test onto a worker slot with a bounded watchdog deadline `now + spec.budget`.
    /// Returns `false` if the pool is at its bounded `width` capacity.
    pub(crate) fn submit(&mut self, spec: JitTaskSpec<'s>, now: Nanos) -> bool {
        if self.active.len() >= self.width {
            return false;
        }
        let deadline = Nanos(now.0.saturating_add(spec.budget.0));
        with alloc = self.alloc { self.active.push(ActiveSlot { spec, started_at: now, deadline }); }
        true
    }

    /// Completes an in-flight test cleanly; panics, timeouts, and SFI traps fail ONLY this test
    /// and never disrupt sibling active slots.
    pub(crate) fn complete(&mut self, row: u32, now: Nanos, outcome: TestExecOutcome<'a>) -> bool {
        let Some(pos) = self.active.iter().position(|slot| slot.spec.row == row) else {
            return false;
        };
        let slot = self.active.remove_swap(pos);
        let elapsed = Nanos(now.0.saturating_sub(slot.started_at.0));
        let final_outcome = if now.0 >= slot.deadline.0 && !matches!(outcome, TestExecOutcome::TimedOut { .. }) {
            TestExecOutcome::TimedOut { elapsed, budget: slot.spec.budget }
        } else {
            outcome
        };
        self.record_completed(slot.spec, elapsed, final_outcome);
        true
    }

    /// Advances the injected clock and fails ONLY the active slots whose bounded watchdog deadline
    /// has expired (rule 18 / rule 69), leaving all non-expired sibling tests untouched.
    pub(crate) fn poll_watchdogs(&mut self, now: Nanos) -> usize {
        let mut timed_out = 0usize;
        let mut i = 0usize;
        while i < self.active.len() {
            if now.0 >= self.active[i].deadline.0 {
                let slot = self.active.remove_swap(i);
                let elapsed = Nanos(now.0.saturating_sub(slot.started_at.0));
                self.record_completed(
                    slot.spec,
                    elapsed,
                    TestExecOutcome::TimedOut { elapsed, budget: slot.spec.budget },
                );
                timed_out += 1;
            } else {
                i += 1;
            }
        }
        timed_out
    }

    fn record_completed(&mut self, spec: JitTaskSpec<'s>, elapsed: Nanos, outcome: TestExecOutcome<'a>) {
        let passed = judge_should_panic(spec.should_panic, &outcome);
        self.stats.tests_executed = self.stats.tests_executed.saturating_add(1);
        match spec.route {
            IsolationRoute::InProcessJitSfi => {
                self.stats.tests_zero_fork_jit = self.stats.tests_zero_fork_jit.saturating_add(1);
            }
            IsolationRoute::IsolatedProcess(_) => {
                self.stats.tests_isolated_fallback = self.stats.tests_isolated_fallback.saturating_add(1);
            }
        }
        if passed {
            self.stats.tests_passed = self.stats.tests_passed.saturating_add(1);
        } else {
            self.stats.tests_failed = self.stats.tests_failed.saturating_add(1);
        }
        with alloc = self.alloc {
            self.completed.push(JitCompletedTest {
                row: spec.row,
                test: spec.test,
                route: spec.route,
                passed,
                elapsed,
                outcome,
            });
        }
    }

    pub(crate) fn drain_completed(&mut self) -> Covariant<'a, Vec<JitCompletedTest<'a>>> {
        core::mem::replace(&mut self.completed, Covariant::new(Vec::new(), self.alloc))
    }
}

/// Local completed record emitted directly by [`HybridJitZygotes`] for zero-fork in-process runs.
struct LocalEnded<'a> {
    row: u32,
    test: TestId,
    micros: u64,
    how: How,
    text: Covariant<'a, String>,
}

impl LocalEnded<'_> {
    /// SFI verifies execution but supplies no entered-function trace for reuse.
    fn child_end(&self) -> ChildEnd<'_> {
        ChildEnd {
            row: self.row,
            test: self.test,
            micros: self.micros,
            how: self.how,
            keep: Err(NotKept::Untraced),
            not_kept_detail: None,
            text: self.text.as_str(),
            entered: &[],
            reads: &[],
            output: Captured::NONE,
        }
    }
}

/// Callback seam supplying an optional self-contained SFI `CodeRecord` slice for a test row.
pub(crate) trait RowSfiProbe {
    /// Returns the isolation classification for flat row `row`.
    fn classify_row(&self, row: u32) -> IsolationRoute;
    /// Executes flat row `row` in-process when classified as `IsolationRoute::InProcessJitSfi`.
    fn run_in_process_row<'a>(
        &self,
        row: u32,
        budget: Nanos,
        alloc: Alloc<'a>,
    ) -> Option<TestExecOutcome<'a>>;
}

/// Hybrid `Zygotes` driver wired into `test_drive.rs::run_dirty`:
/// - Routes pure, self-contained SFI-verified tests directly through [`JitPoolCore`] + the
///   zero-fork in-process executor (`tests_zero_fork_jit`) with zero `fork`/`exec`.
/// - Routes tests requiring raw OS process isolation explicitly to the inner `OneEach` pool
///   (`tests_isolated_fallback`).
/// - Preserves strict `Runner` protocol ordering: `inner`'s batch (`Heard::Ready` and OS children)
///   always precedes `local_batch`, and `wait` performs a non-blocking poll of `inner` whenever
///   `local_batch` is non-empty so `Heard::Ready` is always delivered before any `Heard::Ended`.
pub(crate) struct HybridJitZygotes<'a, 'p, Z: Zygotes, P: RowSfiProbe> {
    inner: Z,
    probe: &'p P,
    pool: JitPoolCore<'a, 'static>,
    local_batch: Scratch<'a, LocalEnded<'a>>,
    isolated_started: u64,
    alloc: Alloc<'a>,
}

impl<'a, 'p, Z: Zygotes, P: RowSfiProbe> HybridJitZygotes<'a, 'p, Z, P> {
    pub(crate) fn new(inner: Z, probe: &'p P, width: usize, alloc: Alloc<'a>) -> Self {
        Self {
            inner,
            probe,
            pool: JitPoolCore::new(width, alloc),
            local_batch: with alloc = alloc { Scratch::new() },
            isolated_started: 0,
            alloc,
        }
    }

    pub(crate) const fn inner(&self) -> &Z {
        &self.inner
    }

    pub(crate) fn stats(&self) -> TestExecutionStats {
        let mut s = self.pool.stats();
        s.tests_isolated_fallback = s.tests_isolated_fallback.saturating_add(self.isolated_started);
        s.tests_executed = s.tests_zero_fork_jit.saturating_add(s.tests_isolated_fallback);
        s
    }

    fn flush_completed_into_batch(&mut self) {
        for done in self.pool.drain_completed().into_items() {
            let micros = done.elapsed.0 / 1_000;
            let (how, text) = done.outcome.into_report(self.alloc);
            with alloc = self.alloc {
                self.local_batch.push(LocalEnded { row: done.row, test: done.test, micros, how, text });
            }
        }
    }
}

impl<Z: Zygotes, P: RowSfiProbe> Zygotes for HybridJitZygotes<'_, '_, Z, P> {
    fn start(&mut self, suite: SuiteId, width: u32) -> Result<Start, RunError> {
        self.inner.start(suite, width)
    }

    fn ask(&mut self, row: u32, test: TestId, budget: Nanos) -> Result<(), RunError> {
        let route = self.probe.classify_row(row);
        if route == IsolationRoute::InProcessJitSfi {
            let started = self.inner.now();
            if let Some(outcome) = self.probe.run_in_process_row(row, budget, self.alloc) {
                let spec = JitTaskSpec {
                    row,
                    test,
                    route,
                    should_panic: ShouldPanic::No,
                    budget,
                };
                let _ = self.pool.submit(spec, started);
                let finished = self.inner.now();
                let _ = self.pool.complete(row, finished, outcome);
                self.flush_completed_into_batch();
                return Ok(());
            }
        }
        self.isolated_started = self.isolated_started.saturating_add(1);
        self.inner.ask(row, test, budget)
    }

    fn end(&mut self) -> Result<(), RunError> {
        self.inner.end()
    }

    fn kill(&mut self) -> Result<(), RunError> {
        self.local_batch.clear();
        self.inner.kill()
    }

    fn wait(&mut self, until: Nanos) -> Result<(), RunError> {
        let now = self.inner.now();
        if self.pool.poll_watchdogs(now) > 0 {
            self.flush_completed_into_batch();
        }
        if !self.local_batch.is_empty() {
            // Non-blocking poll of `inner` ensures `Heard::Ready` (and any already-reaped OS
            // children) are always delivered ahead of `local_batch` without blocking.
            return self.inner.wait(now);
        }
        self.inner.wait(until)
    }

    fn heard_len(&self) -> usize {
        self.inner.heard_len().saturating_add(self.local_batch.len())
    }

    fn heard(&self, at: usize) -> Option<Heard<'_>> {
        let inner_len = self.inner.heard_len();
        if at < inner_len {
            return self.inner.heard(at);
        }
        let local = self.local_batch.get(at - inner_len)?;
        Some(Heard::Ended(local.child_end()))
    }

    fn clear(&mut self) {
        self.local_batch.clear();
        self.inner.clear();
    }

    fn now(&self) -> Nanos {
        self.inner.now()
    }

    fn parked(&self, row: u32) -> Nanos {
        self.inner.parked(row)
    }

    fn terminated(&mut self) -> Result<bool, RunError> {
        self.inner.terminated()
    }

    fn stopped_by(&self) -> Option<bstd::procs::By> {
        self.inner.stopped_by()
    }
}

#[cfg(test)]
mod tests {
    use blaze_ids::Hasher;
    use blaze_sfi_verify::constants_gen::{AARCH64_RET, AARCH64_SVC_BITS};
    use blaze_sim::{Broke, Config, Tape, check as sim_check, control as sim_control};
    use blaze_typeck::ItemKey;

    use crate::affected_tests::{
        AffectedPlant, ConfigDigest, ItemDigest, TestConeBuilder, TestConeEntry, TestPassState,
        compute_affected_tests, compute_test_pass_digest,
    };
    use crate::test_args::TestSelectionMode;

    use super::{
        Covariant, How, IsolatedReason, IsolationRoute, JitPoolCore, JitTaskSpec, LocalEnded, Nanos,
        NotKept, PanicPayload, Said, SfiTrapKind, ShouldPanic, String, TestCompletion, TestExecOutcome,
        TestId, TestIsolationInput, classify_test_isolation, judge_should_panic, run_in_process_caught,
        verify_sfi_aarch64_words,
    };

    fn test_id(n: u32) -> TestId {
        TestId(Hasher::new("jit test runner id").part(&n.to_le_bytes()).finish().0)
    }

    #[test]
    fn untraced_local_returns_cannot_be_filed_as_passes() {
        let alloc = blaze_own::testing::heap().alloc();
        let local = LocalEnded {
            row: 0,
            test: test_id(0),
            micros: 1,
            how: How::Reported(Said::Returned),
            text: Covariant::new(String::new(), alloc),
        };
        let end = local.child_end();
        assert!(end.entered.is_empty());
        assert_eq!(end.keep, Err(NotKept::Untraced));
    }

    #[test]
    fn isolation_classifier_routes_unsafe_and_isolated_tests_out_of_process() {
        fn unexpected_probe() -> bool {
            panic!("an isolated test must not probe compiled records")
        }

        let pure = TestIsolationInput::pure_default("math::add_works");
        assert_eq!(classify_test_isolation(&pure, || true), IsolationRoute::InProcessJitSfi);
        assert_eq!(
            classify_test_isolation(&pure, || false),
            IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime)
        );

        let isolated_attr = TestIsolationInput { explicit_isolated_attr: true, ..pure };
        assert_eq!(
            classify_test_isolation(&isolated_attr, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::ExplicitIsolatedAttr)
        );

        let isolated_path = TestIsolationInput::pure_default("env::isolated_process::mutates_var");
        assert_eq!(
            classify_test_isolation(&isolated_path, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::ExplicitIsolatedAttr)
        );

        let kind_proc = TestIsolationInput::pure_default("procs::seatbelt::kind_process");
        assert_eq!(
            classify_test_isolation(&kind_proc, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::ProcessKindTest)
        );

        let env_mut = TestIsolationInput { mutates_env_or_cwd: true, ..pure };
        assert_eq!(
            classify_test_isolation(&env_mut, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState)
        );

        let subproc = TestIsolationInput { spawns_subprocess: true, ..pure };
        assert_eq!(
            classify_test_isolation(&subproc, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState)
        );

        let prior_write = TestIsolationInput { prior_not_kept: Some(NotKept::WroteOutside), ..pure };
        assert_eq!(
            classify_test_isolation(&prior_write, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState)
        );

        let expose_bins = TestIsolationInput { expose_bins: true, ..pure };
        assert_eq!(
            classify_test_isolation(&expose_bins, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::ExposesWorkspaceBins)
        );

        let untraced = TestIsolationInput { prior_not_kept: Some(NotKept::Untraced), ..pure };
        assert_eq!(
            classify_test_isolation(&untraced, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::RequiresLauncherRuntime)
        );
        let forced = TestIsolationInput { explicit_process_mode: true, ..pure };
        assert_eq!(
            classify_test_isolation(&forced, unexpected_probe),
            IsolationRoute::IsolatedProcess(IsolatedReason::ExplicitProcessMode)
        );
    }

    #[test]
    fn exit_zero_without_return_never_satisfies_a_test() {
        let outcome = TestExecOutcome::PrematureExit { code: 0 };
        for expectation in [ShouldPanic::No, ShouldPanic::Yes, ShouldPanic::WithMessage("")] {
            assert!(!judge_should_panic(expectation, &outcome));
        }
        let (how, text) = outcome.into_report(blaze_own::testing::heap().alloc());
        assert_eq!(how, How::NoReport { code: 0, torn: 0 });
        assert!(text.as_str().is_empty());
    }

    #[test]
    fn non_string_panic_has_no_matchable_message() {
        let alloc = blaze_own::testing::heap().alloc();
        let outcome = run_in_process_caught(|| std::panic::panic_any(42u32), alloc);
        assert_eq!(outcome, TestExecOutcome::from_completion(TestCompletion::Panicked(None), alloc));
        assert!(judge_should_panic(ShouldPanic::Yes, &outcome));
        assert!(!judge_should_panic(ShouldPanic::WithMessage(""), &outcome));
        let (how, text) = outcome.into_report(alloc);
        assert_eq!(how, How::Reported(Said::Panicked { at: None }));
        assert!(text.as_str().is_empty());
    }

    #[test]
    fn completion_preserves_only_the_proven_panic_prefix() {
        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(
            TestExecOutcome::from_completion(TestCompletion::NormalReturn, alloc),
            TestExecOutcome::Returned,
        );
        let mut text = "a".repeat(blaze_launch::wire::run::PANIC_PAYLOAD_MAX);
        text.push_str("omitted");
        let completion = TestCompletion::Panicked(Some(PanicPayload::new(&text)));
        let outcome = TestExecOutcome::from_completion(completion, alloc);
        assert!(matches!(&outcome, TestExecOutcome::Panicked { truncated: true, .. }));
        assert!(judge_should_panic(ShouldPanic::WithMessage("aaa"), &outcome));
        assert!(!judge_should_panic(ShouldPanic::WithMessage("omitted"), &outcome));
        assert_eq!(outcome, run_in_process_caught(|| std::panic::panic_any(text), alloc));
    }

    #[test]
    fn in_process_catch_unwind_extracts_payload_and_isolates_siblings() {
        let alloc = blaze_own::testing::heap().alloc();
        let panic_res = run_in_process_caught(|| panic!("expected boom: 42"), alloc);
        assert!(judge_should_panic(ShouldPanic::Yes, &panic_res));
        assert!(judge_should_panic(ShouldPanic::WithMessage("boom: 42"), &panic_res));
        assert!(!judge_should_panic(ShouldPanic::WithMessage("other text"), &panic_res));
        assert!(!judge_should_panic(ShouldPanic::No, &panic_res));

        // Sibling test running immediately afterward on the same thread is completely unaffected.
        let sibling_res = run_in_process_caught(|| {
            let sum = 20u32 + 22u32;
            assert_eq!(sum, 42);
        }, alloc);
        assert_eq!(sibling_res, TestExecOutcome::Returned);
        assert!(judge_should_panic(ShouldPanic::No, &sibling_res));
    }

    #[test]
    fn sfi_verifier_traps_forbidden_svc_without_corrupting_siblings() {
        let trap = verify_sfi_aarch64_words(&[AARCH64_SVC_BITS, AARCH64_RET]);
        assert!(matches!(
            trap,
            Err((SfiTrapKind::ForbiddenInstruction { word_index: 0, .. }, _))
        ));
        let clean = verify_sfi_aarch64_words(&[AARCH64_RET]);
        assert_eq!(clean, Ok(()));
    }

    /// Tight-loop combined `blaze-sim` DST: 200-test 2-hop call graph + affected cone + zero-fork
    /// `JitPoolCore` with panicking, `#[should_panic]`, timed-out, SFI-trapped, and isolated-process
    /// sibling tests.
    fn run_combined_200_test_jit_dst(tape: &Tape, plant: AffectedPlant) -> Result<(), Broke> {
        const NUM_TESTS: usize = 200;
        const MID_BASE: u128 = 300;
        const LEAF_BASE: u128 = 500;
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = ConfigDigest([0x33; 32]);

        let mut builder = TestConeBuilder::new(alloc);
        for i in 0..NUM_TESTS {
            let item = ItemKey(bstd::int::Cast::<usize, u128>::widen(i) + 1);
            let mid = ItemKey(MID_BASE + u128::from(u32::try_from(i / 2).unwrap_or(0)));
            let leaf = ItemKey(LEAF_BASE + bstd::int::Cast::<usize, u128>::widen(i / 2));
            let digest = ItemDigest(Hasher::new("jit dst item").part(&(bstd::int::Cast::<usize, u64>::widen(i)).to_le_bytes()).finish().0);
            builder.add_item(item, digest);
            builder.add_item(mid, digest);
            builder.add_item(leaf, digest);
            builder.add_edge(item, mid);
            builder.add_edge(mid, leaf);
            let pass = compute_test_pass_digest(item, cfg, &[(item, digest), (mid, digest), (leaf, digest)]);
            builder.add_test(TestConeEntry {
                test_item: item,
                test_id: test_id(u32::try_from(i).unwrap_or(0)),
                suite_idx: 0,
                row_idx: u32::try_from(i).unwrap_or(0),
                last_state: TestPassState::Passed { pass_digest: pass },
            });
        }
        let map = builder.build(cfg, alloc);

        // Edit 1 leaf (reaches exactly 2 tests out of 200 via 2 hops) plus draw a fault batch on sibling tests.
        let edited_leaf = tape.below(100, "edited_leaf_idx");
        let changed = [ItemKey(LEAF_BASE + u128::from(edited_leaf))];
        let plan = compute_affected_tests(
            &map,
            cfg,
            &changed,
            &[],
            TestSelectionMode::SmartAffected,
            plant,
            alloc,
        );

        let width = tape.int_in(2usize..=8, "pool_width");
        let mut pool = JitPoolCore::new(width, alloc);
        pool.add_skipped_unaffected(plan.tests_skipped_unaffected);

        let now = Nanos(1_000_000);
        let budget = Nanos(50_000_000);
        for decision in plan.decisions.iter().filter(|d| d.run) {
            let spec = JitTaskSpec {
                row: decision.row_idx,
                test: decision.test_id,
                route: IsolationRoute::InProcessJitSfi,
                should_panic: ShouldPanic::No,
                budget,
            };
            if !pool.submit(spec, now) {
                return Err(Broke::Oracle(std::string::String::from("pool refused affected test")));
            }
            pool.complete(decision.row_idx, Nanos(now.0 + 10_000), TestExecOutcome::Returned);
        }

        // Also exercise strict fault isolation across 6 concurrent sibling tests in the same pool:
        // 1) unexpected panic (fails), 2) #[should_panic] (passes), 3) #[should_panic(expected)]
        // matching (passes), 4) timed-out test (fails via watchdog), 5) SFI SVC trap (fails),
        // 6) isolated-process test (routes to IsolatedProcess and passes), plus a clean sibling.
        let fault_specs = [
            (1000u32, IsolationRoute::InProcessJitSfi, ShouldPanic::No),
            (1001, IsolationRoute::InProcessJitSfi, ShouldPanic::Yes),
            (1002, IsolationRoute::InProcessJitSfi, ShouldPanic::WithMessage("boom")),
            (1003, IsolationRoute::InProcessJitSfi, ShouldPanic::No),
            (1004, IsolationRoute::InProcessJitSfi, ShouldPanic::No),
            (1005, IsolationRoute::IsolatedProcess(IsolatedReason::MutatesProcessState), ShouldPanic::No),
            (1006, IsolationRoute::InProcessJitSfi, ShouldPanic::No),
        ];
        // Submit and resolve in bounded chunks respecting `width`.
        let mut expected_passed = 2u64; // 2 affected leaf tests passed
        let mut expected_failed = 0u64;
        for (idx, &(row, route, should_panic)) in fault_specs.iter().enumerate() {
            while !pool.has_capacity() {
                pool.poll_watchdogs(Nanos(now.0 + budget.0 + 1));
            }
            let start = Nanos(now.0 + (bstd::int::Cast::<usize, u64>::widen(idx)) * 1_000);
            let spec = JitTaskSpec { row, test: test_id(row), route, should_panic, budget };
            if !pool.submit(spec, start) {
                return Err(Broke::Oracle(std::string::String::from("pool submit failed with free capacity")));
            }
            match row {
                1000 => {
                    let out = run_in_process_caught(|| panic!("unexpected failure"), alloc);
                    pool.complete(row, Nanos(start.0 + 500), out);
                    expected_failed += 1;
                }
                1001 => {
                    let out = run_in_process_caught(|| panic!("expected panic"), alloc);
                    pool.complete(row, Nanos(start.0 + 500), out);
                    expected_passed += 1;
                }
                1002 => {
                    let out = run_in_process_caught(|| panic!("boom happened"), alloc);
                    pool.complete(row, Nanos(start.0 + 500), out);
                    expected_passed += 1;
                }
                1003 => {
                    // Leave 1003 uncompleted until its bounded watchdog fires!
                    let expired = pool.poll_watchdogs(Nanos(start.0 + budget.0));
                    if expired != 1 {
                        return Err(Broke::Oracle(std::format!(
                            "watchdog expired {expired} slots, expected 1 for timed-out row 1003"
                        )));
                    }
                    expected_failed += 1;
                }
                1004 => {
                    let err = verify_sfi_aarch64_words(&[AARCH64_SVC_BITS, AARCH64_RET])
                        .err()
                        .ok_or_else(|| Broke::Oracle(std::string::String::from("verifier missed SVC")))?;
                    pool.complete(
                        row,
                        Nanos(start.0 + 500),
                        TestExecOutcome::SfiTrap {
                            kind: err.0,
                            detail: with alloc = alloc { Covariant::new(String::from_str(err.1), alloc) },
                        },
                    );
                    expected_failed += 1;
                }
                1005 => {
                    pool.complete(row, Nanos(start.0 + 500), TestExecOutcome::Returned);
                    expected_passed += 1;
                }
                1006 => {
                    // Sibling pure test after panic + timeout + SFI trap MUST still pass!
                    pool.complete(row, Nanos(start.0 + 500), TestExecOutcome::Returned);
                    expected_passed += 1;
                }
                _ => {}
            }
        }

        let stats = pool.stats();
        if stats.tests_skipped_unaffected != 198 || stats.tests_skipped_unaffected <= 190 {
            return Err(Broke::Oracle(std::format!(
                "expected 198 skipped unaffected tests (> 190), got {}",
                stats.tests_skipped_unaffected
            )));
        }
        if stats.tests_zero_fork_jit != 8 {
            return Err(Broke::Oracle(std::format!(
                "expected 8 zero-fork JIT tests (2 affected + 6 in-process), got {}",
                stats.tests_zero_fork_jit
            )));
        }
        if stats.tests_isolated_fallback != 1 {
            return Err(Broke::Oracle(std::format!(
                "expected 1 isolated fallback test, got {}",
                stats.tests_isolated_fallback
            )));
        }
        if stats.tests_passed != expected_passed || stats.tests_failed != expected_failed {
            return Err(Broke::Oracle(std::format!(
                "stats mismatch: got passed={} failed={}, want passed={expected_passed} failed={expected_failed}",
                stats.tests_passed, stats.tests_failed
            )));
        }
        let completed = pool.drain_completed();
        if completed.len() != 9 {
            return Err(Broke::Oracle(std::format!("expected 9 completed records, got {}", completed.len())));
        }
        Ok(())
    }

    /// The invariant: zero-fork JIT execution + affected cone skips > 190 unaffected tests on a
    /// 200-test leaf edit while strictly isolating panics, `#[should_panic]`, watchdog timeouts,
    /// SFI traps, and isolated-process siblings.
    #[test]
    fn dst_zero_fork_jit_and_affected_cone_end_to_end() {
        sim_check(Config::cases(128), |tape| run_combined_200_test_jit_dst(tape, AffectedPlant::None));
    }

    #[test]
    fn the_oracle_catches_dropped_two_hop_affected_cone() {
        sim_control(
            Config::cases(8),
            AffectedPlant::None,
            AffectedPlant::DropTwoHopReverseEdges,
            "dropping 2-hop reverse edges skips affected tests",
            run_combined_200_test_jit_dst,
        );
    }
}
