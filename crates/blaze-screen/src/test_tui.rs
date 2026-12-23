//! Live full-screen and inline Test TUI core for `blaze test` (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero allocations).
//!
//! Matches `blaze check`'s `CRATES & FRONTIER | WORKERS` split-pane aesthetic while adding
//! `cargo nextest`-grade test visibility:
//! - **Header bar:** progress bar, emerald `passed`, red `failed`, dim teal `reused`, amber
//!   `running`, `not cached` count, and live elapsed time.
//! - **Left pane (`SUITES (N)`):** each test suite/binary with its own compact progress bar
//!   (`█████░░░ 42/85`), status badge (`running` / `compiling` / `loading` / `pass` / `FAIL`),
//!   and elapsed time.
//! - **Right pane (`EXECUTING (K/W)`):** every currently executing test with live per-test
//!   elapsed duration (highlighting slow tests `>= 5.0s` in amber and `>= 15.0s` in bold red
//!   so hangs jump off the screen) plus a live `[jit]` / `[cache]` row while resolving code
//!   (`loading cached` when `made == 0 && found > 0`, `compiling` only when `made > 0`).
//! - **Live Failures Preview:** compact failed test names shown in the bottom strip the moment
//!   any test fails mid-run, with full failure details preserved in scrollback on exit.
//! - **Zero-flash `< 150 ms` grace window (`RUN_QUIET_MS`):** tiny or fully cached runs emit
//!   zero TUI escape sequences.
//! - **Strict terminal hygiene:** balanced DEC synchronized updates (`\x1b[?2026h`..`\x1b[?2026l`),
//!   autowrap off/on (`\x1b[?7l`..`\x1b[?7h`), EL-only (`\x1b[K` / `\x1b[2K`, zero `\x1b[2J`),
//!   exact `blaze_unicode` width clamping (`<= cols - 1`), and OSC 9;4 native terminal progress
//!   via [`crate::osc_progress::write_osc_progress`].

use core::cmp::Reverse;
use core::fmt;
use core::fmt::Write as _;

use blaze_report::{palette::Token, terminal::Terminal};

use crate::caps::Caps;
use crate::core_meter::{CoreUtilization, write_core_meter};
use crate::dashboard::{
    FixedStr, RowWriter, bar_eighths, format_timer, push_row, render_rule, sorted_indices, write_progress_bar,
};
use crate::encode::{alt_frame, columns as str_cols, encode_erase_lines, painted as write_styled};
use crate::osc_progress::{OscProgress, write_osc_progress};
use crate::run_line::{LineBuf, RUN_EVERY_MS, RUN_QUIET_MS};

/// Maximum test suites tracked in [`TestTuiSnapshot`] (Rule 18 bound).
pub const MAX_SUITES: usize = 32;
/// Maximum simultaneously executing test slots tracked in [`TestTuiSnapshot`] (Rule 18 bound).
pub const MAX_RUNNING_TESTS: usize = 64;
/// Maximum failed test previews kept in the live bottom strip (Rule 18 bound).
pub const MAX_FAILED_PREVIEW: usize = 16;
/// Maximum recent completed test rows kept for the live `RECENT` strip (Rule 18 bound).
pub const MAX_RECENT_COMPLETED: usize = 8;
/// Maximum UTF-8 bytes for a suite / binary name (e.g. `ripgrep/bin/rg`).
pub const SUITE_NAME_BYTES: usize = 64;
/// Maximum UTF-8 bytes for a test path (e.g. `flags::defs::test_word_regexp`).
pub const TEST_NAME_BYTES: usize = 128;
/// Maximum UTF-8 bytes for a compact failure reason preview.
pub const FAIL_REASON_BYTES: usize = 96;
/// Elapsed duration (ms) above which an executing test highlights in amber (`> 5s`).
pub const SLOW_TEST_WARN_MS: u64 = 5_000;
/// Elapsed duration (ms) above which an executing test highlights in bold red (`>= 15s`).
pub const SLOW_TEST_ALERT_MS: u64 = 15_000;

const MIN_COLS: u16 = 10;

/// Lifecycle state of one test suite / binary in the `SUITES` pane.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum SuiteState {
    #[default]
    Pending,
    /// Loading cached JIT code records (`made == 0 && found > 0`).
    LoadingCached,
    /// JIT-compiling new code records (`made > 0`).
    Compiling,
    /// Actively executing tests.
    Running,
    /// All tests in this suite passed or hit cache.
    Pass,
    /// At least one test in this suite failed or could not run.
    Fail,
}

impl SuiteState {
    /// Short badge label for the suite row.
    pub const fn badge(self) -> &'static str {
        match self {
            SuiteState::Pending => "wait",
            SuiteState::LoadingCached => "loading",
            SuiteState::Compiling => "compiling",
            SuiteState::Running => "running",
            SuiteState::Pass => "pass",
            SuiteState::Fail => "FAIL",
        }
    }

    /// Single-column status glyph.
    pub const fn glyph(self, unicode: bool) -> &'static str {
        match (self, unicode) {
            (SuiteState::Pending, true) => "◦",
            (SuiteState::LoadingCached, true) => "◎",
            (SuiteState::Compiling, true) => "⚙",
            (SuiteState::Running, true) => "▶",
            (SuiteState::Pass, true) => "✓",
            (SuiteState::Fail, true) => "✗",
            (SuiteState::Pending, false) => ".",
            (SuiteState::LoadingCached, false) => "~",
            (SuiteState::Compiling, false) => "*",
            (SuiteState::Running, false) => ">",
            (SuiteState::Pass, false) => "+",
            (SuiteState::Fail, false) => "!",
        }
    }

    /// Semantic palette token.
    pub const fn token(self) -> Token {
        match self {
            SuiteState::Pending => Token::Dim,
            SuiteState::LoadingCached => Token::Path,
            SuiteState::Compiling => Token::Warning,
            SuiteState::Running => Token::Running,
            SuiteState::Pass => Token::Success,
            SuiteState::Fail => Token::Failure,
        }
    }

    /// Deterministic sort priority: failures and active work first, completed passes last.
    const fn sort_rank(self) -> u8 {
        match self {
            SuiteState::Fail => 0,
            SuiteState::Running => 1,
            SuiteState::Compiling => 2,
            SuiteState::LoadingCached => 3,
            SuiteState::Pending => 4,
            SuiteState::Pass => 5,
        }
    }
}

/// Progress and status of one test suite / binary in the `SUITES` pane.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SuiteRow {
    pub name: FixedStr<SUITE_NAME_BYTES>,
    pub total: u32,
    pub passed: u32,
    pub failed: u32,
    pub reused: u32,
    pub not_run: u32,
    pub ignored: u32,
    pub running: u16,
    pub state: SuiteState,
    pub elapsed_ms: u64,
    pub started_at_ms: Option<u64>,
}

impl SuiteRow {
    pub const EMPTY: Self = Self {
        name: FixedStr::EMPTY,
        total: 0,
        passed: 0,
        failed: 0,
        reused: 0,
        not_run: 0,
        ignored: 0,
        running: 0,
        state: SuiteState::Pending,
        elapsed_ms: 0,
        started_at_ms: None,
    };

    pub fn new(name: &str, total: u32) -> Self {
        Self { name: FixedStr::new(name), total, ..Self::EMPTY }
    }

    /// Completed tests in this suite (passed + failed + reused + not_run + ignored).
    pub const fn done(&self) -> u32 {
        self.passed
            .saturating_add(self.failed)
            .saturating_add(self.reused)
            .saturating_add(self.not_run)
            .saturating_add(self.ignored)
    }

    /// Recomputes `self.state` from counts.
    pub fn refresh_state(&mut self, jit_made: u32, jit_found: u32) {
        if self.failed > 0 || self.not_run > 0 {
            self.state = SuiteState::Fail;
        } else if self.running > 0 {
            self.state = SuiteState::Running;
        } else if self.total > 0 && self.done() >= self.total {
            self.state = SuiteState::Pass;
        } else if jit_made > 0 {
            self.state = SuiteState::Compiling;
        } else if jit_found > 0 {
            self.state = SuiteState::LoadingCached;
        } else {
            self.state = SuiteState::Pending;
        }
    }
}

/// Kind of live executing row in the `EXECUTING` pane.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum RunningSlotKind {
    /// A test process currently executing.
    #[default]
    Test,
    /// JIT code resolution / compilation for a suite or helper binary.
    Jit { made: u32, found: u32 },
}

/// One live row in the `EXECUTING` pane.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RunningTestSlot {
    pub kind: RunningSlotKind,
    pub suite_idx: u8,
    pub suite: FixedStr<SUITE_NAME_BYTES>,
    pub name: FixedStr<TEST_NAME_BYTES>,
    /// Elapsed time (ms) at snapshot recording; `TestTuiFrame::drift_ms` is added on redraw.
    pub elapsed_ms: u64,
    pub started_at_ms: u64,
}

impl RunningTestSlot {
    pub const EMPTY: Self = Self {
        kind: RunningSlotKind::Test,
        suite_idx: 0,
        suite: FixedStr::EMPTY,
        name: FixedStr::EMPTY,
        elapsed_ms: 0,
        started_at_ms: 0,
    };

    pub fn test(suite_idx: u8, suite: &str, name: &str, elapsed_ms: u64, started_at_ms: u64) -> Self {
        Self {
            kind: RunningSlotKind::Test,
            suite_idx,
            suite: FixedStr::new(suite),
            name: FixedStr::new(name),
            elapsed_ms,
            started_at_ms,
        }
    }

    pub fn jit(suite: &str, symbol: &str, made: u32, found: u32, elapsed_ms: u64) -> Self {
        Self {
            kind: RunningSlotKind::Jit { made, found },
            suite_idx: u8::MAX,
            suite: FixedStr::new(suite),
            name: FixedStr::new(symbol),
            elapsed_ms,
            started_at_ms: 0,
        }
    }
}

/// Compact preview of one failed or not-run test shown live in the bottom strip.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FailedPreview {
    pub suite: FixedStr<SUITE_NAME_BYTES>,
    pub name: FixedStr<TEST_NAME_BYTES>,
    pub reason: FixedStr<FAIL_REASON_BYTES>,
    pub duration_ms: u64,
}

impl FailedPreview {
    pub const EMPTY: Self = Self {
        suite: FixedStr::EMPTY,
        name: FixedStr::EMPTY,
        reason: FixedStr::EMPTY,
        duration_ms: 0,
    };

    pub fn new(suite: &str, name: &str, reason: &str, duration_ms: u64) -> Self {
        Self {
            suite: FixedStr::new(suite),
            name: FixedStr::new(name),
            reason: FixedStr::new(reason),
            duration_ms,
        }
    }
}

/// Outcome fed into [`TestTui::test_finished`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TestOutcome<'a> {
    /// Ran and passed. `not_cached` is `true` when the pass could not be kept (e.g. foreign code).
    Pass { duration_ms: u64, not_cached: bool },
    /// Ran and failed.
    Fail { duration_ms: u64, reason: &'a str },
    /// Reused directly from kept results without running.
    Cached,
    /// Ignored or skipped bench.
    Ignored,
    /// Could not be run (entry refused / code not built / helper binary not served).
    NotRun { reason: &'a str },
}

/// Kind of completed test row formatted by [`format_completed_test_line`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum CompletedTestKind {
    #[default]
    Pass,
    Fail,
    Cached,
    NotRun,
}

impl CompletedTestKind {
    fn style(self) -> (&'static str, Token, Token) {
        match self {
            Self::Pass => ("  PASS", Token::Success, Token::Running),
            Self::Fail => ("  FAIL", Token::Failure, Token::Failure),
            Self::Cached => ("CACHED", Token::Path, Token::Dim),
            Self::NotRun => ("NOTRUN", Token::Warning, Token::Running),
        }
    }
}

fn format_duration(ms: u64) -> Result<LineBuf<24>, fmt::Error> {
    let mut dur = LineBuf::<24>::new();
    write!(dur, "[{:2}.{:03}s]", ms / 1_000, ms % 1_000)?;
    Ok(dur)
}

/// Fixed-capacity recent completed test row shown in the live TUI's `RECENT` strip.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RecentTestRow {
    pub kind: CompletedTestKind,
    pub suite: FixedStr<SUITE_NAME_BYTES>,
    pub name: FixedStr<TEST_NAME_BYTES>,
    pub duration_ms: u64,
}

impl RecentTestRow {
    pub const EMPTY: Self = Self {
        kind: CompletedTestKind::Pass,
        suite: FixedStr::EMPTY,
        name: FixedStr::EMPTY,
        duration_ms: 0,
    };

    pub fn new(kind: CompletedTestKind, suite: &str, name: &str, duration_ms: u64) -> Self {
        Self {
            kind,
            suite: FixedStr::new(suite),
            name: FixedStr::new(name),
            duration_ms,
        }
    }
}

/// One completed test line in `cargo nextest`-grade layout:
/// `  PASS [ 0.021s] ripgrep::bin/rg flags::defs::test_word_regexp`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompletedTestRow<'a> {
    pub kind: CompletedTestKind,
    pub suite: &'a str,
    pub name: &'a str,
    pub duration_ms: u64,
}

/// Formats one completed test row with nextest-grade visual hierarchy:
/// emerald `PASS`, bold red `FAIL`, dim teal `CACHED`, amber/red `NOT RUN`,
/// magenta/waiting crate/binary prefix, and bright cyan/code test name on colored TTYs;
/// 100% pure plain text (zero ANSI) when `terminal.depth() == Depth::None`.
pub fn format_completed_test_line(
    row: &CompletedTestRow<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let (badge, badge_token, name_token) = row.kind.style();
    let dur = format_duration(row.duration_ms)?;
    write_styled(out, terminal, badge_token, badge)?;
    out.write_char(' ')?;
    write_styled(out, terminal, Token::Dim, dur.as_str())?;
    if !row.suite.is_empty() {
        out.write_char(' ')?;
        write_styled(out, terminal, Token::Waiting, row.suite)?;
    }
    if !row.name.is_empty() {
        out.write_char(' ')?;
        write_styled(out, terminal, name_token, row.name)?;
    }
    out.write_char('\n')
}

/// Formats a crisp closing summary line (`Summary [ 1.283s] 495 tests run: 495 passed, 0 failed`).
/// Pure plain text when `terminal.depth() == Depth::None`.
pub fn format_test_summary_line(
    elapsed_ms: u64,
    passed: u32,
    failed: u32,
    reused: u32,
    not_run: u32,
    ignored: u32,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let dur = format_duration(elapsed_ms)?;
    let ran = passed.saturating_add(failed);
    let label_token = if failed > 0 || not_run > 0 { Token::Failure } else { Token::Success };
    write_styled(out, terminal, label_token, "Summary")?;
    out.write_char(' ')?;
    write_styled(out, terminal, Token::Dim, dur.as_str())?;
    write!(out, " {ran} {} run: ", if ran == 1 { "test" } else { "tests" })?;

    let mut first = true;
    for (count, label, token, required) in [
        (passed, "passed", Token::Success, true),
        (failed, "failed", Token::Failure, true),
        (reused, "reused", Token::Path, false),
        (not_run, "not run", Token::Warning, false),
        (ignored, "ignored", Token::Dim, false),
    ] {
        if count == 0 && !required {
            continue;
        }
        if !first {
            out.write_str(", ")?;
        }
        first = false;
        let mut buf = LineBuf::<24>::new();
        write!(buf, "{count} {label}")?;
        write_styled(out, terminal, if count == 0 { Token::Dim } else { token }, buf.as_str())?;
    }
    out.write_char('\n')
}

/// Fixed-capacity zero-allocation snapshot fed into [`crate::Step::TestTui`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TestTuiSnapshot {
    pub target: FixedStr<SUITE_NAME_BYTES>,
    pub elapsed_ms: u64,
    pub total_tests: u32,
    pub passed: u32,
    pub failed: u32,
    pub reused: u32,
    pub not_run: u32,
    pub ignored: u32,
    pub not_cached: u32,
    pub running_count: u16,
    pub worker_slots: u16,
    pub jit_made: u32,
    pub jit_found: u32,
    pub jit_active: bool,
    pub jit_symbol: FixedStr<TEST_NAME_BYTES>,
    pub suites: [SuiteRow; MAX_SUITES],
    pub suite_count: u8,
    pub extra_suites: u16,
    pub executing: [RunningTestSlot; MAX_RUNNING_TESTS],
    pub executing_count: u8,
    pub extra_executing: u16,
    pub failures: [FailedPreview; MAX_FAILED_PREVIEW],
    pub failure_count: u8,
    pub extra_failures: u16,
    pub recent: [RecentTestRow; MAX_RECENT_COMPLETED],
    pub recent_count: u8,
    /// Live per-core CPU and per-worker-slot utilization telemetry (`CoreUtilization::EMPTY` = omitted).
    pub core_util: CoreUtilization,
}

fn push_preview<T>(rows: &mut [T], count: &mut u8, extra: &mut u16, item: T) -> bool {
    let pushed = push_row(rows, count, item);
    if !pushed {
        *extra = extra.saturating_add(1);
    }
    pushed
}

impl TestTuiSnapshot {
    pub const EMPTY: Self = Self {
        target: FixedStr::EMPTY,
        elapsed_ms: 0,
        total_tests: 0,
        passed: 0,
        failed: 0,
        reused: 0,
        not_run: 0,
        ignored: 0,
        not_cached: 0,
        running_count: 0,
        worker_slots: 0,
        jit_made: 0,
        jit_found: 0,
        jit_active: false,
        jit_symbol: FixedStr::EMPTY,
        suites: [SuiteRow::EMPTY; MAX_SUITES],
        suite_count: 0,
        extra_suites: 0,
        executing: [RunningTestSlot::EMPTY; MAX_RUNNING_TESTS],
        executing_count: 0,
        extra_executing: 0,
        failures: [FailedPreview::EMPTY; MAX_FAILED_PREVIEW],
        failure_count: 0,
        extra_failures: 0,
        recent: [RecentTestRow::EMPTY; MAX_RECENT_COMPLETED],
        recent_count: 0,
        core_util: CoreUtilization::EMPTY,
    };

    /// Completed tests across all suites.
    pub const fn done_tests(&self) -> u32 {
        self.passed
            .saturating_add(self.failed)
            .saturating_add(self.reused)
            .saturating_add(self.not_run)
            .saturating_add(self.ignored)
    }

    /// Progress percentage (`0..=100`), holding back at 99% while tests are still executing.
    pub fn progress_percent(&self) -> u8 {
        crate::dashboard::progress_pct(self.done_tests(), self.total_tests, 100, self.running_count > 0)
    }

    /// Honest JIT phase label: `"loading cached"` when `made == 0 && found > 0`, `"compiling"`
    /// ONLY when `made > 0`, and `"loading"` before the first symbol answer arrives.
    pub const fn jit_phase_label(&self) -> &'static str {
        if self.jit_made > 0 {
            "compiling"
        } else if self.jit_found > 0 {
            "loading cached"
        } else {
            "loading"
        }
    }

    /// Native terminal OSC 9;4 progress state for this snapshot:
    /// - `Indeterminate` before test counts are known (`total_tests == 0`)
    /// - `Error(pct)` as soon as any test fails or cannot run
    /// - `Normal(pct)` while healthy tests make progress
    pub fn osc_progress(&self) -> OscProgress {
        if self.total_tests == 0 {
            OscProgress::Indeterminate
        } else if self.failed > 0 || self.not_run > 0 {
            OscProgress::Error(self.progress_percent())
        } else {
            OscProgress::Normal(self.progress_percent())
        }
    }

    pub fn push_suite(&mut self, row: SuiteRow) -> bool {
        push_preview(&mut self.suites, &mut self.suite_count, &mut self.extra_suites, row)
    }

    pub fn push_executing(&mut self, slot: RunningTestSlot) -> bool {
        push_preview(&mut self.executing, &mut self.executing_count, &mut self.extra_executing, slot)
    }

    pub fn push_failure(&mut self, preview: FailedPreview) -> bool {
        push_preview(&mut self.failures, &mut self.failure_count, &mut self.extra_failures, preview)
    }

    pub fn push_recent(&mut self, row: RecentTestRow) {
        let len = usize::from(self.recent_count.saturating_add(1));
        let mut next = row;
        self.recent_count = 0;
        for slot in self.recent.iter_mut().take(len) {
            core::mem::swap(slot, &mut next);
            self.recent_count = self.recent_count.saturating_add(1);
        }
    }

    pub fn suites(&self) -> &[SuiteRow] {
        self.suites.get(..usize::from(self.suite_count)).unwrap_or(&self.suites)
    }

    fn suite_mut(&mut self, suite_idx: u8) -> Option<&mut SuiteRow> {
        if suite_idx >= self.suite_count {
            return None;
        }
        self.suites.get_mut(usize::from(suite_idx))
    }

    pub fn executing(&self) -> &[RunningTestSlot] {
        self.executing.get(..usize::from(self.executing_count)).unwrap_or(&self.executing)
    }

    pub fn failures(&self) -> &[FailedPreview] {
        self.failures.get(..usize::from(self.failure_count)).unwrap_or(&self.failures)
    }

    pub fn recent(&self) -> &[RecentTestRow] {
        self.recent.get(..usize::from(self.recent_count)).unwrap_or(&self.recent)
    }
}

impl Default for TestTuiSnapshot {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Adaptive layout mode for the live Test TUI.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TestTuiLayout {
    /// Two-pane split (`cols >= 100 && rows >= 14`): left `SUITES`, right `EXECUTING`.
    Wide,
    /// Stacked single-column (`cols >= 60 && rows >= 12`, below Wide).
    Medium,
    /// Compact inline EL-only block (`cols < 60 || rows < 12`, or `BLAZE_UI=inline`).
    Compact,
}

impl TestTuiLayout {
    pub const fn for_size(cols: u16, rows: u16) -> Self {
        if cols >= 100 && rows >= 14 {
            Self::Wide
        } else if cols >= 60 && rows >= 12 {
            Self::Medium
        } else {
            Self::Compact
        }
    }

    pub const fn uses_alt_screen(self) -> bool {
        matches!(self, Self::Wide | Self::Medium)
    }

    /// Left pane width in Wide mode: `(cols * 44 / 100).clamp(38, 60)`.
    pub fn wide_left_width(cols: u16) -> usize {
        (usize::from(cols).saturating_mul(44) / 100).clamp(38, 60)
    }
}

/// Renderable Test TUI frame ready for [`encode_test_tui_frame`] or [`crate::encode_status`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TestTuiFrame<'a> {
    pub snapshot: &'a TestTuiSnapshot,
    /// Live elapsed command time in milliseconds.
    pub elapsed_ms: u64,
    /// Time elapsed since `snapshot` was recorded (added to active test timers so hangs tick live).
    pub drift_ms: u64,
    /// Inline rows previously drawn on the primary screen (erased before entering alt-screen).
    pub prev_inline_rows: u16,
    pub cols: u16,
    pub rows: u16,
    pub unicode: bool,
}

impl TestTuiFrame<'_> {
    pub const fn layout(&self) -> TestTuiLayout {
        TestTuiLayout::for_size(self.cols, self.rows)
    }

    pub const fn effective_slots(&self) -> u16 {
        if self.snapshot.worker_slots > 0 {
            self.snapshot.worker_slots
        } else {
            self.snapshot.running_count
        }
    }

    pub fn osc_progress(&self) -> OscProgress {
        self.snapshot.osc_progress()
    }
}

/// Action returned by standalone [`TestTui::frame`] / [`TestTui::finish`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TestTuiAction<'a> {
    /// Enter alternate screen, render the full Test TUI, and emit OSC 9;4 progress.
    EnterAltScreen(TestTuiFrame<'a>),
    /// Redraw the full Test TUI in place on the alternate screen and emit OSC 9;4 progress.
    DrawAltScreen(TestTuiFrame<'a>),
    /// Render a compact multi-line inline EL-only block on narrow terminals (`prev_rows` cleared).
    DrawInline { frame: TestTuiFrame<'a>, prev_rows: u16 },
    /// Leave alternate screen, restore cursor/autowrap, and emit OSC 9;4 clear (`\x1b]9;4;0\x07`).
    LeaveAltScreen,
    /// Erase `rows` inline rows cleanly and emit OSC 9;4 clear.
    EraseInline { rows: u16 },
}

/// Construction options for [`TestTui`] (Rule 83 options struct).
#[derive(Clone, Copy, Debug)]
pub struct TestTuiOpts<'a> {
    pub caps: Caps,
    pub worker_slots: u16,
    pub target: &'a str,
}

/// Stateful, zero-allocation, sans-IO live Test TUI core.
///
/// Tracks registered suites, currently executing tests, failed test previews, JIT `made`/`found`
/// counters, the `< 150 ms` (`RUN_QUIET_MS`) zero-flash grace window, and clean teardown.
#[derive(Clone, Debug)]
pub struct TestTui {
    caps: Caps,
    snapshot: TestTuiSnapshot,
    // Parallel to snapshot.executing, kept out of the public display snapshot.
    name_tails: [u64; MAX_RUNNING_TESTS],
    now_ms: u64,
    in_alt_screen: bool,
    drawn_inline_rows: u16,
    last_draw_ms: Option<u64>,
    changed: bool,
    tenth: u64,
    over: bool,
    jit_started_ms: Option<u64>,
}

impl TestTui {
    pub fn new(opts: TestTuiOpts<'_>) -> Self {
        let mut snapshot = TestTuiSnapshot::EMPTY;
        snapshot.target = FixedStr::new(opts.target);
        snapshot.worker_slots = opts.worker_slots;
        Self {
            caps: opts.caps,
            snapshot,
            name_tails: [0; MAX_RUNNING_TESTS],
            now_ms: 0,
            in_alt_screen: false,
            drawn_inline_rows: 0,
            last_draw_ms: None,
            changed: false,
            tenth: 0,
            over: false,
            jit_started_ms: None,
        }
    }

    /// Registers one test suite / binary, returning its bounded index (`0..MAX_SUITES` or
    /// `u8::MAX` if past the cap).
    pub fn register_suite(&mut self, name: &str, total: u32) -> u8 {
        self.snapshot.total_tests = self.snapshot.total_tests.saturating_add(total);
        self.changed = true;
        let idx = self.snapshot.suite_count;
        if self.snapshot.push_suite(SuiteRow::new(name, total)) {
            idx
        } else {
            u8::MAX
        }
    }

    /// Seeds initial cached (`reused`) and `ignored` counts for suite `suite_idx` before dirty
    /// execution starts.
    pub fn seed_suite_counts(&mut self, suite_idx: u8, reused: u32, ignored: u32) {
        self.snapshot.reused = self.snapshot.reused.saturating_add(reused);
        self.snapshot.ignored = self.snapshot.ignored.saturating_add(ignored);
        if let Some(suite) = self.snapshot.suite_mut(suite_idx) {
            suite.reused = suite.reused.saturating_add(reused);
            suite.ignored = suite.ignored.saturating_add(ignored);
            suite.refresh_state(0, 0);
        }
        self.changed = true;
    }

    /// Records that a test in `suite_idx` started executing at `now_ms`.
    pub fn test_started(&mut self, now_ms: u64, suite_idx: u8, test_name: &str) {
        self.advance_clock(now_ms);
        let mut suite_name = FixedStr::EMPTY;
        let (made, found) = (self.snapshot.jit_made, self.snapshot.jit_found);
        if let Some(suite) = self.snapshot.suite_mut(suite_idx) {
            if suite.started_at_ms.is_none() {
                suite.started_at_ms = Some(self.now_ms);
            }
            suite.running = suite.running.saturating_add(1);
            suite.refresh_state(made, found);
            suite_name = suite.name;
        }
        self.snapshot.running_count = self.snapshot.running_count.saturating_add(1);
        let slot = RunningTestSlot {
            kind: RunningSlotKind::Test,
            suite_idx,
            suite: suite_name,
            name: FixedStr::new(test_name),
            elapsed_ms: 0,
            started_at_ms: self.now_ms,
        };
        let index = usize::from(self.snapshot.executing_count);
        if self.snapshot.push_executing(slot) {
            if let Some(key) = self.name_tails.get_mut(index) {
                *key = name_tail_key(test_name, &slot.name);
            }
        }
        self.changed = true;
    }

    /// Records that a test in `suite_idx` finished at `now_ms` with `outcome`.
    pub fn test_finished(&mut self, now_ms: u64, suite_idx: u8, test_name: &str, outcome: TestOutcome<'_>) {
        self.advance_clock(now_ms);
        let ran = matches!(outcome, TestOutcome::Pass { .. } | TestOutcome::Fail { .. });
        let elapsed = self.remove_executing(suite_idx, test_name);
        // Cached and skipped results need not have a corresponding start.
        let overflow = ran && elapsed.is_none() && self.snapshot.extra_executing > 0;
        if overflow {
            self.snapshot.extra_executing = self.snapshot.extra_executing.strict_sub(1);
        }
        let was_running = elapsed.is_some() || overflow;
        if was_running {
            self.snapshot.running_count = self.snapshot.running_count.saturating_sub(1);
        }
        let mut suite_name = FixedStr::EMPTY;
        let (made, found) = (self.snapshot.jit_made, self.snapshot.jit_found);
        if let Some(suite) = self.snapshot.suite_mut(suite_idx) {
            suite_name = suite.name;
            if was_running {
                suite.running = suite.running.saturating_sub(1);
            }
            if let Some(started) = suite.started_at_ms {
                suite.elapsed_ms = self.now_ms.saturating_sub(started);
            }
            match outcome {
                TestOutcome::Pass { .. } => suite.passed = suite.passed.saturating_add(1),
                TestOutcome::Fail { .. } => suite.failed = suite.failed.saturating_add(1),
                TestOutcome::Cached => suite.reused = suite.reused.saturating_add(1),
                TestOutcome::Ignored => suite.ignored = suite.ignored.saturating_add(1),
                TestOutcome::NotRun { .. } => suite.not_run = suite.not_run.saturating_add(1),
            }
            suite.refresh_state(made, found);
        }
        let (kind, duration_ms, failure) = match outcome {
            TestOutcome::Pass { duration_ms, not_cached } => {
                self.snapshot.passed = self.snapshot.passed.saturating_add(1);
                if not_cached {
                    self.snapshot.not_cached = self.snapshot.not_cached.saturating_add(1);
                }
                (CompletedTestKind::Pass, duration_ms, None)
            }
            TestOutcome::Fail { duration_ms, reason } => {
                self.snapshot.failed = self.snapshot.failed.saturating_add(1);
                (CompletedTestKind::Fail, duration_ms, Some(reason))
            }
            TestOutcome::Cached => {
                self.snapshot.reused = self.snapshot.reused.saturating_add(1);
                (CompletedTestKind::Cached, 0, None)
            }
            TestOutcome::Ignored => {
                self.snapshot.ignored = self.snapshot.ignored.saturating_add(1);
                self.changed = true;
                return;
            }
            TestOutcome::NotRun { reason } => {
                self.snapshot.not_run = self.snapshot.not_run.saturating_add(1);
                (CompletedTestKind::NotRun, 0, Some(reason))
            }
        };
        // The CLI derives duration from the displayed name. For clipped names its
        // lookup misses, but the matching live slot still carries the elapsed time.
        let duration_ms = if ran && duration_ms == 0 && test_name.len() > TEST_NAME_BYTES {
            elapsed.unwrap_or(duration_ms)
        } else {
            duration_ms
        };
        if let Some(reason) = failure {
            let preview = FailedPreview::new(suite_name.as_str(), test_name, reason, duration_ms);
            let _ = self.snapshot.push_failure(preview);
        }
        self.snapshot.push_recent(RecentTestRow::new(kind, suite_name.as_str(), test_name, duration_ms));
        self.changed = true;
    }

    /// Records a JIT symbol lookup / compilation beginning at `now_ms`.
    pub fn jit_resolving(&mut self, now_ms: u64, symbol: Option<&str>) {
        self.advance_clock(now_ms);
        self.snapshot.jit_active = true;
        if self.jit_started_ms.is_none() {
            self.jit_started_ms = Some(self.now_ms);
        }
        if let Some(sym) = symbol {
            self.snapshot.jit_symbol = FixedStr::new(sym);
        }
        self.changed = true;
    }

    /// Records a JIT symbol answer (`made == true` for newly compiled, `false` for cached hit).
    pub fn jit_answered(&mut self, now_ms: u64, made: bool) {
        self.advance_clock(now_ms);
        if made {
            self.snapshot.jit_made = self.snapshot.jit_made.saturating_add(1);
        } else {
            self.snapshot.jit_found = self.snapshot.jit_found.saturating_add(1);
        }
        self.changed = true;
    }

    /// Advances the injected clock and refreshes active elapsed durations.
    pub fn advance_clock(&mut self, now_ms: u64) {
        self.now_ms = self.now_ms.max(now_ms);
        self.snapshot.elapsed_ms = self.now_ms;
        let exec_len = usize::from(self.snapshot.executing_count);
        for slot in self.snapshot.executing.iter_mut().take(exec_len) {
            slot.elapsed_ms = self.now_ms.saturating_sub(slot.started_at_ms);
        }
        let suite_len = usize::from(self.snapshot.suite_count);
        for suite in self.snapshot.suites.iter_mut().take(suite_len) {
            if suite.running > 0 {
                if let Some(started) = suite.started_at_ms {
                    suite.elapsed_ms = self.now_ms.saturating_sub(started);
                }
            }
        }
    }

    /// Updates terminal dimensions.
    pub fn resize(&mut self, cols: u16, rows: u16) {
        if cols != self.caps.cols || rows != self.caps.rows {
            self.caps.cols = cols;
            self.caps.rows = rows;
            self.changed = true;
        }
    }

    /// Updates live per-core CPU / worker-slot utilization telemetry on the snapshot.
    pub fn set_core_utilization(&mut self, util: CoreUtilization) {
        if self.snapshot.core_util != util {
            self.snapshot.core_util = util;
            self.changed = true;
        }
    }

    /// Borrows the current snapshot (ready to pass to [`crate::Step::TestTui`]).
    pub fn snapshot(&self) -> &TestTuiSnapshot {
        &self.snapshot
    }

    /// Whether the TUI currently owns drawn state on the terminal.
    pub const fn is_drawn(&self) -> bool {
        self.in_alt_screen || self.drawn_inline_rows > 0
    }

    /// Produces the next action at `now_ms`, honoring `< 150 ms` (`RUN_QUIET_MS`) zero-flash,
    /// off-TTY silence (`!caps.live`), and `RUN_EVERY_MS` throttling.
    pub fn frame(&mut self, now_ms: u64) -> Option<TestTuiAction<'_>> {
        self.advance_clock(now_ms);
        if self.over || !self.caps.live || self.now_ms < RUN_QUIET_MS {
            return None;
        }
        if self.caps.cols < MIN_COLS || self.caps.rows == 0 {
            return self.clear_drawn();
        }
        let layout = TestTuiLayout::for_size(self.caps.cols, self.caps.rows);
        let wants_alt = layout.uses_alt_screen();
        let entering_alt = wants_alt && !self.in_alt_screen;
        if !wants_alt && self.in_alt_screen {
            return self.clear_drawn();
        }
        let tenth = self.now_ms / 100;
        let rested = entering_alt
            || self.last_draw_ms.map_or(true, |at| self.now_ms.saturating_sub(at) >= RUN_EVERY_MS);
        if !rested || (self.is_drawn() && !self.changed && tenth == self.tenth) {
            return None;
        }
        self.last_draw_ms = Some(self.now_ms);
        self.changed = false;
        self.tenth = tenth;

        if wants_alt {
            let prev_inline_rows = core::mem::replace(&mut self.drawn_inline_rows, 0);
            let entering = !self.in_alt_screen;
            self.in_alt_screen = true;
            let frame = TestTuiFrame {
                snapshot: &self.snapshot,
                elapsed_ms: self.now_ms,
                drift_ms: 0,
                prev_inline_rows: if entering { prev_inline_rows } else { 0 },
                cols: self.caps.cols,
                rows: self.caps.rows,
                unicode: self.caps.unicode,
            };
            return Some(if entering {
                TestTuiAction::EnterAltScreen(frame)
            } else {
                TestTuiAction::DrawAltScreen(frame)
            });
        }

        let prev_rows = self.drawn_inline_rows;
        let new_rows = compact_inline_rows(&self.snapshot, self.caps.rows);
        self.drawn_inline_rows = new_rows;
        let frame = TestTuiFrame {
            snapshot: &self.snapshot,
            elapsed_ms: self.now_ms,
            drift_ms: 0,
            prev_inline_rows: prev_rows,
            cols: self.caps.cols,
            rows: self.caps.rows,
            unicode: self.caps.unicode,
        };
        Some(TestTuiAction::DrawInline { frame, prev_rows })
    }

    /// Cleanly tears down any drawn TUI frame and emits OSC 9;4 clear. Emits `None` if nothing
    /// was ever drawn (e.g. `< 150 ms` fast exit or off-TTY).
    pub fn finish(&mut self) -> Option<TestTuiAction<'static>> {
        self.over = true;
        self.clear_drawn()
    }

    fn clear_drawn(&mut self) -> Option<TestTuiAction<'static>> {
        self.last_draw_ms = None;
        if core::mem::replace(&mut self.in_alt_screen, false) {
            self.drawn_inline_rows = 0;
            return Some(TestTuiAction::LeaveAltScreen);
        }
        // An empty viewport needs an OSC clear without cursor movement or row erasure.
        let rows = core::mem::replace(&mut self.drawn_inline_rows, 0);
        if rows > 0 {
            let rows = if self.caps.cols == 0 { 0 } else { rows.min(self.caps.rows) };
            Some(TestTuiAction::EraseInline { rows })
        } else {
            None
        }
    }

    fn remove_executing(&mut self, suite_idx: u8, test_name: &str) -> Option<u64> {
        let executing = self.snapshot.executing();
        let preview = FixedStr::<TEST_NAME_BYTES>::new(test_name);
        let tail = name_tail_key(test_name, &preview);
        let idx = executing
            .iter()
            .zip(&self.name_tails)
            .position(|(slot, &key)| {
                slot.kind == RunningSlotKind::Test
                    && slot.suite_idx == suite_idx
                    && slot.name == preview
                    && key == tail
            })?;
        // Shift both columns left in start order, clearing the vacated last row.
        let len = executing.len();
        let slots = self.snapshot.executing.get_mut(idx..len)?;
        let keys = self.name_tails.get_mut(idx..len)?;
        let mut removed = RunningTestSlot::EMPTY;
        let mut removed_key = 0;
        for (slot, key) in slots.iter_mut().zip(keys).rev() {
            core::mem::swap(slot, &mut removed);
            core::mem::swap(key, &mut removed_key);
        }
        self.snapshot.executing_count = self.snapshot.executing_count.strict_sub(1);
        Some(removed.elapsed_ms)
    }
}

// A bounded FNV-1a fingerprint distinguishes names sharing the same display prefix.
fn name_tail_key(name: &str, preview: &FixedStr<TEST_NAME_BYTES>) -> u64 {
    if name.len() <= TEST_NAME_BYTES {
        return 0;
    }
    let tail = name.bytes().skip(preview.as_str().len());
    // FNV-1a is defined modulo 2^64.
    let hash = tail.fold(0xcbf2_9ce4_8422_2325u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
    });
    hash.max(1)
}

/// Computes row count for the compact inline Test TUI block (up to three rows).
pub(crate) fn compact_inline_rows(snap: &TestTuiSnapshot, term_rows: u16) -> u16 {
    if term_rows == 0 {
        return 0;
    }
    let mut rows = 1u16;
    if snap.running_count > 0 || snap.jit_active {
        rows = rows.saturating_add(1);
    }
    if snap.failure_count > 0 {
        rows = rows.saturating_add(1);
    }
    rows.min(term_rows.saturating_sub(1).max(1))
}

/// Encodes a [`TestTuiAction`] onto `out` (zero allocations, tmux-safe, balanced sync updates).
pub fn encode_test_tui_action(
    action: &TestTuiAction<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let progress = match action {
        TestTuiAction::EnterAltScreen(frame)
        | TestTuiAction::DrawAltScreen(frame)
        | TestTuiAction::DrawInline { frame, .. }
            if frame.cols == 0 || frame.rows == 0 => return Ok(()),
        TestTuiAction::EnterAltScreen(frame) => {
            let prev_rows = frame.prev_inline_rows.min(frame.rows);
            alt_frame(out, Some(prev_rows), |out| render_test_rows(frame, terminal, out))?;
            frame.osc_progress()
        }
        TestTuiAction::DrawAltScreen(frame) => {
            encode_test_tui_frame(frame, terminal, out)?;
            frame.osc_progress()
        }
        TestTuiAction::DrawInline { frame, prev_rows } => {
            encode_test_tui_inline(frame, *prev_rows, terminal, out)?;
            frame.osc_progress()
        }
        TestTuiAction::LeaveAltScreen => {
            out.write_str("\x1b[?25h\x1b[?7h\x1b[?1049l")?;
            OscProgress::Clear
        }
        TestTuiAction::EraseInline { rows } => {
            encode_erase_lines(*rows, out)?;
            OscProgress::Clear
        }
    };
    write_osc_progress(out, progress, terminal.progress, terminal.tmux)
}

/// Encodes one compact inline Test TUI block (`cols < 60` or `rows < 12` or `BLAZE_UI=inline`).
pub(crate) fn encode_test_tui_inline(
    frame: &TestTuiFrame<'_>,
    prev_rows: u16,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let budget = usize::from(frame.cols).saturating_sub(1);
    let new_rows = compact_inline_rows(frame.snapshot, frame.rows);
    let max_rows = new_rows.max(prev_rows.min(frame.rows));
    if max_rows <= 1 {
        out.write_str("\x1b[?2026h\x1b7\x1b[?7l")?;
        let mut row = RowWriter::new(out, budget);
        render_header_progress(&mut row, frame, terminal)?;
        return out.write_str("\x1b[K\x1b[?7h\x1b8\x1b[?2026l");
    }
    out.write_str("\x1b[?2026h\x1b[?7l\r")?;
    {
        let mut row = RowWriter::new(out, budget);
        render_header_progress(&mut row, frame, terminal)?;
    }
    out.write_str("\x1b[K")?;
    let mut emitted = 1u16;
    if emitted < new_rows && (frame.snapshot.running_count > 0 || frame.snapshot.jit_active) {
        out.write_str("\r\n")?;
        let mut row = RowWriter::new(out, budget);
        render_compact_executing_line(&mut row, frame, terminal)?;
        out.write_str("\x1b[K")?;
        emitted = emitted.strict_add(1);
    }
    if emitted < new_rows && frame.snapshot.failure_count > 0 {
        out.write_str("\r\n")?;
        let mut row = RowWriter::new(out, budget);
        render_failures_strip(&mut row, frame, terminal)?;
        out.write_str("\x1b[K")?;
        emitted = emitted.strict_add(1);
    }
    for _ in emitted..max_rows {
        out.write_str("\r\n\x1b[2K")?;
    }
    write!(out, "\r\x1b[{}A\x1b[?7h\x1b[?2026l", max_rows.saturating_sub(1))
}

/// Encodes one complete full-screen Test TUI redraw inside DEC synchronized updates
/// (`\x1b[?2026h`..`\x1b[?2026l`), autowrap off/on (`\x1b[?7l`..`\x1b[?7h`), cursor home (`\x1b[H`),
/// and EL-only (`\x1b[K` / `\x1b[2K`). Never emits `\x1b[2J` (ED).
pub fn encode_test_tui_frame(
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    if frame.cols == 0 || frame.rows == 0 {
        return Ok(());
    }
    alt_frame(out, None, |out| render_test_rows(frame, terminal, out))
}

fn render_test_rows(
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let total_rows = usize::from(frame.rows);
    let budget = usize::from(frame.cols).saturating_sub(1);
    let layout = frame.layout();
    let wide_left = if layout == TestTuiLayout::Wide {
        TestTuiLayout::wide_left_width(frame.cols).min(budget.saturating_sub(2))
    } else {
        0
    };

    let (suite_order, suite_count) = sorted_indices::<MAX_SUITES, _, _>(frame.snapshot.suites(), |suite| {
        (suite.state.sort_rank(), Reverse(suite.running), Reverse(suite.elapsed_ms))
    });
    let (exec_order, exec_count) =
        sorted_indices::<MAX_RUNNING_TESTS, _, _>(frame.snapshot.executing(), |slot| Reverse(slot.elapsed_ms));
    let suite_order = suite_order.get(..suite_count).ok_or(fmt::Error)?;
    let exec_order = exec_order.get(..exec_count).ok_or(fmt::Error)?;
    let has_failures = frame.snapshot.failure_count > 0 || frame.snapshot.extra_failures > 0;
    let footer_rows = if has_failures { 3usize } else { 2usize };

    let mut row_idx = 0usize;
    let emit_row = |idx: &mut usize,
                    out: &mut dyn fmt::Write,
                    render: &mut dyn FnMut(&mut RowWriter<'_>) -> fmt::Result|
     -> fmt::Result {
        if *idx >= total_rows {
            return Ok(());
        }
        if *idx > 0 {
            out.write_str("\r\n")?;
        }
        let mut writer = RowWriter::new(out, budget);
        render(&mut writer)?;
        out.write_str("\x1b[K")?;
        *idx = idx.strict_add(1);
        Ok(())
    };

    // Row 0: Header title (`⠋ blaze test <target>   ...   <elapsed> · <running>/<slots> slots`).
    emit_row(&mut row_idx, out, &mut |row| render_header_title(row, frame, terminal))?;
    // Row 1: Full-width progress bar + passed / failed / reused / running / not cached.
    emit_row(&mut row_idx, out, &mut |row| render_header_progress(row, frame, terminal))?;
    // Optional Row 2: Shared live per-core CPU / worker utilization meter (when populated).
    if !frame.snapshot.core_util.is_empty() && total_rows >= 12 && row_idx < total_rows {
        out.write_str("\r\n")?;
        write_core_meter(
            &frame.snapshot.core_util,
            budget,
            layout == TestTuiLayout::Wide,
            frame.unicode,
            terminal,
            out,
        )?;
        out.write_str("\x1b[K")?;
        row_idx = row_idx.strict_add(1);
    }
    // Top pane divider (`┬` in Wide mode, plain rule in Medium mode).
    let top_junction = if layout == TestTuiLayout::Wide {
        Some((wide_left, if frame.unicode { '┬' } else { '+' }))
    } else {
        None
    };
    emit_row(&mut row_idx, out, &mut |row| render_rule(row, terminal, frame.unicode, top_junction))?;

    let body_rows = total_rows.saturating_sub(crate::row_width([row_idx, footer_rows])?);
    match layout {
        TestTuiLayout::Wide => {
            render_wide_body(
                &mut row_idx,
                total_rows,
                body_rows,
                wide_left,
                budget,
                frame,
                terminal,
                suite_order,
                exec_order,
                out,
            )?;
        }
        TestTuiLayout::Medium | TestTuiLayout::Compact => {
            render_medium_body(
                &mut row_idx,
                total_rows,
                body_rows,
                budget,
                frame,
                terminal,
                suite_order,
                exec_order,
                out,
            )?;
        }
    }

    // Bottom divider (`┴` in Wide mode).
    let bot_junction = if layout == TestTuiLayout::Wide {
        Some((wide_left, if frame.unicode { '┴' } else { '+' }))
    } else {
        None
    };
    emit_row(&mut row_idx, out, &mut |row| render_rule(row, terminal, frame.unicode, bot_junction))?;
    if has_failures {
        emit_row(&mut row_idx, out, &mut |row| render_failures_strip(row, frame, terminal))?;
    }
    emit_row(&mut row_idx, out, &mut |row| render_footer_row(row, frame, terminal))?;

    while row_idx < total_rows {
        if row_idx > 0 {
            out.write_str("\r\n")?;
        }
        out.write_str("\x1b[2K")?;
        row_idx = row_idx.strict_add(1);
    }

    Ok(())
}

/// Duration heat token for an executing test:
/// `< 5.0s` -> `Dim`, `5.0s..15.0s` -> `Warning` (amber), `>= 15.0s` -> `Failure` (bold red).
pub const fn test_elapsed_heat_token(elapsed_ms: u64) -> Token {
    if elapsed_ms < SLOW_TEST_WARN_MS {
        Token::Dim
    } else if elapsed_ms < SLOW_TEST_ALERT_MS {
        Token::Warning
    } else {
        Token::Failure
    }
}

fn render_header_title(
    row: &mut RowWriter<'_>,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let sep = if frame.unicode { " · " } else { " - " };
    let glyph = if frame.unicode {
        crate::encode::spinner(frame.elapsed_ms)
    } else {
        "> "
    };
    let timer = format_timer(frame.elapsed_ms)?;
    let mut slots = LineBuf::<32>::new();
    let total_slots = frame.effective_slots();
    if total_slots > 0 {
        write!(slots, "{}/{total_slots} slots", snap.running_count)?;
    } else {
        write!(slots, "{} running", snap.running_count)?;
    }
    let sep_w = str_cols(sep);
    let right_w = crate::row_width([str_cols(timer.as_str()), sep_w, str_cols(slots.as_str())])?;
    let left_base_w = crate::row_width([1, str_cols(glyph), str_cols("blaze test")])?;
    let show_right = crate::row_width([left_base_w, 2, right_w])? <= row.budget;

    row.write_plain(" ")?;
    let glyph_token = if snap.failed > 0 || snap.not_run > 0 {
        Token::Failure
    } else {
        Token::Running
    };
    row.write_painted(terminal, glyph_token, glyph)?;
    row.write_painted(terminal, Token::Emphasis, "blaze test")?;

    let target = snap.target.as_str();
    if !target.is_empty() {
        let room = if show_right {
            row.remaining().saturating_sub(crate::row_width([right_w, 3])?)
        } else {
            row.remaining().saturating_sub(1)
        };
        if room >= 4 {
            row.write_plain(" ")?;
            row.write_painted_trunc(terminal, Token::Waiting, target, room, frame.unicode)?;
        }
    }

    if show_right {
        let target_col = row.budget.saturating_sub(right_w);
        if target_col.saturating_sub(row.used) >= 2 {
            row.pad_to(target_col)?;
            row.write_painted(terminal, Token::Number, timer.as_str())?;
            row.write_painted(terminal, Token::Dim, sep)?;
            row.write_painted(terminal, Token::Dim, slots.as_str())?;
        }
    }
    Ok(())
}

fn render_header_progress(
    row: &mut RowWriter<'_>,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let sep = if frame.unicode { " · " } else { " - " };
    let sep_w = str_cols(sep);
    let pct = snap.progress_percent();

    let mut counts = LineBuf::<32>::new();
    if snap.total_tests > 0 {
        write!(counts, "{}/{} ({pct}%)", snap.done_tests().min(snap.total_tests), snap.total_tests)?;
    } else {
        counts.write_str(snap.jit_phase_label())?;
    }

    let mut pass_buf = LineBuf::<24>::new();
    write!(pass_buf, "{} passed", snap.passed)?;
    let mut fail_buf = LineBuf::<24>::new();
    write!(fail_buf, "{} failed", snap.failed)?;
    let mut reused_buf = LineBuf::<24>::new();
    if snap.reused > 0 {
        write!(reused_buf, "{} reused", snap.reused)?;
    }
    let mut run_buf = LineBuf::<24>::new();
    if snap.running_count > 0 {
        write!(run_buf, "{} running", snap.running_count)?;
    }
    let mut nc_buf = LineBuf::<28>::new();
    if snap.not_cached > 0 {
        write!(nc_buf, "{} not cached", snap.not_cached)?;
    }

    let budget = row.budget;
    let min_bar = 10usize;
    let mut metrics_w = crate::row_width([1, 2, str_cols(counts.as_str())])?; // leading space + 2 spaces + counts
    let pass_w = str_cols(pass_buf.as_str());
    let fail_w = str_cols(fail_buf.as_str());
    let reused_w = str_cols(reused_buf.as_str());
    let run_w = str_cols(run_buf.as_str());
    let nc_w = str_cols(nc_buf.as_str());

    let show_pass = crate::row_width([metrics_w, sep_w, pass_w, min_bar])? <= budget;
    if show_pass {
        metrics_w = crate::row_width([metrics_w, sep_w, pass_w])?;
    }
    let show_fail = (snap.failed > 0 || show_pass) && crate::row_width([metrics_w, sep_w, fail_w, min_bar])? <= budget;
    if show_fail {
        metrics_w = crate::row_width([metrics_w, sep_w, fail_w])?;
    }
    let show_reused = reused_w > 0 && crate::row_width([metrics_w, sep_w, reused_w, min_bar])? <= budget;
    if show_reused {
        metrics_w = crate::row_width([metrics_w, sep_w, reused_w])?;
    }
    let show_run = run_w > 0 && crate::row_width([metrics_w, sep_w, run_w, min_bar])? <= budget;
    if show_run {
        metrics_w = crate::row_width([metrics_w, sep_w, run_w])?;
    }
    let show_nc = nc_w > 0 && crate::row_width([metrics_w, sep_w, nc_w, min_bar])? <= budget;
    if show_nc {
        metrics_w = crate::row_width([metrics_w, sep_w, nc_w])?;
    }

    let bar_cells = budget.saturating_sub(metrics_w).min(28);
    let eighths = bar_eighths(snap.done_tests(), snap.total_tests, 100, snap.running_count > 0, bar_cells);

    row.write_plain(" ")?;
    write_progress_bar(row, terminal, frame.unicode, eighths, bar_cells, snap.failed > 0 || snap.not_run > 0)?;
    row.write_plain("  ")?;
    row.write_painted(terminal, Token::Number, counts.as_str())?;
    if show_pass {
        row.write_painted(terminal, Token::Dim, sep)?;
        row.write_painted(terminal, if snap.passed > 0 { Token::Success } else { Token::Dim }, pass_buf.as_str())?;
    }
    if show_fail {
        row.write_painted(terminal, Token::Dim, sep)?;
        row.write_painted(terminal, if snap.failed > 0 { Token::Failure } else { Token::Dim }, fail_buf.as_str())?;
    }
    if show_reused {
        row.write_painted(terminal, Token::Dim, sep)?;
        row.write_painted(terminal, Token::Path, reused_buf.as_str())?;
    }
    if show_run {
        row.write_painted(terminal, Token::Dim, sep)?;
        row.write_painted(terminal, Token::Warning, run_buf.as_str())?;
    }
    if show_nc {
        row.write_painted(terminal, Token::Dim, sep)?;
        row.write_painted(terminal, Token::Dim, nc_buf.as_str())?;
    }
    Ok(())
}

fn render_wide_body(
    row_idx: &mut usize,
    total_rows: usize,
    body_rows: usize,
    left_w: usize,
    budget: usize,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
    suite_order: &[u8],
    exec_order: &[u8],
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let divider = if frame.unicode { "│" } else { "|" };
    let data_rows = body_rows.saturating_sub(1);
    let suites = frame.snapshot.suites();
    let executing = frame.snapshot.executing();
    let recent = frame.snapshot.recent();
    let show_jit = should_show_jit_slot(frame.snapshot);
    let active_rows = usize::from(show_jit)
        .saturating_add(exec_order.len())
        // All untracked tests share one overflow row.
        .saturating_add(usize::from(frame.snapshot.extra_executing > 0))
        .max(1);
    // Reserve space for recent nextest-style completed rows below active executing rows when
    // vertical room permits, never crowding out live executing tests.
    let recent_start_row = if !recent.is_empty() && data_rows >= active_rows.saturating_add(3) {
        Some(active_rows.saturating_add(1))
    } else {
        None
    };
    let exec_data_rows = recent_start_row.unwrap_or(data_rows);

    for r in 0..body_rows {
        if *row_idx >= total_rows {
            break;
        }
        if *row_idx > 0 {
            out.write_str("\r\n")?;
        }
        {
            let mut left = RowWriter::new(out, left_w);
            if r == 0 {
                render_suites_header(&mut left, frame.snapshot, terminal)?;
            } else {
                render_suite_slot(&mut left, r.strict_sub(1), data_rows, suite_order, suites, frame, terminal)?;
            }
            left.pad_to(left_w)?;
        }
        {
            let mut mid = RowWriter::new(out, 1);
            mid.write_painted(terminal, Token::Dim, divider)?;
        }
        let right_w = budget.saturating_sub(crate::row_width([left_w, 1])?);
        {
            let mut right = RowWriter::new(out, right_w);
            if r == 0 {
                render_executing_header(&mut right, frame, terminal)?;
            } else if let Some(rec_start) = recent_start_row.filter(|&start| r.strict_sub(1) >= start) {
                let rel = r.strict_sub(1).strict_sub(rec_start);
                if rel == 0 {
                    render_recent_header(&mut right, recent.len(), terminal)?;
                } else if let Some(entry) = recent.get(rel.strict_sub(1)) {
                    render_recent_row(&mut right, entry, frame.unicode, terminal)?;
                }
            } else if recent_start_row.map_or(true, |rec_start| r.strict_sub(1) < rec_start.saturating_sub(1)) {
                render_executing_slot(&mut right, r.strict_sub(1), exec_data_rows, exec_order, executing, show_jit, frame, terminal)?;
            }
        }
        out.write_str("\x1b[K")?;
        *row_idx = row_idx.strict_add(1);
    }
    Ok(())
}

fn render_medium_body(
    row_idx: &mut usize,
    total_rows: usize,
    body_rows: usize,
    budget: usize,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
    suite_order: &[u8],
    exec_order: &[u8],
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let suites = frame.snapshot.suites();
    let executing = frame.snapshot.executing();
    let show_jit = should_show_jit_slot(frame.snapshot);

    let exec_rows = if body_rows <= 3 {
        body_rows
    } else {
        let share = (body_rows / 5).strict_mul(3).strict_add((body_rows % 5).strict_mul(3) / 5);
        share.max(3).min(body_rows.strict_sub(2))
    };
    let suite_rows = body_rows.saturating_sub(exec_rows);

    for r in 0..body_rows {
        if *row_idx >= total_rows {
            break;
        }
        if *row_idx > 0 {
            out.write_str("\r\n")?;
        }
        let mut row = RowWriter::new(out, budget);
        if r == 0 {
            render_executing_header(&mut row, frame, terminal)?;
        } else if r < exec_rows {
            render_executing_slot(&mut row, r.strict_sub(1), exec_rows.strict_sub(1), exec_order, executing, show_jit, frame, terminal)?;
        } else if r == exec_rows {
            render_suites_header(&mut row, frame.snapshot, terminal)?;
        } else {
            render_suite_slot(&mut row, r.strict_sub(exec_rows).strict_sub(1), suite_rows.strict_sub(1), suite_order, suites, frame, terminal)?;
        }
        out.write_str("\x1b[K")?;
        *row_idx = row_idx.strict_add(1);
    }
    Ok(())
}

fn should_show_jit_slot(snap: &TestTuiSnapshot) -> bool {
    snap.jit_active || (snap.running_count == 0 && (snap.jit_made > 0 || snap.jit_found > 0))
}

fn render_suites_header(row: &mut RowWriter<'_>, snap: &TestTuiSnapshot, terminal: &Terminal) -> fmt::Result {
    let total = usize::from(snap.suite_count).saturating_add(usize::from(snap.extra_suites));
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Emphasis, "SUITES")?;
    let mut tag = LineBuf::<16>::new();
    write!(tag, " ({total})")?;
    row.write_painted(terminal, Token::Dim, tag.as_str())
}

fn render_executing_header(row: &mut RowWriter<'_>, frame: &TestTuiFrame<'_>, terminal: &Terminal) -> fmt::Result {
    let active = frame.snapshot.running_count;
    let total = frame.effective_slots();
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Emphasis, "EXECUTING")?;
    let mut tag = LineBuf::<24>::new();
    write!(tag, " ({active}/{total})")?;
    row.write_painted(terminal, Token::Number, tag.as_str())
}

fn render_recent_header(row: &mut RowWriter<'_>, count: usize, terminal: &Terminal) -> fmt::Result {
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Emphasis, "RECENT")?;
    let mut tag = LineBuf::<16>::new();
    write!(tag, " ({count})")?;
    row.write_painted(terminal, Token::Dim, tag.as_str())
}

fn render_recent_row(
    row: &mut RowWriter<'_>,
    entry: &RecentTestRow,
    unicode: bool,
    terminal: &Terminal,
) -> fmt::Result {
    let (badge, badge_token, name_token) = entry.kind.style();
    let dur = format_duration(entry.duration_ms)?;
    row.write_plain(" ")?;
    row.write_painted(terminal, badge_token, badge)?;
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Dim, dur.as_str())?;
    let suite = entry.suite.as_str();
    let name = entry.name.as_str();
    if !suite.is_empty() && row.remaining() > 10 {
        row.write_plain(" ")?;
        let suite_w = str_cols(suite);
        if !name.is_empty() && crate::row_width([suite_w, 8])? <= row.remaining() {
            row.write_painted(terminal, Token::Waiting, suite)?;
            row.write_plain(" ")?;
            let rem = row.remaining();
            row.write_painted_trunc(terminal, name_token, name, rem, unicode)?;
        } else if !name.is_empty() {
            let rem = row.remaining();
            row.write_painted_trunc(terminal, name_token, name, rem, unicode)?;
        } else {
            let rem = row.remaining();
            row.write_painted_trunc(terminal, Token::Waiting, suite, rem, unicode)?;
        }
    } else if !name.is_empty() && row.remaining() > 2 {
        row.write_plain(" ")?;
        let rem = row.remaining();
        row.write_painted_trunc(terminal, name_token, name, rem, unicode)?;
    }
    Ok(())
}

fn render_suite_slot(
    row: &mut RowWriter<'_>,
    item_row: usize,
    data_rows: usize,
    order: &[u8],
    suites: &[SuiteRow],
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    if order.is_empty() {
        if item_row == 0 {
            row.write_plain(" ")?;
            row.write_painted(terminal, Token::Dim, "(discovering test suites)")?;
        }
        return Ok(());
    }
    let total_suites = order.len().saturating_add(usize::from(frame.snapshot.extra_suites));
    let overflow = total_suites > data_rows || frame.snapshot.extra_suites > 0;
    if overflow && item_row == order.len().min(data_rows.saturating_sub(1)) {
        let omitted = total_suites.saturating_sub(item_row);
        let mut msg = LineBuf::<32>::new();
        let dots = if frame.unicode { "…" } else { "..." };
        write!(msg, " {dots} +{omitted} more suites")?;
        return row.write_painted(terminal, Token::Dim, msg.as_str());
    }
    let Some(&idx) = order.get(item_row) else {
        return Ok(());
    };
    let Some(suite) = suites.get(usize::from(idx)) else {
        return Ok(());
    };
    render_suite_row(row, suite, frame, terminal)
}

fn render_suite_row(
    row: &mut RowWriter<'_>,
    suite: &SuiteRow,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let eff_ms = if suite.running > 0 {
        suite.elapsed_ms.saturating_add(frame.drift_ms)
    } else {
        suite.elapsed_ms
    };
    let glyph = suite.state.glyph(frame.unicode);
    let badge = suite.state.badge();
    let token = suite.state.token();

    let mut frac = LineBuf::<24>::new();
    write!(frac, "{}/{}", suite.done().min(suite.total), suite.total)?;
    let timer = format_timer(eff_ms)?;
    let mini_cells = 8usize;
    let frac_w = str_cols(frac.as_str());
    let badge_w = str_cols(badge);
    let timer_w = str_cols(timer.as_str());
    let show_timer = row.budget >= 48;
    let right_w = crate::row_width([mini_cells, 1, frac_w, 1, badge_w, if show_timer { timer_w.strict_add(1) } else { 0 }])?;
    let name_room = row.budget.saturating_sub(crate::row_width([right_w, 6])?);

    row.write_plain(" ")?;
    row.write_painted(terminal, token, glyph)?;
    row.write_plain(" ")?;
    row.write_painted_trunc(terminal, Token::Waiting, suite.name.as_str(), name_room.max(6), frame.unicode)?;

    let bar_start = row.budget.saturating_sub(crate::row_width([right_w, 1])?);
    if bar_start > row.used {
        row.pad_to(bar_start)?;
        let eighths = bar_eighths(suite.done(), suite.total, 100, suite.running > 0, mini_cells);
        write_progress_bar(row, terminal, frame.unicode, eighths, mini_cells, suite.failed > 0 || suite.not_run > 0)?;
        row.write_plain(" ")?;
        row.write_painted(terminal, Token::Number, frac.as_str())?;
        row.write_plain(" ")?;
        row.write_painted(terminal, token, badge)?;
        if show_timer {
            row.write_plain(" ")?;
            row.write_painted(terminal, Token::Dim, timer.as_str())?;
        }
    }
    Ok(())
}

fn render_executing_slot(
    row: &mut RowWriter<'_>,
    item_row: usize,
    data_rows: usize,
    order: &[u8],
    executing: &[RunningTestSlot],
    show_jit: bool,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let jit_rows = usize::from(show_jit);
    let tracked = jit_rows.saturating_add(order.len());
    let total_items = tracked.saturating_add(usize::from(frame.snapshot.extra_executing));
    if total_items == 0 {
        if item_row == 0 {
            row.write_plain(" ")?;
            row.write_painted(terminal, Token::Dim, "(idle)")?;
        }
        return Ok(());
    }
    if show_jit && item_row == 0 {
        return render_jit_row(row, frame, terminal);
    }
    let overflow = total_items > data_rows || frame.snapshot.extra_executing > 0;
    if overflow && item_row == tracked.min(data_rows.saturating_sub(1)) {
        let omitted = total_items.saturating_sub(item_row);
        let mut msg = LineBuf::<36>::new();
        let dots = if frame.unicode { "…" } else { "..." };
        write!(msg, " {dots} +{omitted} more executing")?;
        return row.write_painted(terminal, Token::Dim, msg.as_str());
    }
    let exec_pos = item_row.saturating_sub(jit_rows);
    let Some(&idx) = order.get(exec_pos) else {
        return Ok(());
    };
    let Some(slot) = executing.get(usize::from(idx)) else {
        return Ok(());
    };
    render_running_test_row(row, slot, frame, terminal)
}

fn render_jit_row(row: &mut RowWriter<'_>, frame: &TestTuiFrame<'_>, terminal: &Terminal) -> fmt::Result {
    let snap = frame.snapshot;
    let sep = if frame.unicode { " · " } else { " - " };
    let loading_only = snap.jit_made == 0 && snap.jit_found > 0;
    let (tag, tag_token) = if loading_only {
        ("[cache] ", Token::Path)
    } else {
        ("[jit] ", Token::Warning)
    };
    let mut detail = LineBuf::<96>::new();
    let label = snap.jit_phase_label();
    match (snap.jit_made, snap.jit_found) {
        (0, 0) => write!(detail, "{label}")?,
        (0, found) => write!(detail, "{label}{sep}{found} found")?,
        (made, 0) => write!(detail, "{label}{sep}{made} made")?,
        (made, found) => write!(detail, "{label}{sep}{made} made, {found} found")?,
    }
    let sym = snap.jit_symbol.as_str();
    let timer = format_timer(frame.elapsed_ms)?;
    let timer_w = str_cols(timer.as_str());

    row.write_plain(" ")?;
    row.write_painted(terminal, tag_token, tag)?;

    let content_room = row.remaining().saturating_sub(crate::row_width([timer_w, 2])?);
    let detail_w = str_cols(detail.as_str());
    if !sym.is_empty() && crate::row_width([detail_w, str_cols(sep), 8])? <= content_room {
        row.write_painted(terminal, Token::Emphasis, detail.as_str())?;
        row.write_painted(terminal, Token::Dim, sep)?;
        let sym_room = content_room.saturating_sub(crate::row_width([detail_w, str_cols(sep)])?);
        row.write_painted_trunc(terminal, Token::Code, sym, sym_room, frame.unicode)?;
    } else {
        row.write_painted_trunc(terminal, Token::Emphasis, detail.as_str(), content_room, frame.unicode)?;
    }

    let timer_col = row.budget.saturating_sub(timer_w);
    if timer_col > row.used {
        row.pad_to(timer_col)?;
        row.write_painted(terminal, Token::Dim, timer.as_str())?;
    }
    Ok(())
}

fn render_running_test_row(
    row: &mut RowWriter<'_>,
    slot: &RunningTestSlot,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let eff_ms = slot.elapsed_ms.saturating_add(frame.drift_ms);
    let timer = format_timer(eff_ms)?;
    let mut dur_label = LineBuf::<24>::new();
    if eff_ms >= SLOW_TEST_WARN_MS {
        write!(dur_label, "slow {}", timer.as_str())?;
    } else {
        write!(dur_label, "{}", timer.as_str())?;
    }
    let dur_w = str_cols(dur_label.as_str());
    let heat = test_elapsed_heat_token(eff_ms);
    let sep = if frame.unicode { " · " } else { " - " };

    match slot.kind {
        RunningSlotKind::Jit { made, found } => {
            let loading_only = made == 0 && found > 0;
            let (tag, tag_token) = if loading_only { ("[cache] ", Token::Path) } else { ("[jit] ", Token::Warning) };
            // Longest suffix is two separators, "loading cached", a u32 and " found".
            let mut body = LineBuf::<{ SUITE_NAME_BYTES + 38 }>::new();
            if !slot.suite.is_empty() {
                write!(body, "{}{sep}", slot.suite)?;
            }
            if loading_only {
                write!(body, "loading cached{sep}{found} found")?;
            } else if found > 0 {
                write!(body, "{made} made, {found} found")?;
            } else {
                write!(body, "{made} made")?;
            }
            row.write_plain(" ")?;
            row.write_painted(terminal, tag_token, tag)?;
            let room = row.remaining().saturating_sub(crate::row_width([dur_w, 2])?);
            row.write_painted_trunc(terminal, Token::Code, body.as_str(), room, frame.unicode)?;
        }
        RunningSlotKind::Test => {
            let glyph = if frame.unicode { "▶ " } else { "> " };
            let glyph_token = if eff_ms >= SLOW_TEST_WARN_MS { Token::Warning } else { Token::Running };
            row.write_plain(" ")?;
            row.write_painted(terminal, glyph_token, glyph)?;
            let room = row.remaining().saturating_sub(crate::row_width([dur_w, 2])?);
            let suite = slot.suite.as_str();
            let name = slot.name.as_str();
            if !suite.is_empty() && !name.is_empty() {
                let suite_w = str_cols(suite);
                let sep_w = str_cols(sep);
                if crate::row_width([suite_w, sep_w, 6])? <= room {
                    row.write_painted(terminal, Token::Waiting, suite)?;
                    row.write_painted(terminal, Token::Dim, sep)?;
                    let name_room = room.saturating_sub(crate::row_width([suite_w, sep_w])?);
                    row.write_painted_trunc(terminal, Token::Running, name, name_room, frame.unicode)?;
                } else {
                    row.write_painted_trunc(terminal, Token::Running, name, room, frame.unicode)?;
                }
            } else {
                let text = if !name.is_empty() { name } else { suite };
                row.write_painted_trunc(terminal, Token::Running, text, room, frame.unicode)?;
            }
        }
    }

    let timer_col = row.budget.saturating_sub(dur_w);
    if timer_col > row.used {
        row.pad_to(timer_col)?;
        row.write_painted(terminal, heat, dur_label.as_str())?;
    }
    Ok(())
}

fn render_failures_strip(
    row: &mut RowWriter<'_>,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let total_fail = usize::from(snap.failure_count).saturating_add(usize::from(snap.extra_failures));
    let mut head = LineBuf::<24>::new();
    write!(head, "FAILED ({total_fail}): ")?;
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Failure, head.as_str())?;

    let failures = snap.failures();
    for (i, f) in failures.iter().enumerate() {
        if i > 0 {
            if row.remaining() < 8 {
                break;
            }
            row.write_painted(terminal, Token::Dim, ", ")?;
        }
        let mut entry = LineBuf::<{ SUITE_NAME_BYTES + TEST_NAME_BYTES + FAIL_REASON_BYTES + 4 }>::new();
        if !f.suite.is_empty() && !f.name.as_str().starts_with(f.suite.as_str()) {
            write!(entry, "{}/{}", f.suite, f.name)?;
        } else {
            write!(entry, "{}", f.name)?;
        }
        if !f.reason.is_empty() && i == 0 {
            write!(entry, " ({})", f.reason)?;
        }
        let rem = row.remaining();
        if i == 0 {
            row.write_painted_trunc(terminal, Token::Failure, entry.as_str(), rem, frame.unicode)?;
        } else if str_cols(entry.as_str()) <= rem {
            row.write_painted(terminal, Token::Failure, entry.as_str())?;
        } else {
            let left = total_fail.saturating_sub(i);
            let mut more = LineBuf::<20>::new();
            write!(more, "+{left} more")?;
            if row.remaining() >= str_cols(more.as_str()) {
                row.write_painted(terminal, Token::Dim, more.as_str())?;
            }
            break;
        }
    }
    Ok(())
}

fn render_footer_row(
    row: &mut RowWriter<'_>,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let sep = if frame.unicode { " · " } else { " - " };
    let hint = "Ctrl-C to cancel";
    let hint_w = str_cols(hint);

    row.write_plain(" ")?;
    let mut wrote_any = false;
    if snap.jit_made > 0 || snap.jit_found > 0 {
        let mut jit = LineBuf::<64>::new();
        if snap.jit_made == 0 {
            write!(jit, "loading cached{sep}{} found", snap.jit_found)?;
        } else if snap.jit_found > 0 {
            write!(jit, "compiling{sep}{} made, {} found", snap.jit_made, snap.jit_found)?;
        } else {
            write!(jit, "compiling{sep}{} made", snap.jit_made)?;
        }
        let room = row.remaining().saturating_sub(crate::row_width([hint_w, 4])?);
        row.write_painted_trunc(terminal, Token::Dim, jit.as_str(), room, frame.unicode)?;
        wrote_any = true;
    }
    if snap.not_cached > 0 {
        let mut nc = LineBuf::<48>::new();
        write!(
            nc,
            "{} {} not cached",
            snap.not_cached,
            if snap.not_cached == 1 { "test" } else { "tests" }
        )?;
        let needed = crate::row_width([str_cols(nc.as_str()), if wrote_any { str_cols(sep) } else { 0 }])?;
        if crate::row_width([needed, hint_w, 3])? <= row.remaining() {
            if wrote_any {
                row.write_painted(terminal, Token::Dim, sep)?;
            }
            row.write_painted(terminal, Token::Dim, nc.as_str())?;
            wrote_any = true;
        }
    }
    if !wrote_any {
        let room = row.remaining().saturating_sub(crate::row_width([hint_w, 4])?);
        row.write_painted_trunc(terminal, Token::Dim, "running test suites", room, frame.unicode)?;
    }

    let hint_col = row.budget.saturating_sub(hint_w);
    if hint_col.saturating_sub(row.used) >= 2 {
        row.pad_to(hint_col)?;
        row.write_painted(terminal, Token::Dim, hint)?;
    }
    Ok(())
}

fn render_compact_executing_line(
    row: &mut RowWriter<'_>,
    frame: &TestTuiFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let executing = frame.snapshot.executing();
    if let Some(first) = executing.first() {
        render_running_test_row(row, first, frame, terminal)
    } else {
        render_jit_row(row, frame, terminal)
    }
}

#[cfg(test)]
mod tests {
    use blaze_report::{
        Caps as ReportCaps,
        palette::{Depth, Ground, Token},
        terminal::Terminal,
    };
    use blaze_sim::{Config as SimConfig, check};

    use super::*;
    use crate::dashboard_tests::strip_escapes;

    const ENCODED_CAP: usize = 65_536;

    fn rich_terminal(progress: bool) -> Terminal {
        Terminal {
            caps: ReportCaps { color: true, links: false, width: Some(140) },
            progress,
            tmux: false,
            colors: Depth::True,
            ground: Ground::Dark,
            ..Terminal::PIPE
        }
    }

    fn sample_tui(cols: u16, rows: u16, unicode: bool) -> TestTui {
        let mut tui = TestTui::new(TestTuiOpts {
            caps: Caps { live: true, cols, rows, unicode },
            worker_slots: 18,
            target: "ripgrep",
        });
        let s0 = tui.register_suite("ripgrep/bin/rg", 85);
        let s1 = tui.register_suite("ripgrep/test:integration", 120);
        let s2 = tui.register_suite("grep-regex/lib", 90);
        let s3 = tui.register_suite("grep-searcher/lib", 60);

        tui.seed_suite_counts(s1, 120, 0);
        tui.seed_suite_counts(s2, 40, 0);

        tui.test_started(100, s0, "flags::defs::test_word_regexp");
        tui.test_started(100, s0, "search::test_slow_pcre2_multiline");
        tui.test_started(200, s2, "matcher::test_unicode_word_boundary");
        tui.test_started(250, s3, "searcher::test_binary_detection");

        tui.test_finished(180, s0, "flags::defs::test_word_regexp", TestOutcome::Pass { duration_ms: 80, not_cached: true });
        tui.test_started(190, s0, "flags::parse::test_glob_override");
        tui.test_finished(
            400,
            s3,
            "searcher::test_binary_detection",
            TestOutcome::Fail { duration_ms: 150, reason: "panicked at src/searcher.rs:42" },
        );
        tui.jit_resolving(500, Some("ripgrep::flags::parse::Parser::parse"));
        for _ in 0..412 {
            tui.jit_answered(500, false);
        }
        tui
    }

    #[test]
    fn wide_140x24_and_narrow_60x18_clamp_every_row_and_show_live_state() {
        let term = rich_terminal(true);
        for (cols, rows) in [(140u16, 24u16), (60u16, 18u16)] {
            let mut tui = sample_tui(cols, rows, true);
            // Advance past 5.5s so `search::test_slow_pcre2_multiline` crosses the 5s slow threshold!
            let action = tui.frame(5_600).expect("frame at 5.6s");
            assert!(matches!(action, TestTuiAction::EnterAltScreen(_)));

            let mut raw = LineBuf::<ENCODED_CAP>::new();
            encode_test_tui_action(&action, &term, &mut raw).expect("encode fits");
            let raw_str = raw.as_str();

            // Balanced sync updates, autowrap off/on, EL-only (zero \x1b[2J), OSC 9;4 Error state (since 1 failed).
            assert!(raw_str.starts_with("\x1b[?2026h\x1b[?1049h"));
            assert_eq!(raw_str.matches("\x1b[?2026h").count(), 1);
            assert_eq!(raw_str.matches("\x1b[?2026l").count(), 1);
            assert!(!raw_str.contains("\x1b[2J"), "ED \\x1b[2J is forbidden");
            assert!(raw_str.contains("\x1b]9;4;2;"), "expected OSC 9;4 error bar when a test failed: {raw_str:?}");
            // Amber slow-test highlight SGR appears for > 5s test.
            assert!(raw_str.contains(term.sgr(Token::Warning)), "missing amber slow highlight");

            let plain = strip_escapes(raw_str);
            let mut row_count = 0usize;
            for (idx, line) in plain.as_str().split("\r\n").enumerate() {
                let w = blaze_unicode::str_width(line);
                assert!(w < usize::from(cols), "{cols}x{rows} row {idx} width {w} >= {cols}: {line:?}");
                row_count += 1;
            }
            assert_eq!(row_count, usize::from(rows));

            let text = plain.as_str();
            assert!(text.contains("blaze test ripgrep"), "missing title: {text}");
            assert!(text.contains("SUITES (4)"), "missing suites header: {text}");
            assert!(text.contains("EXECUTING (3/18)"), "missing executing header: {text}");
            assert!(text.contains("loading cached"), "made==0 && found>0 must say loading cached, not compiling: {text}");
            assert!(!text.contains("compiling"), "must NOT say compiling when made==0: {text}");
            assert!(text.contains("FAILED (1):"), "missing live failure preview: {text}");
            assert!(text.contains("slow 5.5s"), "missing >5s slow duration highlight: {text}");

            // Finished test `flags::defs::test_word_regexp` must have cleared from EXECUTING!
            // In Wide mode it appears only in the RECENT completed section with a PASS badge.
            for line in text.split("\r\n") {
                if line.contains("▶ ") {
                    assert!(
                        !line.contains("test_word_regexp"),
                        "finished test leaked in EXECUTING row: {line:?}"
                    );
                }
            }
            if cols >= 100 {
                assert!(text.contains("RECENT (2)"), "missing RECENT header in Wide mode: {text}");
                assert!(text.contains("PASS [ 0.080s]"), "missing nextest PASS row in Wide mode: {text}");
                assert!(text.contains("FAIL [ 0.150s]"), "missing nextest FAIL row in Wide mode: {text}");
            }

            // Clean exit restores primary screen and clears OSC 9;4.
            let exit = tui.finish().expect("exit action");
            assert_eq!(exit, TestTuiAction::LeaveAltScreen);
            let mut exit_raw = LineBuf::<256>::new();
            encode_test_tui_action(&exit, &term, &mut exit_raw).expect("exit encode");
            assert_eq!(exit_raw.as_str(), "\x1b[?25h\x1b[?7h\x1b[?1049l\x1b]9;4;0\x07");
        }
    }

    #[test]
    fn tall_panes_count_untracked_rows_once_and_keep_recent_results() {
        let mut snap = TestTuiSnapshot::EMPTY;
        for _ in 0..=MAX_SUITES {
            snap.push_suite(SuiteRow::new("suite", 1));
        }
        for _ in 0..MAX_RUNNING_TESTS + 25 {
            snap.push_executing(RunningTestSlot::test(0, "suite", "界", 0, 0));
        }
        snap.running_count = 89;
        snap.push_recent(RecentTestRow::new(CompletedTestKind::Pass, "suite", "done", 1));
        let frame = TestTuiFrame {
            snapshot: &snap,
            elapsed_ms: 500,
            drift_ms: 0,
            prev_inline_rows: 0,
            cols: 140,
            rows: 80,
            unicode: true,
        };
        let mut raw = LineBuf::<ENCODED_CAP>::new();
        encode_test_tui_frame(&frame, &Terminal::PIPE, &mut raw).expect("fits");
        let text = raw.as_str();
        assert_eq!(text.matches("+1 more suites").count(), 1);
        assert_eq!(text.matches("+25 more executing").count(), 1);
        assert!(text.contains("RECENT (1)"));
        assert!(text.contains("done"));
    }

    #[test]
    fn long_test_names_finish_out_of_order_across_a_utf8_cut() {
        use core::fmt::Write;

        let mut tui = TestTui::new(TestTuiOpts { caps: Caps::PIPE, worker_slots: 2, target: "unit" });
        let suite = tui.register_suite("unit", 2);
        let mut a = LineBuf::<160>::new();
        let mut b = LineBuf::<160>::new();
        for _ in 1..TEST_NAME_BYTES {
            a.write_char('x').expect("prefix fits");
            b.write_char('x').expect("prefix fits");
        }
        a.write_str("界::a").expect("suffix fits");
        b.write_str("界::b").expect("suffix fits");
        tui.test_started(10, suite, a.as_str());
        tui.test_started(15, suite, b.as_str());
        tui.test_finished(40, suite, b.as_str(), TestOutcome::Fail { duration_ms: 0, reason: "failed" });
        assert_eq!(tui.snapshot().executing()[0].started_at_ms, 10);
        assert_eq!(tui.snapshot().failures()[0].duration_ms, 25);
        tui.test_finished(60, suite, a.as_str(), TestOutcome::Pass { duration_ms: 42, not_cached: false });
        assert_eq!(tui.snapshot().recent()[0].duration_ms, 42);
        assert!(tui.snapshot().executing().is_empty());
        assert_eq!(tui.snapshot().running_count, 0);
        assert_eq!(tui.snapshot().suites()[0].running, 0);
    }

    #[test]
    fn tiny_resize_clears_drawn_state_once_and_allows_resume() {
        let mut tui = sample_tui(140, 24, true);
        assert!(matches!(tui.frame(500), Some(TestTuiAction::EnterAltScreen(_))));
        tui.resize(1, 1);
        assert_eq!(tui.frame(501), Some(TestTuiAction::LeaveAltScreen));
        assert_eq!(tui.frame(502), None);
        tui.resize(40, 10);
        assert!(matches!(tui.frame(503), Some(TestTuiAction::DrawInline { .. })));
        tui.resize(40, 0);
        assert!(matches!(tui.frame(504), Some(TestTuiAction::EraseInline { .. })));
        assert_eq!(tui.finish(), None);
    }

    #[test]
    fn fast_exit_under_150ms_and_off_tty_emit_zero_escapes() {
        // Fast run < 150ms -> zero frames, zero exit escape.
        let mut fast = TestTui::new(TestTuiOpts {
            caps: Caps { live: true, cols: 140, rows: 30, unicode: true },
            worker_slots: 8,
            target: "ripgrep",
        });
        let s0 = fast.register_suite("ripgrep/bin/rg", 10);
        fast.seed_suite_counts(s0, 9, 0);
        fast.test_started(10, s0, "fast_test");
        fast.test_finished(45, s0, "fast_test", TestOutcome::Pass { duration_ms: 35, not_cached: false });
        for t in [0u64, 15, 75, 149] {
            assert_eq!(fast.frame(t), None, "must not draw before 150ms (t={t})");
        }
        assert_eq!(fast.finish(), None, "fast exit < 150ms must emit zero teardown escapes");

        // Off-TTY (`Caps::PIPE`) -> zero frames at any time.
        let mut pipe = TestTui::new(TestTuiOpts {
            caps: Caps::PIPE,
            worker_slots: 8,
            target: "ripgrep",
        });
        let s0 = pipe.register_suite("ripgrep/bin/rg", 10);
        pipe.test_started(0, s0, "test_a");
        for t in [0u64, 200, 1_000, 10_000] {
            assert_eq!(pipe.frame(t), None, "Caps::PIPE must never emit a frame at {t}ms");
        }
        assert_eq!(pipe.finish(), None);
    }

    #[test]
    fn jit_label_switches_honestly_between_loading_cached_and_compiling() {
        let mut tui = TestTui::new(TestTuiOpts {
            caps: Caps { live: true, cols: 120, rows: 20, unicode: true },
            worker_slots: 8,
            target: "ripgrep",
        });
        tui.register_suite("ripgrep/bin/rg", 10);
        tui.jit_resolving(100, Some("rg::main"));
        tui.jit_answered(100, false); // found=1, made=0
        assert_eq!(tui.snapshot().jit_phase_label(), "loading cached");
        tui.jit_answered(150, true); // found=1, made=1
        assert_eq!(tui.snapshot().jit_phase_label(), "compiling");
    }

    #[test]
    fn nextest_completed_row_and_summary_emit_colors_on_tty_and_zero_escapes_on_pipe() {
        let pass_row = CompletedTestRow {
            kind: CompletedTestKind::Pass,
            suite: "ripgrep::bin/rg",
            name: "flags::defs::test_word_regexp",
            duration_ms: 21,
        };
        let mut plain = LineBuf::<256>::new();
        format_completed_test_line(&pass_row, &Terminal::PIPE, &mut plain).expect("fit");
        assert_eq!(plain.as_str(), "  PASS [ 0.021s] ripgrep::bin/rg flags::defs::test_word_regexp\n");
        assert!(!plain.as_str().contains('\x1b'));

        let mut colored = LineBuf::<512>::new();
        format_completed_test_line(&pass_row, &rich_terminal(false), &mut colored).expect("fit");
        assert!(colored.as_str().contains('\x1b'));
        assert_eq!(strip_escapes(colored.as_str()).as_str(), plain.as_str());

        let mut sum_plain = LineBuf::<256>::new();
        format_test_summary_line(1_283, 495, 0, 0, 0, 0, &Terminal::PIPE, &mut sum_plain).expect("fit");
        assert_eq!(sum_plain.as_str(), "Summary [ 1.283s] 495 tests run: 495 passed, 0 failed\n");
    }

    #[test]
    fn blaze_sim_property_width_clamping_and_lifecycle_invariants() {
        check(SimConfig::cases(120), |tape| {
            let cols = u16::try_from(tape.int_in(40..=180, "cols")).unwrap_or(80);
            let rows = u16::try_from(tape.int_in(8..=45, "rows")).unwrap_or(24);
            let unicode = tape.bool("unicode");
            let color = tape.bool("color");
            let slots = u16::try_from(tape.int_in(1..=24, "slots")).unwrap_or(8);

            let term = if color { rich_terminal(true) } else { Terminal::PIPE };
            let mut tui = TestTui::new(TestTuiOpts {
                caps: Caps { live: true, cols, rows, unicode },
                worker_slots: slots,
                target: "workspace_αβγ",
            });

            let suite_n = usize::try_from(tape.int_in(1..=6, "suites")).unwrap_or(2);
            let suite_names = [
                "ripgrep/bin/rg",
                "ripgrep/test:integration",
                "grep-regex/lib",
                "grep-searcher/lib",
                "ignore/lib",
                "globset/lib",
            ];
            let test_names = [
                "flags::defs::test_word_regexp",
                "search::multiline::test_unicode_日本語_pattern",
                "matcher::test_case_insensitive",
                "walk::test_gitignore_override_very_long_test_identifier_name",
            ];
            for i in 0..suite_n {
                let total = u32::try_from(tape.int_in(1..=40, "suite_total")).unwrap_or(5);
                let idx = tui.register_suite(suite_names[i], total);
                let reused = u32::try_from(tape.below(u64::from(total) + 1, "reused")).unwrap_or(0);
                tui.seed_suite_counts(idx, reused, 0);
            }

            let mut now_ms = 0u64;
            let steps = usize::try_from(tape.int_in(4..=24, "steps")).unwrap_or(8);
            for _ in 0..steps {
                let dt = tape.int_in(20..=2_000, "dt_ms");
                now_ms = now_ms.saturating_add(dt);
                let op = tape.below(4, "op");
                let suites = u64::try_from(suite_n).expect("suite count fits in u64");
                let tests = u64::try_from(test_names.len()).expect("test name count fits in u64");
                let s_idx = u8::try_from(tape.below(suites, "suite_idx")).unwrap_or(0);
                let t_name = test_names[usize::try_from(tape.below(tests, "test_idx")).unwrap_or(0)];
                match op {
                    0 => tui.test_started(now_ms, s_idx, t_name),
                    1 => {
                        let not_cached = tape.bool("not_cached");
                        tui.test_finished(now_ms, s_idx, t_name, TestOutcome::Pass { duration_ms: dt, not_cached });
                    }
                    2 => {
                        tui.test_finished(now_ms, s_idx, t_name, TestOutcome::Fail { duration_ms: dt, reason: "assertion failed" });
                    }
                    _ => {
                        tui.jit_resolving(now_ms, Some("ripgrep::flags::parse"));
                        tui.jit_answered(now_ms, tape.bool("jit_made"));
                    }
                }
                if let Some(action) = tui.frame(now_ms) {
                    let mut raw = LineBuf::<ENCODED_CAP>::new();
                    encode_test_tui_action(&action, &term, &mut raw).expect("encode fits");
                    let raw_str = raw.as_str();
                    assert!(!raw_str.contains("\x1b[2J"), "forbidden ED \\x1b[2J at {cols}x{rows}");
                    let plain = strip_escapes(raw_str);
                    for (r_idx, line) in plain.as_str().split("\r\n").enumerate() {
                        let visible = line.trim_matches('\r');
                        let w = blaze_unicode::str_width(visible);
                        assert!(
                            w < usize::from(cols),
                            "row {r_idx} overflowed width {cols}: got {w} cols: {visible:?}"
                        );
                    }
                }
            }
            if let Some(exit) = tui.finish() {
                let mut raw = LineBuf::<256>::new();
                encode_test_tui_action(&exit, &term, &mut raw).expect("exit encode fits");
                if term.progress {
                    assert!(raw.as_str().contains("\x1b]9;4;0\x07"), "exit did not clear OSC 9;4");
                }
            }
        });
    }

    #[test]
    fn test_tui_renders_shared_core_meter_for_1_to_128_cores_without_overflow() {
        let term = rich_terminal(true);
        for core_count in [1usize, 8, 18, 64, 128] {
            let mut loads = [0u8; crate::MAX_CORES];
            for (i, slot) in loads.iter_mut().take(core_count).enumerate() {
                *slot = u8::try_from((i * 17 + 11) % 101).unwrap_or(50);
            }
            let util = CoreUtilization::from_os_pct(&loads[..core_count]);

            for cols in [60u16, 80, 100, 140] {
                let mut tui = sample_tui(cols, 24, true);
                tui.set_core_utilization(util);
                let action = tui.frame(600).expect("frame at 600ms");
                let mut raw = LineBuf::<ENCODED_CAP>::new();
                encode_test_tui_action(&action, &term, &mut raw).expect("fits");
                assert!(!raw.as_str().contains("\x1b[2J"));
                let plain = strip_escapes(raw.as_str());
                let mut row_count = 0usize;
                for (r_idx, line) in plain.as_str().split("\r\n").enumerate() {
                    let w = blaze_unicode::str_width(line);
                    assert!(
                        w < usize::from(cols),
                        "test_tui cores={core_count} cols={cols} row {r_idx} overflow {w}: {line:?}"
                    );
                    row_count += 1;
                }
                assert_eq!(row_count, 24);
                let core_row = plain.as_str().split("\r\n").nth(2).expect("core meter row");
                assert!(
                    core_row.contains("cores [") && core_row.contains('%'),
                    "test_tui cores={core_count} cols={cols} missing core meter: {core_row:?}"
                );
            }
        }
    }
}
