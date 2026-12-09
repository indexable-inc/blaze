//! Full-screen adaptive zero-dependency TUI dashboard (`#![no_std]`, zero allocations, sans-IO).
//!
//! Holds fixed-capacity snapshot data ([`DashboardSnapshot`]), the 24-bucket throughput ring and
//! sparkline generator ([`ThroughputRing`]), and the pure layout renderer ([`encode_dashboard`])
//! supporting:
//! - **Wide mode** (`cols >= 110 && rows >= 18`): 2-pane split (`CRATES & FRONTIER` | `WORKERS`),
//!   1 row per active worker with aligned `┬`/`│`/`┴` dividers.
//! - **Medium mode** (`60 <= cols < 110 && rows >= 14`, or `cols >= 110 && 14 <= rows < 18`):
//!   stacked single-column (~65% workers, ~35% crates).
//! - **Compact mode** (`cols < 60 || rows < 14`): handled by [`crate::RunStatus`] via the
//!   existing inline [`crate::StatusBlock`] without entering the alternate screen.
//!
//! Every rendered row strictly obeys `blaze_unicode::str_width(row) <= cols - 1` via
//! [`RowWriter`] and uses EL-only (`\x1b[K` / `\x1b[2K`) inside synchronized updates
//! (`\x1b[?2026h`..`\x1b[?2026l`), never emitting `\x1b[2J` (tmux-safe).

use core::fmt;
use core::fmt::Write as _;

use blaze_report::{palette::Token, terminal::Terminal};

use crate::core_meter::{CoreUtilization, write_core_meter};
use crate::run_line::{LineBuf, WorkKind};

/// Maximum build phases shown in the pipeline bar.
pub const MAX_PHASES: usize = 10;
/// Maximum crates (active + blocked frontier) kept in a [`DashboardSnapshot`].
pub const MAX_CRATES: usize = 24;
/// Maximum active worker lanes kept in a [`DashboardSnapshot`].
pub const MAX_WORKERS: usize = 64;
/// Maximum slowest items shown in the bottom strip.
pub const MAX_SLOWEST: usize = 8;
/// Number of throughput ring buckets (24 × 500 ms = 12 s history).
pub const THROUGHPUT_BUCKETS: usize = 24;
/// Width of one throughput bucket in milliseconds.
pub const THROUGHPUT_BUCKET_MS: u64 = 500;
/// Maximum UTF-8 bytes for a phase name.
pub const PHASE_NAME_BYTES: usize = 24;
/// Maximum UTF-8 bytes for a crate name.
pub const CRATE_NAME_BYTES: usize = 48;
/// Maximum UTF-8 bytes for a wait-reason target (`build.rs(...)` / `dep(...)`).
pub const WAIT_DETAIL_BYTES: usize = 48;
/// Maximum UTF-8 bytes for a worker task label.
pub const WORKER_LABEL_BYTES: usize = 96;
/// Maximum UTF-8 bytes for a slowest-item label.
pub const SLOW_LABEL_BYTES: usize = 64;
/// Maximum UTF-8 bytes for an optional live viewer URL.
pub const URL_BYTES: usize = 96;
/// Maximum UTF-8 bytes for an optional top root-cause hint.
pub const ROOT_CAUSE_BYTES: usize = 96;

/// Eight-level Unicode sparkline ramp (lowest to highest).
const SPARK_UNICODE: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
/// Five-level ASCII sparkline fallback ramp (`._-=#`).
const SPARK_ASCII: [char; 5] = ['.', '_', '-', '=', '#'];
/// 1/8th-block fractional bar glyphs (`1/8..=7/8`, index 0 unused/empty).
const SUBBLOCKS: [char; 8] = ['░', '▏', '▎', '▍', '▌', '▋', '▊', '▉'];
/// Braille spinner frames (80 ms per step).
const SPINNER: [&str; 10] = ["⠋ ", "⠙ ", "⠹ ", "⠸ ", "⠼ ", "⠴ ", "⠦ ", "⠧ ", "⠇ ", "⠏ "];

/// Stack-allocated UTF-8 string of at most `N` bytes (`N <= 255`), zero-padded so derived
/// `PartialEq`/`Eq` is exact.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FixedStr<const N: usize> {
    bytes: [u8; N],
    len: u8,
}

impl<const N: usize> FixedStr<N> {
    /// Empty string constant.
    pub const EMPTY: Self = Self { bytes: [0; N], len: 0 };

    /// Copies the longest valid UTF-8 prefix of `src` that fits in `N` bytes (capped at 255).
    pub fn new(src: &str) -> Self {
        let mut out = Self::EMPTY;
        let max = N.min(usize::from(u8::MAX));
        let mut take = src.len().min(max);
        while take > 0 && !src.is_char_boundary(take) {
            take -= 1;
        }
        if let (Some(dst), Some(input)) = (out.bytes.get_mut(..take), src.as_bytes().get(..take)) {
            dst.copy_from_slice(input);
            out.len = u8::try_from(take).unwrap_or(0);
        }
        out
    }

    /// Borrowed UTF-8 slice.
    pub fn as_str(&self) -> &str {
        self.bytes
            .get(..usize::from(self.len))
            .and_then(|slice| core::str::from_utf8(slice).ok())
            .unwrap_or("")
    }

    /// Whether zero bytes are stored.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl<const N: usize> Default for FixedStr<N> {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl<const N: usize> fmt::Display for FixedStr<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Lifecycle state of one build phase in the pipeline bar.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PhaseState {
    Done,
    Active,
    Blocked,
    Pending,
}

impl PhaseState {
    const fn glyph(self, unicode: bool) -> &'static str {
        match (self, unicode) {
            (PhaseState::Done, true) => "✓",
            (PhaseState::Active, true) => "▶",
            (PhaseState::Blocked, true) => "⚠",
            (PhaseState::Pending, true) => "◦",
            (PhaseState::Done, false) => "ok",
            (PhaseState::Active, false) => ">",
            (PhaseState::Blocked, false) => "!",
            (PhaseState::Pending, false) => ".",
        }
    }

    const fn token(self) -> Token {
        match self {
            PhaseState::Done => Token::Success,
            PhaseState::Active => Token::Running,
            PhaseState::Blocked => Token::Warning,
            PhaseState::Pending => Token::Dim,
        }
    }
}

/// Progress of one pipeline phase (`fetch`, `build.rs`, `names`, `bodies`, `codegen`, `link`...).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PhaseProgress {
    pub name: FixedStr<PHASE_NAME_BYTES>,
    pub state: PhaseState,
    pub done: u32,
    pub total: u32,
    pub elapsed_ms: u64,
}

impl PhaseProgress {
    pub const EMPTY: Self = Self {
        name: FixedStr::EMPTY,
        state: PhaseState::Pending,
        done: 0,
        total: 0,
        elapsed_ms: 0,
    };

    pub fn new(name: &str, state: PhaseState, done: u32, total: u32, elapsed_ms: u64) -> Self {
        Self { name: FixedStr::new(name), state, done, total, elapsed_ms }
    }
}

impl Default for PhaseProgress {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Why a frontier crate is waiting rather than actively compiling.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum WaitReason {
    /// Actively executing; not blocked.
    #[default]
    None,
    /// Blocked on an external `build.rs` script (`← build.rs(<name>)`).
    BuildScript(FixedStr<WAIT_DETAIL_BYTES>),
    /// Blocked on an upstream crate dependency (`← dep(<name>)`).
    Dep(FixedStr<WAIT_DETAIL_BYTES>),
    /// Blocked on a proc-macro crate (`← proc-mac(<name>)`).
    ProcMacro(FixedStr<WAIT_DETAIL_BYTES>),
    /// Blocked on fetching source (`← fetch(<name>)`).
    Fetch(FixedStr<WAIT_DETAIL_BYTES>),
}

impl WaitReason {
    pub fn build_script(detail: &str) -> Self {
        Self::BuildScript(FixedStr::new(detail))
    }

    pub fn dep(detail: &str) -> Self {
        Self::Dep(FixedStr::new(detail))
    }

    pub fn proc_macro(detail: &str) -> Self {
        Self::ProcMacro(FixedStr::new(detail))
    }

    pub fn fetch(detail: &str) -> Self {
        Self::Fetch(FixedStr::new(detail))
    }

    pub const fn is_blocked(&self) -> bool {
        !matches!(self, WaitReason::None)
    }
}

/// Progress or frontier wait state of one crate in the left pane.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrateProgress {
    pub name: FixedStr<CRATE_NAME_BYTES>,
    pub done: u32,
    pub total: u32,
    pub elapsed_ms: u64,
    pub active_workers: u16,
    pub wait: WaitReason,
}

impl CrateProgress {
    pub const EMPTY: Self = Self {
        name: FixedStr::EMPTY,
        done: 0,
        total: 0,
        elapsed_ms: 0,
        active_workers: 0,
        wait: WaitReason::None,
    };

    pub fn active(name: &str, done: u32, total: u32, elapsed_ms: u64, active_workers: u16) -> Self {
        Self {
            name: FixedStr::new(name),
            done,
            total,
            elapsed_ms,
            active_workers,
            wait: WaitReason::None,
        }
    }

    pub fn blocked(name: &str, elapsed_ms: u64, wait: WaitReason) -> Self {
        Self {
            name: FixedStr::new(name),
            done: 0,
            total: 0,
            elapsed_ms,
            active_workers: 0,
            wait,
        }
    }
}

impl Default for CrateProgress {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// One active worker lane shown in the right pane (or top stacked section in medium mode).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerLane {
    pub kind: WorkKind,
    pub crate_name: FixedStr<CRATE_NAME_BYTES>,
    pub label: FixedStr<WORKER_LABEL_BYTES>,
    pub elapsed_ms: u64,
}

impl WorkerLane {
    pub const EMPTY: Self = Self {
        kind: WorkKind::Blaze,
        crate_name: FixedStr::EMPTY,
        label: FixedStr::EMPTY,
        elapsed_ms: 0,
    };

    pub fn new(kind: WorkKind, crate_name: &str, label: &str, elapsed_ms: u64) -> Self {
        Self {
            kind,
            crate_name: FixedStr::new(crate_name),
            label: FixedStr::new(label),
            elapsed_ms,
        }
    }
}

impl Default for WorkerLane {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// One slowest completed or running item shown in the bottom strip.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlowItem {
    pub kind: WorkKind,
    pub label: FixedStr<SLOW_LABEL_BYTES>,
    pub elapsed_ms: u64,
}

impl SlowItem {
    pub const EMPTY: Self = Self { kind: WorkKind::Blaze, label: FixedStr::EMPTY, elapsed_ms: 0 };

    pub fn new(kind: WorkKind, label: &str, elapsed_ms: u64) -> Self {
        Self { kind, label: FixedStr::new(label), elapsed_ms }
    }
}

impl Default for SlowItem {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Fixed-capacity zero-allocation snapshot fed into [`crate::Step::Dashboard`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DashboardSnapshot {
    /// Concise active verb (`"checking"`, `"building"`, `"linking"`, `"testing"`).
    pub verb: &'static str,
    /// Snapshot elapsed time in milliseconds.
    pub elapsed_ms: u64,
    /// Completed work items so far.
    pub done: u32,
    /// Total planned work items so far.
    pub total: u32,
    /// Upper bound (`0..=100` percent) on rendered progress while downstream phases remain
    /// unplanned; `100` removes the cap.
    pub progress_cap: u8,
    /// Completed items satisfied from the cache/store.
    pub cached_count: u32,
    /// Currently active worker count.
    pub active_workers: u16,
    /// Total available worker threads/cores (`0` falls back to [`crate::Step::Workers`]).
    pub total_workers: u16,
    /// Current process RSS / memory footprint in bytes (`0` = omitted).
    pub rss_bytes: u64,
    /// Peak process RSS / memory footprint in bytes (`0` = omitted).
    pub peak_rss_bytes: u64,
    /// Pipeline phases (`0..=MAX_PHASES`).
    pub phases: [PhaseProgress; MAX_PHASES],
    pub phase_count: u8,
    /// Active and blocked frontier crates (`0..=MAX_CRATES`).
    pub crates: [CrateProgress; MAX_CRATES],
    pub crate_count: u8,
    /// Active worker lanes (`0..=MAX_WORKERS`).
    pub workers: [WorkerLane; MAX_WORKERS],
    pub worker_count: u8,
    /// Slowest items (`0..=MAX_SLOWEST`).
    pub slowest: [SlowItem; MAX_SLOWEST],
    pub slowest_count: u8,
    /// Diagnostic error count so far.
    pub errors: u32,
    /// Diagnostic warning count so far.
    pub warnings: u32,
    /// Optional live trace viewer URL (empty = omitted).
    pub viewer_url: FixedStr<URL_BYTES>,
    /// Optional top root-cause / stall hint (empty = omitted).
    pub top_root_cause: FixedStr<ROOT_CAUSE_BYTES>,
    /// Live per-core CPU and per-worker-slot utilization telemetry (`CoreUtilization::EMPTY` = omitted).
    pub core_util: CoreUtilization,
}

impl DashboardSnapshot {
    /// Empty snapshot with `progress_cap = 100` (uncapped).
    pub const EMPTY: Self = Self {
        verb: "building",
        elapsed_ms: 0,
        done: 0,
        total: 0,
        progress_cap: 100,
        cached_count: 0,
        active_workers: 0,
        total_workers: 0,
        rss_bytes: 0,
        peak_rss_bytes: 0,
        phases: [PhaseProgress::EMPTY; MAX_PHASES],
        phase_count: 0,
        crates: [CrateProgress::EMPTY; MAX_CRATES],
        crate_count: 0,
        workers: [WorkerLane::EMPTY; MAX_WORKERS],
        worker_count: 0,
        slowest: [SlowItem::EMPTY; MAX_SLOWEST],
        slowest_count: 0,
        errors: 0,
        warnings: 0,
        viewer_url: FixedStr::EMPTY,
        top_root_cause: FixedStr::EMPTY,
        core_util: CoreUtilization::EMPTY,
    };

    pub fn push_phase(&mut self, phase: PhaseProgress) -> bool {
        let idx = usize::from(self.phase_count);
        if let Some(slot) = self.phases.get_mut(idx) {
            *slot = phase;
            self.phase_count = self.phase_count.saturating_add(1);
            true
        } else {
            false
        }
    }

    pub fn push_crate(&mut self, item: CrateProgress) -> bool {
        let idx = usize::from(self.crate_count);
        if let Some(slot) = self.crates.get_mut(idx) {
            *slot = item;
            self.crate_count = self.crate_count.saturating_add(1);
            true
        } else {
            false
        }
    }

    pub fn push_worker(&mut self, worker: WorkerLane) -> bool {
        let idx = usize::from(self.worker_count);
        if let Some(slot) = self.workers.get_mut(idx) {
            *slot = worker;
            self.worker_count = self.worker_count.saturating_add(1);
            true
        } else {
            false
        }
    }

    pub fn push_slowest(&mut self, item: SlowItem) -> bool {
        let idx = usize::from(self.slowest_count);
        if let Some(slot) = self.slowest.get_mut(idx) {
            *slot = item;
            self.slowest_count = self.slowest_count.saturating_add(1);
            true
        } else {
            false
        }
    }

    pub fn set_viewer_url(&mut self, url: &str) {
        self.viewer_url = FixedStr::new(url);
    }

    pub fn set_top_root_cause(&mut self, hint: &str) {
        self.top_root_cause = FixedStr::new(hint);
    }

    pub fn phases(&self) -> &[PhaseProgress] {
        let len = usize::from(self.phase_count).min(MAX_PHASES);
        &self.phases[..len]
    }

    pub fn crates(&self) -> &[CrateProgress] {
        let len = usize::from(self.crate_count).min(MAX_CRATES);
        &self.crates[..len]
    }

    pub fn workers(&self) -> &[WorkerLane] {
        let len = usize::from(self.worker_count).min(MAX_WORKERS);
        &self.workers[..len]
    }

    pub fn slowest(&self) -> &[SlowItem] {
        let len = usize::from(self.slowest_count).min(MAX_SLOWEST);
        &self.slowest[..len]
    }

    pub fn viewer_url(&self) -> Option<&str> {
        let s = self.viewer_url.as_str();
        if s.is_empty() { None } else { Some(s) }
    }

    pub fn top_root_cause(&self) -> Option<&str> {
        let s = self.top_root_cause.as_str();
        if s.is_empty() { None } else { Some(s) }
    }
}

impl Default for DashboardSnapshot {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// 24-bucket throughput ring (500 ms per bucket = 12 s history), computing recent `items/s`
/// and rendering a deterministic 8-level Unicode (`▁▂▃▄▅▆▇█`) or 5-level ASCII (`._-=#`)
/// sparkline with zero allocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ThroughputRing {
    buckets: [u32; THROUGHPUT_BUCKETS],
    head: u8,
    last_bucket: u64,
    last_done: u32,
    initialized: bool,
    filled: u8,
}

impl ThroughputRing {
    pub const EMPTY: Self = Self {
        buckets: [0; THROUGHPUT_BUCKETS],
        head: 0,
        last_bucket: 0,
        last_done: 0,
        initialized: false,
        filled: 0,
    };

    pub const fn new() -> Self {
        Self::EMPTY
    }

    /// Records cumulative `done` items at `now_ms`.
    pub fn record(&mut self, now_ms: u64, done: u32) {
        let bucket = now_ms / THROUGHPUT_BUCKET_MS;
        if !self.initialized {
            self.initialized = true;
            self.last_bucket = bucket;
            self.head = 0;
            self.last_done = done;
            self.buckets = [0; THROUGHPUT_BUCKETS];
            if done > 0 {
                self.buckets[0] = done;
                self.filled = 1;
            } else {
                self.filled = 0;
            }
            return;
        }
        let delta = done.saturating_sub(self.last_done);
        if bucket > self.last_bucket {
            let steps = bucket - self.last_bucket;
            let capacity = u8::try_from(THROUGHPUT_BUCKETS).expect("throughput bucket count fits in u8");
            if steps >= u64::from(capacity) {
                self.buckets = [0; THROUGHPUT_BUCKETS];
                self.head = 0;
                self.filled = capacity;
            } else {
                for _ in 0..steps {
                    let next = (usize::from(self.head) + 1) % THROUGHPUT_BUCKETS;
                    self.head = u8::try_from(next).unwrap_or(0);
                    if let Some(slot) = self.buckets.get_mut(next) {
                        *slot = 0;
                    }
                    self.filled = self.filled.saturating_add(1).min(capacity);
                }
            }
            self.last_bucket = bucket;
        }
        if delta > 0 {
            if self.filled == 0 {
                self.filled = 1;
            }
            if let Some(slot) = self.buckets.get_mut(usize::from(self.head)) {
                *slot = slot.saturating_add(delta);
            }
        }
        self.last_done = done;
    }

    /// Advances the ring clock to `now_ms` without adding completed items so stalls decay
    /// cleanly and the sparkline scrolls forward.
    pub fn advance(&mut self, now_ms: u64) {
        if self.initialized {
            self.record(now_ms, self.last_done);
        }
    }

    /// Returns all 24 buckets in chronological order (oldest at index 0, newest at index 23).
    pub fn chronological(&self) -> [u32; THROUGHPUT_BUCKETS] {
        let mut out = [0u32; THROUGHPUT_BUCKETS];
        let head = usize::from(self.head);
        for (i, dst) in out.iter_mut().enumerate() {
            let src = (head + 1 + i) % THROUGHPUT_BUCKETS;
            *dst = self.buckets[src];
        }
        out
    }

    /// Recent throughput in tenths of items per second (over the last up to 6 buckets = 3 s).
    pub fn items_per_sec_x10(&self) -> u32 {
        if !self.initialized || self.filled == 0 {
            return 0;
        }
        let window = usize::from(self.filled).min(6);
        let ordered = self.chronological();
        let start = THROUGHPUT_BUCKETS - window;
        let mut sum = 0u64;
        for &count in &ordered[start..] {
            sum = sum.saturating_add(u64::from(count));
        }
        let window_ms = u64::try_from(window).expect("throughput window fits in u64").saturating_mul(THROUGHPUT_BUCKET_MS);
        u32::try_from(sum.saturating_mul(10_000) / window_ms).unwrap_or(u32::MAX)
    }

    /// Rounded recent throughput in integer items per second.
    pub fn items_per_sec(&self) -> u32 {
        self.items_per_sec_x10().saturating_add(5) / 10
    }

    /// Writes a deterministic `width`-cell sparkline (clamped to `THROUGHPUT_BUCKETS`) onto `out`.
    pub fn write_sparkline(&self, width: usize, unicode: bool, out: &mut dyn fmt::Write) -> fmt::Result {
        let n = width.min(THROUGHPUT_BUCKETS);
        if n == 0 {
            return Ok(());
        }
        let ordered = self.chronological();
        let slice = &ordered[THROUGHPUT_BUCKETS - n..];
        let mut max_val = 0u32;
        for &v in slice {
            if v > max_val {
                max_val = v;
            }
        }
        if unicode {
            write_spark_levels(slice, max_val, &SPARK_UNICODE, out)
        } else {
            write_spark_levels(slice, max_val, &SPARK_ASCII, out)
        }
    }
}

impl Default for ThroughputRing {
    fn default() -> Self {
        Self::EMPTY
    }
}

fn write_spark_levels(
    slice: &[u32],
    max_val: u32,
    levels: &[char],
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let last = levels.len().saturating_sub(1);
    let zero_ch = *levels.first().unwrap_or(&'.');
    for &v in slice {
        let ch = if max_val == 0 || v == 0 {
            zero_ch
        } else if last <= 1 {
            *levels.get(last).unwrap_or(&zero_ch)
        } else {
            // Map `1..=max_val` monotonically across `1..=last` so non-zero buckets stay
            // visually distinct from idle zero buckets.
            let span = u64::try_from(last - 1).expect("sparkline level count fits in u64");
            let scaled = u64::from(v).saturating_mul(span) / u64::from(max_val);
            let idx = 1usize.saturating_add(usize::try_from(scaled).unwrap_or(0)).min(last);
            *levels.get(idx).unwrap_or(&zero_ch)
        };
        out.write_char(ch)?;
    }
    Ok(())
}

/// Adaptive layout mode chosen from terminal dimensions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayoutMode {
    /// Two-pane split (`cols >= 110 && rows >= 18`): left crates/frontier, right workers.
    Wide,
    /// Stacked single-column (`cols >= 60 && rows >= 14`, below Wide).
    Medium,
    /// Inline fallback (`cols < 60 || rows < 14`): uses [`crate::StatusBlock`] without alt-screen.
    Compact,
}

impl LayoutMode {
    pub const fn for_size(cols: u16, rows: u16) -> Self {
        if cols >= 110 && rows >= 18 {
            Self::Wide
        } else if cols >= 60 && rows >= 14 {
            Self::Medium
        } else {
            Self::Compact
        }
    }

    pub const fn uses_alt_screen(self) -> bool {
        matches!(self, Self::Wide | Self::Medium)
    }

    /// Left pane width in Wide mode: `(cols * 42 / 100).clamp(38, 64)`.
    pub fn wide_left_width(cols: u16) -> usize {
        (usize::from(cols) * 42 / 100).clamp(38, 64)
    }
}

/// Full-screen adaptive dashboard frame ready for [`crate::encode_status`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DashboardFrame<'a> {
    pub command: &'static str,
    pub target: Option<&'a str>,
    pub snapshot: &'a DashboardSnapshot,
    pub throughput: &'a ThroughputRing,
    /// Live elapsed command time in milliseconds.
    pub elapsed_ms: u64,
    /// Drift since `snapshot` was recorded (added to active worker and crate timers).
    pub drift_ms: u64,
    /// Effective progress cap in `0..=100`.
    pub progress_cap: u8,
    /// Total worker pool size (`Step::Workers` or `snapshot.total_workers`).
    pub total_workers: u16,
    /// Inline rows previously drawn on the primary screen (erased before `\x1b[?1049h`).
    pub prev_inline_rows: u16,
    pub cols: u16,
    pub rows: u16,
    pub unicode: bool,
}

impl DashboardFrame<'_> {
    /// Layout mode selected for this frame's terminal dimensions.
    pub const fn layout(&self) -> LayoutMode {
        LayoutMode::for_size(self.cols, self.rows)
    }

    /// Effective total worker count (falling back to active count if total is unknown).
    pub const fn effective_total_workers(&self) -> u16 {
        if self.snapshot.total_workers > 0 {
            self.snapshot.total_workers
        } else if self.total_workers > 0 {
            self.total_workers
        } else {
            self.snapshot.active_workers
        }
    }

    /// Progress percentage (`0..=100`) respecting `progress_cap` and active-task holdback.
    pub fn progress_percent(&self) -> u8 {
        let total = self.snapshot.total;
        if total == 0 {
            return 0;
        }
        let done = self.snapshot.done.min(total);
        let mut pct = u8::try_from(u64::from(done).saturating_mul(100) / u64::from(total))
            .unwrap_or(100)
            .min(100);
        let cap = self.progress_cap.min(100);
        if pct > cap {
            pct = cap;
        }
        if self.snapshot.active_workers > 0 && done >= total && pct >= 100 {
            pct = 99;
        }
        pct
    }
}

/// Computes filled 1/8th-block units in `0..=(bar_cells * 8)` for a progress bar.
pub fn bar_eighths(done: u32, total: u32, cap_pct: u8, active: bool, bar_cells: usize) -> usize {
    if total == 0 || bar_cells == 0 {
        return 0;
    }
    let clamped = done.min(total);
    let total_eighths = u64::try_from(bar_cells).expect("bar width fits in u64").saturating_mul(8);
    let raw = u64::from(clamped).saturating_mul(total_eighths) / u64::from(total);
    let cap_eighths = u64::from(cap_pct.min(100)).saturating_mul(total_eighths) / 100;
    let mut out = raw.min(cap_eighths);
    if active && clamped >= total && out >= total_eighths {
        out = total_eighths.saturating_sub(1);
    }
    usize::try_from(out).unwrap_or(0)
}

/// Heat-color token for a worker/task elapsed duration:
/// `< 0.5s` -> `Dim`, `0.5s..2.0s` -> `Warning`, `>= 2.0s` -> `Failure`.
pub const fn elapsed_heat_token(elapsed_ms: u64) -> Token {
    if elapsed_ms < 500 {
        Token::Dim
    } else if elapsed_ms < 2_000 {
        Token::Warning
    } else {
        Token::Failure
    }
}

/// Structural row width guard: every visible character written through [`RowWriter`] is
/// guaranteed to fit strictly within `budget` (`<= cols - 1`) display columns, with control
/// characters stripped and SGR escapes balanced.
struct RowWriter<'a> {
    out: &'a mut dyn fmt::Write,
    budget: usize,
    used: usize,
}

impl<'a> RowWriter<'a> {
    fn new(out: &'a mut dyn fmt::Write, budget: usize) -> Self {
        Self { out, budget, used: 0 }
    }

    fn remaining(&self) -> usize {
        self.budget.saturating_sub(self.used)
    }

    fn write_plain(&mut self, text: &str) -> fmt::Result {
        for c in text.chars().filter(|c| !c.is_control()) {
            let w = blaze_unicode::char_width(c).unwrap_or(0);
            if self.used + w > self.budget {
                break;
            }
            self.out.write_char(c)?;
            self.used += w;
        }
        Ok(())
    }

    fn write_painted(&mut self, terminal: &Terminal, token: Token, text: &str) -> fmt::Result {
        let room = self.remaining();
        if room == 0 || text.is_empty() {
            return Ok(());
        }
        // Only emit SGR codes if the first non-control character fits.
        let has_any = text
            .chars()
            .find(|c| !c.is_control())
            .is_some_and(|c| blaze_unicode::char_width(c).unwrap_or(0) <= room);
        if !has_any {
            return Ok(());
        }
        let code = terminal.sgr(token);
        if !code.is_empty() {
            write!(self.out, "\x1b[{code}m")?;
        }
        self.write_plain(text)?;
        if !code.is_empty() {
            self.out.write_str("\x1b[0m")?;
        }
        Ok(())
    }

    fn write_painted_trunc(
        &mut self,
        terminal: &Terminal,
        token: Token,
        text: &str,
        max_cols: usize,
        unicode: bool,
    ) -> fmt::Result {
        let room = max_cols.min(self.remaining());
        if room == 0 || text.is_empty() {
            return Ok(());
        }
        let total_w = str_cols(text);
        if total_w <= room {
            return self.write_painted(terminal, token, text);
        }
        let ellipsis = if unicode { "…" } else { "..." };
        let ellipsis_w = str_cols(ellipsis);
        if room <= ellipsis_w {
            return self.write_painted_limit(terminal, token, text, room);
        }
        let keep = room - ellipsis_w;
        let code = terminal.sgr(token);
        if !code.is_empty() {
            write!(self.out, "\x1b[{code}m")?;
        }
        self.write_plain_limit(text, keep)?;
        self.write_plain(ellipsis)?;
        if !code.is_empty() {
            self.out.write_str("\x1b[0m")?;
        }
        Ok(())
    }

    fn write_plain_limit(&mut self, text: &str, max_cols: usize) -> fmt::Result {
        let limit = self.used.saturating_add(max_cols).min(self.budget);
        for c in text.chars().filter(|c| !c.is_control()) {
            let w = blaze_unicode::char_width(c).unwrap_or(0);
            if self.used + w > limit {
                break;
            }
            self.out.write_char(c)?;
            self.used += w;
        }
        Ok(())
    }

    fn write_painted_limit(
        &mut self,
        terminal: &Terminal,
        token: Token,
        text: &str,
        max_cols: usize,
    ) -> fmt::Result {
        let room = max_cols.min(self.remaining());
        if room == 0 || text.is_empty() {
            return Ok(());
        }
        let code = terminal.sgr(token);
        if !code.is_empty() {
            write!(self.out, "\x1b[{code}m")?;
        }
        self.write_plain_limit(text, room)?;
        if !code.is_empty() {
            self.out.write_str("\x1b[0m")?;
        }
        Ok(())
    }

    fn pad_to(&mut self, target_col: usize) -> fmt::Result {
        let goal = target_col.min(self.budget);
        while self.used < goal {
            self.out.write_char(' ')?;
            self.used += 1;
        }
        Ok(())
    }

    fn fill_char(&mut self, terminal: &Terminal, token: Token, ch: char, count: usize) -> fmt::Result {
        let w = blaze_unicode::char_width(ch).unwrap_or(0);
        if w == 0 || count == 0 {
            return Ok(());
        }
        let max_chars = self.remaining() / w;
        let emit = count.min(max_chars);
        if emit == 0 {
            return Ok(());
        }
        let code = terminal.sgr(token);
        if !code.is_empty() {
            write!(self.out, "\x1b[{code}m")?;
        }
        for _ in 0..emit {
            self.out.write_char(ch)?;
            self.used += w;
        }
        if !code.is_empty() {
            self.out.write_str("\x1b[0m")?;
        }
        Ok(())
    }
}

fn str_cols(text: &str) -> usize {
    text.chars().filter(|c| !c.is_control()).map(|c| blaze_unicode::char_width(c).unwrap_or(0)).sum()
}

fn format_timer(ms: u64) -> Result<LineBuf<16>, fmt::Error> {
    let mut buf = LineBuf::<16>::new();
    match ms {
        0..60_000 => write!(buf, "{}.{}s", ms / 1000, ms % 1000 / 100)?,
        _ => write!(buf, "{}m{:02}s", ms / 60_000, ms % 60_000 / 1000)?,
    }
    Ok(buf)
}

fn format_bytes(bytes: u64) -> Result<LineBuf<16>, fmt::Error> {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    let mut buf = LineBuf::<16>::new();
    if bytes >= GIB {
        let whole = bytes / GIB;
        let tenths = (bytes % GIB).saturating_mul(10) / GIB;
        write!(buf, "{whole}.{tenths}G")?;
    } else if bytes >= MIB {
        let whole = bytes / MIB;
        if whole < 100 {
            let tenths = (bytes % MIB).saturating_mul(10) / MIB;
            write!(buf, "{whole}.{tenths}M")?;
        } else {
            write!(buf, "{whole}M")?;
        }
    } else if bytes >= KIB {
        write!(buf, "{}K", bytes / KIB)?;
    } else {
        write!(buf, "{bytes}B")?;
    }
    Ok(buf)
}

fn format_rate(rate_x10: u32) -> Result<LineBuf<16>, fmt::Error> {
    let mut buf = LineBuf::<16>::new();
    if rate_x10 > 0 && rate_x10 < 100 {
        write!(buf, "{}.{}/s", rate_x10 / 10, rate_x10 % 10)?;
    } else {
        write!(buf, "{}/s", rate_x10.saturating_add(5) / 10)?;
    }
    Ok(buf)
}

/// Writes a 1/8th-block (Unicode) or `#`/`.` (ASCII) progress bar of `cells` display columns.
fn write_progress_bar(
    row: &mut RowWriter<'_>,
    terminal: &Terminal,
    unicode: bool,
    eighths: usize,
    cells: usize,
) -> fmt::Result {
    if cells == 0 {
        return Ok(());
    }
    let full = (eighths / 8).min(cells);
    let rem = eighths % 8;
    let filled_token = if full == cells { Token::Success } else { Token::Running };
    if unicode {
        let has_partial = full < cells && rem > 0;
        let empty = cells.saturating_sub(full + usize::from(has_partial));
        row.fill_char(terminal, filled_token, '█', full)?;
        if has_partial {
            let sub = *SUBBLOCKS.get(rem).unwrap_or(&'▏');
            row.fill_char(terminal, filled_token, sub, 1)?;
        }
        row.fill_char(terminal, Token::Dim, '░', empty)
    } else {
        let empty = cells.saturating_sub(full);
        row.fill_char(terminal, filled_token, '#', full)?;
        row.fill_char(terminal, Token::Dim, '.', empty)
    }
}

/// Sorts worker indices in-place: external work (`BuildScript`, `Fetch`, `ProcMacro`) pinned
/// first in canonical `WorkKind` order (slowest-first within each kind), followed by `Blaze`
/// workers sorted slowest-first.
fn sorted_worker_indices(workers: &[WorkerLane]) -> ([u8; MAX_WORKERS], usize) {
    let count = workers.len().min(MAX_WORKERS);
    let mut indices = [0u8; MAX_WORKERS];
    for (i, slot) in indices.iter_mut().take(count).enumerate() {
        *slot = u8::try_from(i).unwrap_or(0);
    }
    // Deterministic insertion sort (O(n^2) over <= 64 elements, zero allocations).
    for i in 1..count {
        let key_idx = indices[i];
        let key_w = workers[usize::from(key_idx)];
        let mut j = i;
        while j > 0 {
            let prev_idx = indices[j - 1];
            let prev_w = workers[usize::from(prev_idx)];
            let comes_before = (key_w.kind.index() < prev_w.kind.index())
                || (key_w.kind.index() == prev_w.kind.index() && key_w.elapsed_ms > prev_w.elapsed_ms);
            if comes_before {
                indices[j] = prev_idx;
                j -= 1;
            } else {
                break;
            }
        }
        indices[j] = key_idx;
    }
    (indices, count)
}

/// Sorts crate indices: active crates first (slowest-first), blocked frontier crates below
/// (slowest-first).
fn sorted_crate_indices(crates: &[CrateProgress]) -> ([u8; MAX_CRATES], usize) {
    let count = crates.len().min(MAX_CRATES);
    let mut indices = [0u8; MAX_CRATES];
    for (i, slot) in indices.iter_mut().take(count).enumerate() {
        *slot = u8::try_from(i).unwrap_or(0);
    }
    for i in 1..count {
        let key_idx = indices[i];
        let key_c = crates[usize::from(key_idx)];
        let key_blocked = u8::from(key_c.wait.is_blocked());
        let mut j = i;
        while j > 0 {
            let prev_idx = indices[j - 1];
            let prev_c = crates[usize::from(prev_idx)];
            let prev_blocked = u8::from(prev_c.wait.is_blocked());
            let comes_before = (key_blocked < prev_blocked)
                || (key_blocked == prev_blocked && key_c.elapsed_ms > prev_c.elapsed_ms);
            if comes_before {
                indices[j] = prev_idx;
                j -= 1;
            } else {
                break;
            }
        }
        indices[j] = key_idx;
    }
    (indices, count)
}

/// Sorts slowest items descending by `elapsed_ms`.
fn sorted_slowest_indices(slowest: &[SlowItem]) -> ([u8; MAX_SLOWEST], usize) {
    let count = slowest.len().min(MAX_SLOWEST);
    let mut indices = [0u8; MAX_SLOWEST];
    for (i, slot) in indices.iter_mut().take(count).enumerate() {
        *slot = u8::try_from(i).unwrap_or(0);
    }
    for i in 1..count {
        let key_idx = indices[i];
        let key_ms = slowest[usize::from(key_idx)].elapsed_ms;
        let mut j = i;
        while j > 0 {
            let prev_idx = indices[j - 1];
            if key_ms > slowest[usize::from(prev_idx)].elapsed_ms {
                indices[j] = prev_idx;
                j -= 1;
            } else {
                break;
            }
        }
        indices[j] = key_idx;
    }
    (indices, count)
}

/// Encodes one complete full-screen dashboard redraw inside synchronized output (`\x1b[?2026h`..
/// `\x1b[?2026l`) using home (`\x1b[H`), autowrap off (`\x1b[?7l`), and EL-only (`\x1b[K` /
/// `\x1b[2K`). Never emits `\x1b[2J` (ED).
pub(crate) fn encode_dashboard(
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let total_rows = usize::from(frame.rows).max(1);
    let budget = usize::from(frame.cols).saturating_sub(1);
    let layout = frame.layout();
    let wide_left = if layout == LayoutMode::Wide {
        LayoutMode::wide_left_width(frame.cols).min(budget.saturating_sub(2))
    } else {
        0
    };

    let (worker_order, worker_count) = sorted_worker_indices(frame.snapshot.workers());
    let (crate_order, crate_count) = sorted_crate_indices(frame.snapshot.crates());
    let (slow_order, slow_count) = sorted_slowest_indices(frame.snapshot.slowest());

    // Begin synchronized update, autowrap off, cursor home (1,1).
    out.write_str("\x1b[?2026h\x1b[?7l\x1b[H")?;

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
        *idx += 1;
        Ok(())
    };

    // Row 0: Header title + right-aligned elapsed / cores / RSS.
    emit_row(&mut row_idx, out, &mut |row| render_header_title(row, frame, terminal))?;
    // Row 1: Full-width 1/8th-block bar + progress counts + rate/s + sparkline + cache%.
    emit_row(&mut row_idx, out, &mut |row| render_header_progress(row, frame, terminal))?;
    // Optional Row 2: Shared live per-core CPU / worker utilization meter (when populated).
    if !frame.snapshot.core_util.is_empty() && total_rows >= 14 && row_idx < total_rows {
        out.write_str("\r\n")?;
        write_core_meter(
            &frame.snapshot.core_util,
            budget,
            layout == LayoutMode::Wide,
            frame.unicode,
            terminal,
            out,
        )?;
        out.write_str("\x1b[K")?;
        row_idx += 1;
    }
    // Header horizontal divider.
    emit_row(&mut row_idx, out, &mut |row| render_rule(row, terminal, frame.unicode, None))?;
    // Phase pipeline bar (never chops stage names mid-word).
    emit_row(&mut row_idx, out, &mut |row| render_phase_pipeline(row, frame, terminal))?;
    // Top pane divider (`┬` junction in Wide mode, plain rule in Medium mode).
    let top_junction = if layout == LayoutMode::Wide {
        Some((wide_left, if frame.unicode { '┬' } else { '+' }))
    } else {
        None
    };
    emit_row(&mut row_idx, out, &mut |row| render_rule(row, terminal, frame.unicode, top_junction))?;

    // Body rows (`total_rows - 8`, reserving 3 rows for the bottom strip).
    let body_rows = total_rows.saturating_sub(row_idx + 3);
    match layout {
        LayoutMode::Wide => {
            render_wide_body(
                &mut row_idx,
                total_rows,
                body_rows,
                wide_left,
                budget,
                frame,
                terminal,
                &crate_order[..crate_count],
                &worker_order[..worker_count],
                out,
            )?;
        }
        LayoutMode::Medium | LayoutMode::Compact => {
            render_medium_body(
                &mut row_idx,
                total_rows,
                body_rows,
                budget,
                frame,
                terminal,
                &crate_order[..crate_count],
                &worker_order[..worker_count],
                out,
            )?;
        }
    }

    // Bottom Strip (3 rows): divider (`┴` in Wide mode), slowest items, errors/warnings/url/hint.
    let bot_junction = if layout == LayoutMode::Wide {
        Some((wide_left, if frame.unicode { '┴' } else { '+' }))
    } else {
        None
    };
    emit_row(&mut row_idx, out, &mut |row| render_rule(row, terminal, frame.unicode, bot_junction))?;
    emit_row(&mut row_idx, out, &mut |row| {
        render_slowest_row(row, frame, terminal, &slow_order[..slow_count])
    })?;
    emit_row(&mut row_idx, out, &mut |row| render_footer_row(row, frame, terminal))?;

    // Clear any remaining rows (safety net if total_rows changed mid-calculation) with EL only.
    while row_idx < total_rows {
        if row_idx > 0 {
            out.write_str("\r\n")?;
        }
        out.write_str("\x1b[2K")?;
        row_idx += 1;
    }

    out.write_str("\x1b[?7h\x1b[?2026l")
}

/// Row 0: `<spinner> blaze <cmd> [<target>]   ...   <elapsed> · <active>/<total> cores · <rss> (peak <peak>)`.
fn render_header_title(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let sep = if frame.unicode { " · " } else { " - " };
    let glyph = if frame.unicode {
        let idx = usize::try_from((frame.elapsed_ms / 80) % 10).unwrap_or(0);
        *SPINNER.get(idx).unwrap_or(&"▶ ")
    } else {
        "> "
    };

    let mut cmd_buf = LineBuf::<32>::new();
    write!(cmd_buf, "blaze {}", frame.command)?;
    let target = frame.target.filter(|s| !s.is_empty());

    // Format right-hand status cluster into stack buffers to measure exact width.
    let timer = format_timer(frame.elapsed_ms)?;
    let mut cores = LineBuf::<32>::new();
    let total_w = frame.effective_total_workers();
    if total_w > 0 {
        write!(cores, "{}/{total_w} cores", frame.snapshot.active_workers)?;
    } else {
        write!(cores, "{} active", frame.snapshot.active_workers)?;
    }
    let mut rss = LineBuf::<48>::new();
    if frame.snapshot.rss_bytes > 0 {
        let cur = format_bytes(frame.snapshot.rss_bytes)?;
        rss.write_str(cur.as_str())?;
        if frame.snapshot.peak_rss_bytes > 0 {
            let peak = format_bytes(frame.snapshot.peak_rss_bytes)?;
            write!(rss, " (peak {})", peak.as_str())?;
        }
    }

    let sep_w = str_cols(sep);
    let mut right_w = str_cols(timer.as_str()) + sep_w + str_cols(cores.as_str());
    let show_rss = !rss.as_str().is_empty();
    if show_rss {
        right_w += sep_w + str_cols(rss.as_str());
    }

    let left_base_w = 1 + str_cols(glyph) + str_cols(cmd_buf.as_str());
    let budget = row.budget;
    let show_right = left_base_w + 2 + right_w <= budget;
    let show_rss_fit = show_right && show_rss;
    let right_no_rss_w = str_cols(timer.as_str()) + sep_w + str_cols(cores.as_str());
    let show_right_compact = !show_right && (left_base_w + 2 + right_no_rss_w <= budget);

    let effective_right_w = if show_right {
        right_w
    } else if show_right_compact {
        right_no_rss_w
    } else {
        0
    };

    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Running, glyph)?;
    row.write_painted(terminal, Token::Emphasis, cmd_buf.as_str())?;

    if let Some(target_str) = target {
        let target_room = if effective_right_w > 0 {
            budget.saturating_sub(row.used + effective_right_w + 3)
        } else {
            row.remaining().saturating_sub(1)
        };
        if target_room >= 4 {
            row.write_plain(" ")?;
            row.write_painted_trunc(terminal, Token::Code, target_str, target_room, frame.unicode)?;
        }
    }

    if effective_right_w > 0 {
        let target_col = budget.saturating_sub(effective_right_w);
        if target_col >= row.used + 2 {
            row.pad_to(target_col)?;
            row.write_painted(terminal, Token::Number, timer.as_str())?;
            row.write_painted(terminal, Token::Dim, sep)?;
            row.write_painted(terminal, Token::Dim, cores.as_str())?;
            if show_rss_fit {
                row.write_painted(terminal, Token::Dim, sep)?;
                row.write_painted(terminal, Token::Dim, rss.as_str())?;
            }
        }
    }
    Ok(())
}

/// Row 1: Full-width 1/8th-block bar + honest progress counts + `rate/s` + sparkline + `cache hit%`.
///
/// When downstream stages are still unplanned (`progress_cap < 100`), overall progress `%` is
/// explicitly separated from the active stage / planned-so-far counts (e.g.
/// `70% overall · names 7565/7760` or `70% · names 7565/7760`) so the two numbers never look
/// mathematically contradictory.
fn render_header_progress(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let pct = frame.progress_percent();
    let sep = if frame.unicode { " · " } else { " - " };

    let mut counts = LineBuf::<64>::new();
    if snap.total > 0 {
        let clamped = snap.done.min(snap.total);
        if frame.progress_cap < 100 {
            let overall_tag = if frame.cols >= 95 { " overall" } else { "" };
            let active_phase = snap
                .phases()
                .iter()
                .rev()
                .find(|p| matches!(p.state, PhaseState::Active | PhaseState::Blocked) && !p.name.is_empty());
            match active_phase {
                Some(p) if p.total > 0 => {
                    write!(
                        counts,
                        "{pct}%{overall_tag}{sep}{} {}/{}",
                        p.name.as_str(),
                        p.done.min(p.total),
                        p.total
                    )?;
                }
                Some(p) => {
                    write!(counts, "{pct}%{overall_tag}{sep}{} {clamped}/{}", p.name.as_str(), snap.total)?;
                }
                None => {
                    write!(counts, "{pct}%{overall_tag}{sep}{clamped}/{}", snap.total)?;
                }
            }
        } else {
            write!(counts, "{clamped}/{} ({pct}%)", snap.total)?;
        }
    } else {
        counts.write_str(snap.verb)?;
    }

    let rate = format_rate(frame.throughput.items_per_sec_x10())?;

    let mut cache_buf = LineBuf::<24>::new();
    if snap.done > 0 {
        let hit = u64::from(snap.cached_count.min(snap.done)).saturating_mul(100) / u64::from(snap.done);
        write!(cache_buf, "cache {hit}%")?;
    }

    let spark_target_w = if frame.cols >= 110 { THROUGHPUT_BUCKETS } else { 12 };
    let mut spark = LineBuf::<128>::new();
    frame.throughput.write_sparkline(spark_target_w, frame.unicode, &mut spark)?;

    let counts_w = str_cols(counts.as_str());
    let rate_w = str_cols(rate.as_str());
    let spark_w = str_cols(spark.as_str());
    let cache_w = str_cols(cache_buf.as_str());

    // Reserve at least 10 cells for the progress bar; shed optional suffixes on narrow widths.
    let budget = row.budget;
    let fixed_counts = 1 + 2 + counts_w; // leading space + 2 spaces after bar + counts
    let mut metrics_w = fixed_counts;

    let show_rate = metrics_w + 2 + rate_w + 10 <= budget;
    if show_rate {
        metrics_w += 2 + rate_w;
    }
    let show_spark = spark_w > 0 && metrics_w + 2 + spark_w + 10 <= budget;
    if show_spark {
        metrics_w += 2 + spark_w;
    }
    let show_cache = cache_w > 0 && metrics_w + 2 + cache_w + 10 <= budget;
    if show_cache {
        metrics_w += 2 + cache_w;
    }

    let bar_cells = budget.saturating_sub(metrics_w);
    let eighths = bar_eighths(
        snap.done,
        snap.total,
        frame.progress_cap,
        snap.active_workers > 0,
        bar_cells,
    );

    row.write_plain(" ")?;
    write_progress_bar(row, terminal, frame.unicode, eighths, bar_cells)?;
    row.write_plain("  ")?;
    row.write_painted(terminal, Token::Number, counts.as_str())?;
    if show_rate {
        row.write_plain("  ")?;
        row.write_painted(terminal, Token::Dim, rate.as_str())?;
    }
    if show_spark {
        row.write_plain("  ")?;
        row.write_painted(terminal, Token::Running, spark.as_str())?;
    }
    if show_cache {
        row.write_plain("  ")?;
        row.write_painted(terminal, Token::Cached, cache_buf.as_str())?;
    }
    Ok(())
}

/// Renders a horizontal divider across `row.budget`, optionally placing a junction glyph (`┬`/`┴`/`+`)
/// at exact visual column `col`.
fn render_rule(
    row: &mut RowWriter<'_>,
    terminal: &Terminal,
    unicode: bool,
    junction: Option<(usize, char)>,
) -> fmt::Result {
    let dash = if unicode { '─' } else { '-' };
    let total = row.budget;
    match junction {
        Some((col, glyph)) if col < total => {
            row.fill_char(terminal, Token::Dim, dash, col)?;
            row.fill_char(terminal, Token::Dim, glyph, 1)?;
            row.fill_char(terminal, Token::Dim, dash, total.saturating_sub(col + 1))
        }
        _ => row.fill_char(terminal, Token::Dim, dash, total),
    }
}

/// Computes the exact display width of one stage chip (`<glyph> <name>`).
fn phase_chip_cols(phase: &PhaseProgress, unicode: bool) -> usize {
    str_cols(phase.state.glyph(unicode)) + 1 + str_cols(phase.name.as_str())
}

/// Formats a collapsed prefix/suffix stage chip (`✓ ×3` / `ok x3`, `◦ ×2` / `. x2`).
fn format_collapsed_phase(state: PhaseState, count: usize, unicode: bool) -> Result<LineBuf<16>, fmt::Error> {
    let mut buf = LineBuf::<16>::new();
    let mult = if unicode { '×' } else { 'x' };
    write!(buf, "{} {mult}{count}", state.glyph(unicode))?;
    Ok(buf)
}

/// Computes total display width of a slice of visible stages with optional collapsed leading/trailing
/// chips and separator width `sep_w`.
fn pipeline_total_cols(
    phases: &[PhaseProgress],
    prefix_chip_w: Option<usize>,
    suffix_chip_w: Option<usize>,
    sep_w: usize,
    unicode: bool,
) -> usize {
    let mut total = 0usize;
    let mut parts = 0usize;
    if let Some(w) = prefix_chip_w {
        total += w;
        parts += 1;
    }
    for phase in phases {
        if parts > 0 {
            total += sep_w;
        }
        total += phase_chip_cols(phase, unicode);
        parts += 1;
    }
    if let Some(w) = suffix_chip_w {
        if parts > 0 {
            total += sep_w;
        }
        total += w;
    }
    total
}

/// Phase pipeline bar (`✓ fetch › ⚠ build.rs › ▶ bodies 412/538 › ◦ codegen › ◦ link`).
///
/// Progressively compacts on narrow widths so stage names NEVER chop mid-word:
/// 1. Wide (`cols >= 110`): all stages with optional per-stage counts/timers when room guarantees
///    every remaining stage name still fits whole.
/// 2. Standard: all stages without per-stage counts/timers.
/// 3. Collapsed completed prefix: leading `>= 2` Done stages compact to `✓ ×K › ...`.
/// 4. Tight separator (`›` / `>`): removes spaces around separators.
/// 5. Collapsed trailing pending suffix (`◦ ×M`): keeps active stages intact on ultra-narrow rows.
/// 6. Strict whole-stage fit guard: never emits a separator + partial stage word.
fn render_phase_pipeline(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let phases = frame.snapshot.phases();
    let sep_wide = if frame.unicode { " › " } else { " > " };
    let sep_tight = if frame.unicode { "›" } else { ">" };
    let sep_wide_w = str_cols(sep_wide);
    let sep_tight_w = str_cols(sep_tight);
    let want_details = frame.cols >= 110;

    row.write_plain(" ")?;
    if phases.is_empty() {
        let glyph = PhaseState::Active.glyph(frame.unicode);
        row.write_painted(terminal, Token::Running, glyph)?;
        row.write_plain(" ")?;
        return row.write_painted(terminal, Token::Emphasis, frame.snapshot.verb);
    }

    let avail = row.remaining();
    let full_w = pipeline_total_cols(phases, None, None, sep_wide_w, frame.unicode);

    // Count consecutive leading Done stages (leaving at least one stage visible if all are Done).
    let raw_prefix_done = phases.iter().take_while(|p| p.state == PhaseState::Done).count();
    let collapse_prefix = if raw_prefix_done >= 2 {
        raw_prefix_done.min(phases.len().saturating_sub(1))
    } else {
        0
    };
    let prefix_chip = if collapse_prefix >= 2 {
        Some(format_collapsed_phase(PhaseState::Done, collapse_prefix, frame.unicode)?)
    } else {
        None
    };
    let prefix_chip_w = prefix_chip.as_ref().map(|b| str_cols(b.as_str()));
    let after_prefix = &phases[collapse_prefix..];

    // Count consecutive trailing Pending stages in `after_prefix` (keeping at least 1 stage).
    let raw_suffix_pending = after_prefix.iter().rev().take_while(|p| p.state == PhaseState::Pending).count();
    let collapse_suffix = if raw_suffix_pending >= 2 {
        raw_suffix_pending.min(after_prefix.len().saturating_sub(1))
    } else {
        0
    };
    let suffix_chip = if collapse_suffix >= 2 {
        Some(format_collapsed_phase(PhaseState::Pending, collapse_suffix, frame.unicode)?)
    } else {
        None
    };
    let suffix_chip_w = suffix_chip.as_ref().map(|b| str_cols(b.as_str()));
    let middle_only = &after_prefix[..after_prefix.len().saturating_sub(collapse_suffix)];

    // Select the cleanest compaction tier that fits all stage names whole inside `avail`.
    let (use_prefix, use_suffix, sep, sep_w, visible, show_details) = if full_w <= avail {
        (false, false, sep_wide, sep_wide_w, phases, want_details)
    } else if prefix_chip_w.is_some()
        && pipeline_total_cols(after_prefix, prefix_chip_w, None, sep_wide_w, frame.unicode) <= avail
    {
        (true, false, sep_wide, sep_wide_w, after_prefix, false)
    } else if pipeline_total_cols(phases, None, None, sep_tight_w, frame.unicode) <= avail {
        (false, false, sep_tight, sep_tight_w, phases, false)
    } else if prefix_chip_w.is_some()
        && pipeline_total_cols(after_prefix, prefix_chip_w, None, sep_tight_w, frame.unicode) <= avail
    {
        (true, false, sep_tight, sep_tight_w, after_prefix, false)
    } else if suffix_chip_w.is_some()
        && pipeline_total_cols(
            middle_only,
            if prefix_chip_w.is_some() { prefix_chip_w } else { None },
            suffix_chip_w,
            sep_tight_w,
            frame.unicode,
        ) <= avail
    {
        (prefix_chip_w.is_some(), true, sep_tight, sep_tight_w, middle_only, false)
    } else {
        // Ultra-narrow fallback: anchor at the first active/blocked phase (or after collapsed
        // prefix) and only emit whole stages that fit completely.
        let active_start = after_prefix
            .iter()
            .position(|p| matches!(p.state, PhaseState::Active | PhaseState::Blocked))
            .unwrap_or(0);
        let slice = &after_prefix[active_start..];
        let keep_prefix = active_start == 0 && prefix_chip_w.is_some();
        (keep_prefix, false, sep_tight, sep_tight_w, slice, false)
    };

    let mut emitted = 0usize;
    if use_prefix
        && let Some(ref chip) = prefix_chip
    {
        let cw = str_cols(chip.as_str());
        if row.remaining() >= cw {
            row.write_painted(terminal, Token::Success, chip.as_str())?;
            emitted += 1;
        }
    }

    for (idx, phase) in visible.iter().enumerate() {
        let chip_w = phase_chip_cols(phase, frame.unicode);
        let need_sep = emitted > 0;
        let needed = chip_w + if need_sep { sep_w } else { 0 };
        if needed > row.remaining() {
            if emitted == 0 {
                // Only if even the very first single stage exceeds the entire terminal width.
                let glyph = phase.state.glyph(frame.unicode);
                let token = phase.state.token();
                row.write_painted(terminal, token, glyph)?;
                if row.remaining() > 1 {
                    row.write_plain(" ")?;
                    let rem = row.remaining();
                    row.write_painted_trunc(terminal, Token::Emphasis, phase.name.as_str(), rem, frame.unicode)?;
                }
            }
            break;
        }
        if need_sep {
            row.write_painted(terminal, Token::Dim, sep)?;
        }
        let glyph = phase.state.glyph(frame.unicode);
        let token = phase.state.token();
        let name = phase.name.as_str();
        let name_token = match phase.state {
            PhaseState::Active => Token::Emphasis,
            PhaseState::Blocked => Token::Warning,
            PhaseState::Done => Token::Success,
            PhaseState::Pending => Token::Dim,
        };
        row.write_painted(terminal, token, glyph)?;
        row.write_plain(" ")?;
        row.write_painted(terminal, name_token, name)?;
        emitted += 1;

        if show_details {
            // Reserve exact columns required by all subsequent stage names so a detail chip can
            // NEVER push a later stage name off the right edge.
            let rest = &visible[idx + 1..];
            let tail_needed = if rest.is_empty() {
                0
            } else {
                sep_w + pipeline_total_cols(rest, None, None, sep_w, frame.unicode)
            };
            let spare = row.remaining().saturating_sub(tail_needed);
            match phase.state {
                PhaseState::Active | PhaseState::Blocked if phase.total > 0 => {
                    let mut detail = LineBuf::<32>::new();
                    write!(detail, " {}/{}", phase.done.min(phase.total), phase.total)?;
                    if spare >= str_cols(detail.as_str()) {
                        row.write_painted(terminal, Token::Dim, detail.as_str())?;
                    }
                }
                PhaseState::Done if phase.elapsed_ms >= 100 => {
                    let t = format_timer(phase.elapsed_ms)?;
                    if spare >= 1 + str_cols(t.as_str()) {
                        row.write_plain(" ")?;
                        row.write_painted(terminal, Token::Dim, t.as_str())?;
                    }
                }
                PhaseState::Active | PhaseState::Blocked | PhaseState::Done | PhaseState::Pending => {}
            }
        }
    }

    if use_suffix
        && let Some(ref chip) = suffix_chip
    {
        let cw = str_cols(chip.as_str());
        let need_sep = emitted > 0;
        let needed = cw + if need_sep { sep_w } else { 0 };
        if needed <= row.remaining() {
            if need_sep {
                row.write_painted(terminal, Token::Dim, sep)?;
            }
            row.write_painted(terminal, Token::Dim, chip.as_str())?;
        }
    }

    Ok(())
}

/// Wide-mode 2-pane split body: left `CRATES & FRONTIER` (exact `left_w` cols), `│` at column
/// `left_w`, right `WORKERS (<active>/<total>)` (up to `budget - left_w - 1` cols).
fn render_wide_body(
    row_idx: &mut usize,
    total_rows: usize,
    body_rows: usize,
    left_w: usize,
    budget: usize,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
    crate_order: &[u8],
    worker_order: &[u8],
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let divider = if frame.unicode { "│" } else { "|" };
    let data_rows = body_rows.saturating_sub(1);
    let crates = frame.snapshot.crates();
    let workers = frame.snapshot.workers();

    for r in 0..body_rows {
        if *row_idx >= total_rows {
            break;
        }
        if *row_idx > 0 {
            out.write_str("\r\n")?;
        }
        // Left pane scoped strictly to `left_w` columns and padded to exact `left_w`.
        {
            let mut left = RowWriter::new(out, left_w);
            if r == 0 {
                render_crates_header(&mut left, crates.len(), terminal)?;
            } else {
                let item_row = r - 1;
                render_crate_slot(&mut left, item_row, data_rows, crate_order, crates, frame, terminal)?;
            }
            left.pad_to(left_w)?;
        }
        // Exact column `left_w`: vertical pane divider.
        {
            let mut mid = RowWriter::new(out, 1);
            mid.write_painted(terminal, Token::Dim, divider)?;
        }
        // Right pane scoped to remaining `budget - left_w - 1` columns.
        let right_w = budget.saturating_sub(left_w + 1);
        {
            let mut right = RowWriter::new(out, right_w);
            if r == 0 {
                render_workers_header(&mut right, frame, terminal)?;
            } else {
                let item_row = r - 1;
                render_worker_slot(&mut right, item_row, data_rows, worker_order, workers, frame, terminal)?;
            }
        }
        out.write_str("\x1b[K")?;
        *row_idx += 1;
    }
    Ok(())
}

/// Medium-mode stacked single-column body: top ~65% workers, bottom ~35% crates.
fn render_medium_body(
    row_idx: &mut usize,
    total_rows: usize,
    body_rows: usize,
    budget: usize,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
    crate_order: &[u8],
    worker_order: &[u8],
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let crates = frame.snapshot.crates();
    let workers = frame.snapshot.workers();
    let workers_rows = if body_rows <= 3 {
        body_rows
    } else {
        (body_rows * 65 / 100).max(3).min(body_rows.saturating_sub(2))
    };
    let crates_rows = body_rows.saturating_sub(workers_rows);

    let worker_data_rows = workers_rows.saturating_sub(1);
    for r in 0..workers_rows {
        if *row_idx >= total_rows {
            break;
        }
        if *row_idx > 0 {
            out.write_str("\r\n")?;
        }
        let mut row = RowWriter::new(out, budget);
        if r == 0 {
            render_workers_header(&mut row, frame, terminal)?;
        } else {
            render_worker_slot(&mut row, r - 1, worker_data_rows, worker_order, workers, frame, terminal)?;
        }
        out.write_str("\x1b[K")?;
        *row_idx += 1;
    }

    let crate_data_rows = crates_rows.saturating_sub(1);
    for r in 0..crates_rows {
        if *row_idx >= total_rows {
            break;
        }
        if *row_idx > 0 {
            out.write_str("\r\n")?;
        }
        let mut row = RowWriter::new(out, budget);
        if r == 0 {
            render_crates_header(&mut row, crates.len(), terminal)?;
        } else {
            render_crate_slot(&mut row, r - 1, crate_data_rows, crate_order, crates, frame, terminal)?;
        }
        out.write_str("\x1b[K")?;
        *row_idx += 1;
    }
    Ok(())
}

fn render_crates_header(row: &mut RowWriter<'_>, count: usize, terminal: &Terminal) -> fmt::Result {
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Emphasis, "CRATES & FRONTIER")?;
    if count > 0 {
        let mut tag = LineBuf::<16>::new();
        write!(tag, " ({count})")?;
        row.write_painted(terminal, Token::Dim, tag.as_str())?;
    }
    Ok(())
}

fn render_workers_header(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let active = frame.snapshot.active_workers;
    let total = frame.effective_total_workers();
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Emphasis, "WORKERS")?;
    let mut tag = LineBuf::<24>::new();
    write!(tag, " ({active}/{total})")?;
    row.write_painted(terminal, Token::Number, tag.as_str())
}

fn render_crate_slot(
    row: &mut RowWriter<'_>,
    item_row: usize,
    data_rows: usize,
    order: &[u8],
    crates: &[CrateProgress],
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    if order.is_empty() {
        if item_row == 0 {
            row.write_plain(" ")?;
            row.write_painted(terminal, Token::Dim, "(no active crates)")?;
        }
        return Ok(());
    }
    let overflow = order.len() > data_rows;
    if overflow && item_row + 1 == data_rows {
        let omitted = order.len().saturating_sub(data_rows.saturating_sub(1));
        let mut msg = LineBuf::<32>::new();
        let dots = if frame.unicode { "…" } else { "..." };
        write!(msg, " {dots} +{omitted} more crates")?;
        return row.write_painted(terminal, Token::Dim, msg.as_str());
    }
    let Some(&idx) = order.get(item_row) else {
        return Ok(());
    };
    let Some(item) = crates.get(usize::from(idx)) else {
        return Ok(());
    };
    render_crate_row(row, item, frame, terminal)
}

fn render_crate_row(
    row: &mut RowWriter<'_>,
    item: &CrateProgress,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let eff_ms = item.elapsed_ms.saturating_add(frame.drift_ms);
    if item.wait.is_blocked() {
        let glyph = if frame.unicode { "◦ " } else { ". " };
        let arrow = if frame.unicode { " ← " } else { " <- " };
        let (reason_kind, detail, reason_token) = match &item.wait {
            WaitReason::BuildScript(d) => ("build.rs", d.as_str(), Token::Warning),
            WaitReason::Dep(d) => ("dep", d.as_str(), Token::Waiting),
            WaitReason::ProcMacro(d) => ("proc-mac", d.as_str(), Token::Waiting),
            WaitReason::Fetch(d) => ("fetch", d.as_str(), Token::Waiting),
            WaitReason::None => ("", "", Token::Dim),
        };
        let mut reason = LineBuf::<72>::new();
        if detail.is_empty() {
            reason.write_str(reason_kind)?;
        } else {
            write!(reason, "{reason_kind}({detail})")?;
        }

        let pane_w = row.budget;
        let reason_w = str_cols(reason.as_str());
        let arrow_w = str_cols(arrow);
        let prefix_w = 1 + str_cols(glyph);
        let name_room = pane_w.saturating_sub(prefix_w + arrow_w + reason_w.min(pane_w / 2));

        row.write_plain(" ")?;
        row.write_painted(terminal, Token::Waiting, glyph)?;
        row.write_painted_trunc(terminal, Token::Dim, item.name.as_str(), name_room.max(6), frame.unicode)?;
        row.write_painted(terminal, Token::Dim, arrow)?;
        let rem = row.remaining();
        return row.write_painted_trunc(terminal, reason_token, reason.as_str(), rem, frame.unicode);
    }

    // Active crate: ` <name>  <8-cell mini bar> <pct%> <elapsed>`.
    let pct = if item.total > 0 {
        u8::try_from(u64::from(item.done.min(item.total)).saturating_mul(100) / u64::from(item.total))
            .unwrap_or(100)
            .min(100)
    } else {
        0
    };
    let mut pct_buf = LineBuf::<8>::new();
    write!(pct_buf, "{pct:3}%")?;
    let timer = format_timer(eff_ms)?;
    let timer_w = str_cols(timer.as_str());
    let mini_cells = 8usize;
    let right_w = mini_cells + 1 + 4 + 1 + timer_w; // bar + space + "100%" + space + timer
    let pane_w = row.budget;
    let name_room = pane_w.saturating_sub(right_w + 3); // leading space + name + 2 spaces + right

    row.write_plain(" ")?;
    row.write_painted_trunc(terminal, Token::Code, item.name.as_str(), name_room.max(6), frame.unicode)?;

    let bar_start = pane_w.saturating_sub(right_w);
    if bar_start >= row.used + 1 {
        row.pad_to(bar_start)?;
        let eighths = bar_eighths(item.done, item.total, 100, item.active_workers > 0, mini_cells);
        write_progress_bar(row, terminal, frame.unicode, eighths, mini_cells)?;
        row.write_plain(" ")?;
        row.write_painted(terminal, Token::Number, pct_buf.as_str())?;
        row.write_plain(" ")?;
        row.write_painted(terminal, elapsed_heat_token(eff_ms), timer.as_str())?;
    }
    Ok(())
}

fn render_worker_slot(
    row: &mut RowWriter<'_>,
    item_row: usize,
    data_rows: usize,
    order: &[u8],
    workers: &[WorkerLane],
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    if order.is_empty() {
        if item_row == 0 {
            row.write_plain(" ")?;
            row.write_painted(terminal, Token::Dim, "(idle)")?;
        }
        return Ok(());
    }
    let overflow = order.len() > data_rows;
    if overflow && item_row + 1 == data_rows {
        let omitted = order.len().saturating_sub(data_rows.saturating_sub(1));
        let mut msg = LineBuf::<32>::new();
        let dots = if frame.unicode { "…" } else { "..." };
        write!(msg, " {dots} +{omitted} more workers")?;
        return row.write_painted(terminal, Token::Dim, msg.as_str());
    }
    let Some(&idx) = order.get(item_row) else {
        return Ok(());
    };
    let Some(worker) = workers.get(usize::from(idx)) else {
        return Ok(());
    };
    render_worker_row(row, worker, frame, terminal)
}

fn render_worker_row(
    row: &mut RowWriter<'_>,
    worker: &WorkerLane,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let eff_ms = worker.elapsed_ms.saturating_add(frame.drift_ms);
    let timer = format_timer(eff_ms)?;
    let timer_w = str_cols(timer.as_str());
    let heat = elapsed_heat_token(eff_ms);
    let sep = if frame.unicode { " · " } else { " - " };

    let (tag, tag_token, crate_token) = match worker.kind {
        WorkKind::BuildScript => ("[build.rs] ", Token::Warning, Token::Emphasis),
        WorkKind::ProcMacro => ("[proc-mac] ", Token::Waiting, Token::Emphasis),
        WorkKind::Fetch => ("[fetch]    ", Token::Waiting, Token::Code),
        WorkKind::Blaze => (if frame.unicode { "▶ " } else { "> " }, Token::Running, Token::Code),
    };

    row.write_plain(" ")?;
    row.write_painted(terminal, tag_token, tag)?;

    let pane_w = row.budget;
    let content_room = pane_w.saturating_sub(row.used + timer_w + 2);
    let cname = worker.crate_name.as_str();
    let label = worker.label.as_str();

    if !cname.is_empty() && !label.is_empty() {
        let cname_w = str_cols(cname);
        let sep_w = str_cols(sep);
        if cname_w + sep_w + 4 <= content_room {
            row.write_painted(terminal, crate_token, cname)?;
            row.write_painted(terminal, Token::Dim, sep)?;
            let label_room = content_room.saturating_sub(cname_w + sep_w);
            row.write_painted_trunc(terminal, Token::Dim, label, label_room, frame.unicode)?;
        } else {
            row.write_painted_trunc(terminal, crate_token, cname, content_room, frame.unicode)?;
        }
    } else if !cname.is_empty() {
        row.write_painted_trunc(terminal, crate_token, cname, content_room, frame.unicode)?;
    } else if !label.is_empty() {
        row.write_painted_trunc(terminal, crate_token, label, content_room, frame.unicode)?;
    }

    let timer_col = pane_w.saturating_sub(timer_w);
    if timer_col >= row.used + 1 {
        row.pad_to(timer_col)?;
        row.write_painted(terminal, heat, timer.as_str())?;
    }
    Ok(())
}

/// Bottom row -2: ` Slowest: <label> (<timer>), <label> (<timer>), ...`.
fn render_slowest_row(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
    slow_order: &[u8],
) -> fmt::Result {
    let slowest = frame.snapshot.slowest();
    row.write_plain(" ")?;
    row.write_painted(terminal, Token::Dim, "Slowest: ")?;
    if slow_order.is_empty() {
        let dash = if frame.unicode { "—" } else { "-" };
        return row.write_painted(terminal, Token::Dim, dash);
    }

    for (pos, &idx) in slow_order.iter().enumerate() {
        let Some(item) = slowest.get(usize::from(idx)) else {
            continue;
        };
        let timer = format_timer(item.elapsed_ms)?;
        let mut tail = LineBuf::<24>::new();
        write!(tail, " ({})", timer.as_str())?;
        let label = item.label.as_str();
        let entry_w = str_cols(label) + str_cols(tail.as_str());
        let sep_w = if pos > 0 { 2 } else { 0 };
        if pos > 0 && row.remaining() < sep_w + entry_w {
            break;
        }
        if pos > 0 {
            row.write_painted(terminal, Token::Dim, ", ")?;
        }
        let label_token = match item.kind {
            WorkKind::BuildScript => Token::Warning,
            WorkKind::ProcMacro | WorkKind::Fetch => Token::Waiting,
            WorkKind::Blaze => Token::Code,
        };
        if row.remaining() >= entry_w {
            row.write_painted(terminal, label_token, label)?;
            row.write_painted(terminal, elapsed_heat_token(item.elapsed_ms), tail.as_str())?;
        } else {
            let tail_w = str_cols(tail.as_str());
            let name_room = row.remaining().saturating_sub(tail_w);
            if name_room >= 4 {
                row.write_painted_trunc(terminal, label_token, label, name_room, frame.unicode)?;
                row.write_painted(terminal, elapsed_heat_token(item.elapsed_ms), tail.as_str())?;
            } else {
                let rem = row.remaining();
                row.write_painted_trunc(terminal, label_token, label, rem, frame.unicode)?;
            }
            break;
        }
    }
    Ok(())
}

/// Bottom row -1: `<errors> errors · <warnings> warnings [· <root_cause>] [· <viewer_url>]   Ctrl-C to cancel`.
fn render_footer_row(
    row: &mut RowWriter<'_>,
    frame: &DashboardFrame<'_>,
    terminal: &Terminal,
) -> fmt::Result {
    let snap = frame.snapshot;
    let sep = if frame.unicode { " · " } else { " - " };
    let hint = "Ctrl-C to cancel";
    let hint_w = str_cols(hint);

    let mut err_buf = LineBuf::<24>::new();
    write!(err_buf, "{} {}", snap.errors, if snap.errors == 1 { "error" } else { "errors" })?;
    let mut warn_buf = LineBuf::<24>::new();
    write!(warn_buf, "{} {}", snap.warnings, if snap.warnings == 1 { "warning" } else { "warnings" })?;

    let err_token = if snap.errors > 0 { Token::Failure } else { Token::Dim };
    let warn_token = if snap.warnings > 0 { Token::Warning } else { Token::Dim };

    row.write_plain(" ")?;
    row.write_painted(terminal, err_token, err_buf.as_str())?;
    row.write_painted(terminal, Token::Dim, sep)?;
    row.write_painted(terminal, warn_token, warn_buf.as_str())?;

    // Reserve space for right-aligned hint if we have comfortable width.
    let reserve_hint = row.budget >= row.used + hint_w + 10;
    let left_limit = if reserve_hint {
        row.budget.saturating_sub(hint_w + 2)
    } else {
        row.budget
    };

    if let Some(cause) = snap.top_root_cause() {
        let avail = left_limit.saturating_sub(row.used + str_cols(sep));
        if avail >= 8 {
            row.write_painted(terminal, Token::Dim, sep)?;
            row.write_painted_trunc(terminal, Token::Warning, cause, avail, frame.unicode)?;
        }
    }
    if let Some(url) = snap.viewer_url() {
        let avail = left_limit.saturating_sub(row.used + str_cols(sep));
        if avail >= 8 {
            row.write_painted(terminal, Token::Dim, sep)?;
            row.write_painted_trunc(terminal, Token::Path, url, avail, frame.unicode)?;
        }
    }

    let hint_col = row.budget.saturating_sub(hint_w);
    if hint_col >= row.used + 2 {
        row.pad_to(hint_col)?;
        row.write_painted(terminal, Token::Dim, hint)?;
    }
    Ok(())
}
