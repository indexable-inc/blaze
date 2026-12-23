//! Live `btop`-inspired split-pane JIT execution monitor for `blaze run` (`DECSTBM` top scroll
//! region + bottom docked telemetry & JIT worker HUD).
//!
//! Pure `#![no_std]` `#![blaze::sans_io]` `#![forbid(unsafe_code)]` state machine (Rules 14 & 18):
//! - **Zero-flash `< 150 ms` grace window ([`SPLIT_GRACE_MS`]):** Buffers child PTY output in a
//!   bounded fixed-capacity [`OutputRing`] (default 64 KiB). If the child finishes before the
//!   grace expires and without filling the ring, [`SplitPane`] never enters split-pane mode and
//!   emits the exact child bytes untouched with zero ANSI chrome.
//! - **Top PTY scroll region (`DECSTBM`):** Rows `1..=top_rows` configured via
//!   `\x1b[1;<top_rows>r`; child PTY output flows straight here, preserving ANSI colors, wrapping,
//!   interactive output, and terminal scrollback.
//! - **Bottom docked `btop`-grade HUD:** Compact 2–4 rows (`(top_rows + 1)..=term_rows`) themed
//!   through [`crate::theme::Theme`] (Gruvbox Material warm sunset default, user-modifiable via
//!   `BLAZE_THEME` or `~/.config/blaze/theme.toml`):
//!   - **Row 0 (hairline):** `─── blaze jit · CPU [█████░░] 84% · C ▁▃▇██▇▆▅██▇▃██▇███ · IO 479 MB/s · MEM 68 MB · 32 syms (32 opt) · 11.6s ───`
//!   - **Rows 1–2:** Active `[jit]`/`[opt]` worker rows on the left paired with dense thermal
//!     CPU & Disk I/O rolling sparklines on the right; when JIT workers are idle, renders a crisp
//!     live execution line (`running · 14 thr · cpu ▁▂▄▆██▇█▇█ · io ▁▃▆██▇█▆ · R 479 MB/s · W 0 B/s · mem 68 MB`).
//!   - Wrapped in DEC synchronized updates (`\x1b[?2026h`…`\x1b[?2026l`), `DECSC`/`DECRC` cursor
//!     save/restore, and EL-only (`\x1b[K`) clearing — never `\x1b[2J`, zero flicker, and zero
//!     cursor bleed into the top pane.
//! - **Resize (`SIGWINCH`) & scrollback-preserving exit:** Recomputes `top_rows`, reports the new
//!   [`PaneSize`] for `TIOCSWINSZ`, updates `DECSTBM`, and on exit erases only the dock rows
//!   (`\x1b[<dock_start>;1H\x1b[J`) and resets `\x1b[r` with cursor restored to the end of child
//!   output.
//! - **Off-TTY / `NO_COLOR` / `CI` / `TERM=dumb` / tiny terminal (`rows < 6`):** Pure
//!   [`SplitMode::PassThrough`] emitting zero escape sequences.

use core::fmt::{self, Write as _};

use blaze_report::{
    palette::{Depth, Ground, Token},
    terminal::Terminal,
};

use crate::caps::{Caps, live};
use crate::core_meter::{bucket_pct, choose_cores_per_cell, mean_pct};
use crate::encode::{columns, fitting, write_timer};
use crate::run_line::{LineBuf, RUN_EVERY_MS, RUN_QUIET_MS};
use crate::theme::{Rgb, Theme};

/// Zero-flash grace window before entering split-pane mode (matches [`RUN_QUIET_MS`]).
pub const SPLIT_GRACE_MS: u64 = RUN_QUIET_MS;
/// Default bounded child-output ring capacity during the grace window (64 KiB, Rule 18).
pub const OUTPUT_RING_CAP: usize = 64 * 1024;
/// Minimum terminal rows required for split-pane mode (`4` top rows + `2` dock rows).
pub const MIN_SPLIT_ROWS: u16 = 6;
/// Minimum terminal columns required for split-pane mode.
pub const MIN_SPLIT_COLS: u16 = 20;
/// Minimum rows occupied by the bottom dock (1 hairline divider + 1 worker/status row).
pub const MIN_DOCK_ROWS: u16 = 2;
/// Default rows occupied by the bottom dock (1 hairline divider + 2 worker/telemetry rows).
pub const DEFAULT_DOCK_ROWS: u16 = 3;
/// Maximum rows occupied by the bottom dock (1 hairline divider + 3 worker/telemetry rows).
pub const MAX_DOCK_ROWS: u16 = 4;
/// Minimum rows reserved for the child's top scroll region.
pub const MIN_TOP_ROWS: u16 = 4;
/// Maximum concurrent active worker slots tracked for dock rendering.
pub const MAX_DOCK_WORKERS: usize = 8;
/// Maximum UTF-8 bytes stored for one worker's symbol label (tail-preserving).
pub const WORKER_SYM_BYTES: usize = 96;
/// Maximum logical core entries held in [`RunTelemetry`] (Rule 18 bound; `<= 32` cores render
/// 1 glyph per core, `33..=64` group 2-per-cell, and `> 64` fold cleanly on ingest).
pub const MAX_HUD_CORES: usize = 64;
/// Maximum per-core bar cells rendered on the hairline divider (`<= 32` cells stays scannable).
const MAX_CORE_BAR_CELLS: usize = 32;
/// Width of the horizontal total-CPU gauge (`[█████░░]`) on the hairline divider.
const CPU_GAUGE_CELLS: usize = 7;
/// Fixed length of the rolling CPU% and Disk I/O sparkline history rings inside [`SplitPane`].
pub const SPARKLINE_LEN: usize = 10;
/// Emergency raw escape sequence resetting scroll region, autowrap, and cursor visibility
/// (for panic hooks / crash cleanup without a `SplitPane` handle).
pub const LEAVE_SPLIT_EMERGENCY: &[u8] = b"\x1b[r\x1b[?7h\x1b[?25h";

/// Whether the environment and standard streams allow live split-pane mode: both `stdout` and
/// `stderr` must be live TTYs, [`live`] must allow live drawing (`!CI`, `!TF_BUILD`,
/// `!TERM=dumb`, `!BLAZE_UI=plain`), and `NO_COLOR` must not be set to a non-empty value.
pub fn split_pane_allowed<S: AsRef<str>>(
    var: impl Fn(&str) -> Option<S>,
    stdout_tty: bool,
    stderr_tty: bool,
) -> bool {
    if !stdout_tty || !stderr_tty {
        return false;
    }
    let no_color = var("NO_COLOR").is_some_and(|v| !v.as_ref().is_empty());
    if no_color {
        return false;
    }
    live(var, true)
}

/// 8-level vertical block glyph (`▁▂▃▄▅▆▇█`) or 8-level ASCII fallback (`._-:=+*#`) for a
/// `0..=100` utilization percentage.
pub const fn hud_block_glyph(pct: u8, unicode: bool) -> char {
    if unicode {
        crate::core_meter::core_load_glyph(pct, true)
    } else {
        match pct {
            0..5 => '.',
            5..20 => '_',
            20..35 => '-',
            35..50 => ':',
            50..62 => '=',
            62..74 => '+',
            74..85 => '*',
            _ => '#',
        }
    }
}

/// Maps a disk I/O throughput in bytes/second to a `0..=100` log-scale intensity percentage for
/// expressive sparklines and thermal coloring (pure `const fn`, zero floats):
/// - `0 B/s` → `0%`
/// - `1 KiB/s` → `10%`
/// - `1 MiB/s` → `55%`
/// - `128 MiB/s` → `86%`
/// - `479 MB/s` → `95%`
/// - `>= 1 GiB/s` → `100%`
pub const fn io_bps_to_pct(bps: u64) -> u8 {
    if bps == 0 {
        return 0;
    }
    let msb = bps.ilog2();
    if msb >= 30 {
        return 100;
    }
    if msb < 10 {
        // 1..1023 B/s -> 2..9% so small non-zero I/O still registers visibly.
        let pct = msb.strict_mul(7).strict_div(10).strict_add(2);
        let [low, ..] = pct.to_le_bytes();
        return low;
    }
    // Linearly map log2(bps) in [10.0, 30.0] (1 KiB/s .. 1 GiB/s) onto [10, 100] with 3-bit
    // sub-octave interpolation for smooth sparkline transitions.
    let [frac, ..] = bps.strict_shr(msb.strict_sub(3)).to_le_bytes();
    let frac = u32::from_le_bytes([frac & 0x7, 0, 0, 0]);
    let units = msb.strict_sub(10).strict_mul(8).strict_add(frac); // 0..160
    let pct = units.strict_mul(90).strict_add(80).strict_div(160).strict_add(10);
    let [low, ..] = pct.to_le_bytes();
    if pct > 100 { 100 } else { low }
}

/// Point-in-time host & child-process execution telemetry passed into [`SplitPane::on_tick`].
/// Zero heap allocation, bounded fixed arrays (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RunTelemetry {
    /// Per-core CPU busy percentages (`0..=100`).
    pub core_busy_pct: [u8; MAX_HUD_CORES],
    /// Number of valid core entries in `core_busy_pct` (`0..=MAX_HUD_CORES`).
    pub core_count: u8,
    /// Child process aggregate CPU% across cores (e.g. `84` for 0.84 cores, `920` for 9.2 cores).
    pub proc_cpu_pct: u16,
    /// Child process live disk read throughput in bytes/second.
    pub io_read_bps: u64,
    /// Child process live disk write throughput in bytes/second.
    pub io_write_bps: u64,
    /// Child process physical memory footprint in bytes (Rule 50).
    pub phys_footprint_bytes: u64,
    /// Live thread count of the child process.
    pub thread_count: u16,
}

/// Keep individual readings when they fit and let each display choose its bucket policy.
pub(super) fn fold_core_samples(
    output: &mut [u8; MAX_HUD_CORES],
    samples: &[u8],
    bucket: impl Fn(&[u8]) -> u8,
) -> u8 {
    let step = samples.chunks(MAX_HUD_CORES).len().max(1);
    let mut count = 0u8;
    for (dst, chunk) in output.iter_mut().zip(samples.chunks(step)) {
        *dst = match chunk {
            [pct] => (*pct).min(100),
            _ => bucket(chunk),
        };
        count = count.saturating_add(1);
    }
    count
}

impl RunTelemetry {
    /// Zeroed telemetry snapshot.
    pub const EMPTY: RunTelemetry = RunTelemetry {
        core_busy_pct: [0; MAX_HUD_CORES],
        core_count: 0,
        proc_cpu_pct: 0,
        io_read_bps: 0,
        io_write_bps: 0,
        phys_footprint_bytes: 0,
        thread_count: 0,
    };

    /// Populates `core_busy_pct` from `samples` (`0..=100` per logical core).
    ///
    /// For servers with `> MAX_HUD_CORES` (e.g. 128 cores), consecutive cores are folded in clean
    /// uniform buckets so every core contributes without exceeding [`MAX_HUD_CORES`].
    pub fn set_core_busy_pct(&mut self, samples: &[u8]) {
        self.core_count = fold_core_samples(&mut self.core_busy_pct, samples, bucket_pct);
    }

    /// Valid slice of per-core busy percentages.
    pub fn cores(&self) -> &[u8] {
        self.core_busy_pct.get(..usize::from(self.core_count)).unwrap_or(&self.core_busy_pct)
    }

    /// Rounded mean busy percentage (`0..=100`) across all reported logical cores.
    pub fn cores_mean_pct(&self) -> u8 {
        mean_pct(self.cores())
    }

    /// Process aggregate CPU% normalized cleanly to machine percentage (`0..=100%`).
    pub const fn normalized_proc_cpu_pct(&self) -> u8 {
        let denom = if self.core_count > 0 { u32::from_le_bytes([self.core_count, 0, 0, 0]) } else { 1 };
        let pct = crate::u16_to_u32(self.proc_cpu_pct).saturating_add(denom / 2).strict_div(denom);
        let [low, ..] = pct.to_le_bytes();
        if pct > 100 { 100 } else { low }
    }

    /// Effective machine-normalized CPU% (`0..=100%`) displayed on the header gauge and pushed
    /// into the rolling CPU sparkline.
    pub fn display_cpu_pct(&self) -> u8 {
        if self.core_count > 0 {
            let mean = self.cores_mean_pct();
            if mean > 0 || self.proc_cpu_pct == 0 {
                mean
            } else {
                self.normalized_proc_cpu_pct()
            }
        } else {
            self.normalized_proc_cpu_pct()
        }
    }

    /// Combined disk read + write throughput in bytes/second.
    pub const fn io_total_bps(&self) -> u64 {
        self.io_read_bps.saturating_add(self.io_write_bps)
    }
}

impl Default for RunTelemetry {
    fn default() -> RunTelemetry {
        RunTelemetry::EMPTY
    }
}

/// Fixed-capacity rolling history ring (`[u8; N]`) for live CPU% and Disk I/O sparklines.
/// Zero heap allocation (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SparklineRing<const N: usize = SPARKLINE_LEN> {
    buf: [u8; N],
    head: usize,
    len: usize,
}

impl<const N: usize> SparklineRing<N> {
    /// Empty rolling ring.
    pub const fn new() -> SparklineRing<N> {
        SparklineRing { buf: [0u8; N], head: 0, len: 0 }
    }

    /// Appends `pct` (clamped to `0..=100`), evicting the oldest sample when full.
    pub fn push(&mut self, pct: u8) {
        let val = pct.min(100);
        if let Some(slot) = self.buf.get_mut(self.len) {
            // The head only moves once the ring is full.
            *slot = val;
            self.len = self.len.strict_add(1);
        } else if let Some(slot) = self.buf.get_mut(self.head) {
            *slot = val;
            self.head = if self.head.strict_add(1) == N { 0 } else { self.head.strict_add(1) };
        }
    }

    /// Number of recorded samples (`0..=N`).
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether zero samples have been pushed.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the `idx`-th chronological sample (`0` = oldest, `len - 1` = newest), or `0` if
    /// out of range.
    pub const fn get(&self, idx: usize) -> u8 {
        if self.head >= N || idx >= self.len() {
            return 0;
        }
        let tail = N.strict_sub(self.head);
        let slot = if idx < tail { self.head.strict_add(idx) } else { idx.strict_sub(tail) };
        // Keep this const on Stage-0, where slice::get is not const.
        if slot >= N {
            return 0;
        }
        match self.buf.split_at(slot).1.first() {
            Some(&sample) => sample,
            None => 0,
        }
    }

    /// Whether any sample in the ring is non-zero.
    pub fn any_nonzero(&self) -> bool {
        let len = self.len();
        for i in 0..len {
            if self.get(i) > 0 {
                return true;
            }
        }
        false
    }

    /// Copies the chronological samples into the rightmost `len` slots of `out` (zero-padding on
    /// the left when fewer than `out.len()` samples have arrived, or taking the newest `out.len()`
    /// samples when `self.len() > out.len()`).
    pub fn copy_recent_into(&self, out: &mut [u8]) {
        for slot in out.iter_mut() {
            *slot = 0;
        }
        let have = self.len();
        let take = have.min(out.len());
        let src_start = have.saturating_sub(take);
        let dst_start = out.len().saturating_sub(take);
        for (dst, idx) in out.iter_mut().skip(dst_start).zip(src_start..have) {
            *dst = self.get(idx);
        }
    }
}

impl<const N: usize> Default for SparklineRing<N> {
    fn default() -> SparklineRing<N> {
        SparklineRing::new()
    }
}

/// Dimensions of a terminal or child PTY pane in character cells.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PaneSize {
    pub rows: u16,
    pub cols: u16,
}

/// Computed `DECSTBM` top-pane and bottom-dock geometry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SplitGeometry {
    pub term_rows: u16,
    pub term_cols: u16,
    /// Rows `1..=top_rows` belong to the child PTY (`DECSTBM` scroll region).
    pub top_rows: u16,
    /// First 1-based row of the bottom dock (`top_rows + 1`).
    pub dock_start: u16,
    /// Number of rows occupied by the bottom dock (`2..=4`).
    pub dock_rows: u16,
}

impl SplitGeometry {
    /// Computes a valid split geometry for `(term_rows, term_cols)` and `desired_dock_rows`, or
    /// `None` if the terminal is too small (`term_rows < 6 || term_cols < 20`).
    pub const fn compute(term_rows: u16, term_cols: u16, desired_dock_rows: u16) -> Option<SplitGeometry> {
        if term_rows < MIN_SPLIT_ROWS || term_cols < MIN_SPLIT_COLS {
            return None;
        }
        let clamped_want = if desired_dock_rows < MIN_DOCK_ROWS {
            MIN_DOCK_ROWS
        } else if desired_dock_rows > MAX_DOCK_ROWS {
            MAX_DOCK_ROWS
        } else {
            desired_dock_rows
        };
        let max_dock_for_term = term_rows.saturating_sub(MIN_TOP_ROWS);
        let dock_rows = if clamped_want <= max_dock_for_term { clamped_want } else { max_dock_for_term };
        if dock_rows < MIN_DOCK_ROWS {
            return None;
        }
        let top_rows = term_rows.saturating_sub(dock_rows);
        let dock_start = top_rows.saturating_add(1);
        Some(SplitGeometry { term_rows, term_cols, top_rows, dock_start, dock_rows })
    }

    /// Child PTY size matching the top scroll region.
    pub const fn child_size(self) -> PaneSize {
        PaneSize { rows: self.top_rows, cols: self.term_cols }
    }

    /// Number of worker/telemetry rows available beneath the hairline divider (`dock_rows - 1`).
    pub const fn worker_rows(self) -> usize {
        crate::u16_to_usize(self.dock_rows.saturating_sub(1))
    }
}

/// Fixed-capacity bounded FIFO byte ring used during the `< 150 ms` zero-flash grace window.
/// Zero allocation (`#![no_std]`, Rule 18).
pub struct OutputRing<const N: usize = OUTPUT_RING_CAP> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> OutputRing<N> {
    /// Empty ring with capacity `N`.
    pub const fn new() -> OutputRing<N> {
        OutputRing { buf: [0u8; N], len: 0 }
    }

    /// Fixed capacity in bytes.
    pub const fn cap(&self) -> usize {
        N
    }

    /// Currently buffered bytes.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether zero bytes are buffered.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Free byte capacity remaining before overflow.
    pub const fn remaining(&self) -> usize {
        N.saturating_sub(self.len)
    }

    /// Appends `bytes` if they fit within [`Self::remaining`], returning `true`. Returns `false`
    /// without modifying the ring when `bytes.len() > self.remaining()`.
    pub fn try_push(&mut self, bytes: &[u8]) -> bool {
        let Some(end) = self.len.checked_add(bytes.len()) else {
            return false;
        };
        let Some(dst) = self.buf.get_mut(self.len..end) else {
            return false;
        };
        // Grace output drains all at once, so its unread prefix never wraps.
        dst.copy_from_slice(bytes);
        self.len = end;
        true
    }

    /// Returns the buffered bytes in FIFO order as two contiguous slices (second empty when
    /// unwrapped).
    pub fn as_slices(&self) -> (&[u8], &[u8]) {
        (self.buf.get(..self.len).unwrap_or(&[]), &[])
    }

    /// Clears all buffered bytes.
    pub fn clear(&mut self) {
        self.len = 0;
    }
}

impl<const N: usize> Default for OutputRing<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// Compilation tier badge shown beside an active worker in the bottom dock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitTier {
    /// Tier-0 baseline JIT demand/speculative compilation (`[jit]`).
    Jit,
    /// Tier-1 background optimizing promotion (`[opt]`).
    Opt,
}

impl JitTier {
    /// Concise badge printed at the left of each worker row.
    pub const fn badge(self) -> &'static str {
        match self {
            JitTier::Jit => "[jit]",
            JitTier::Opt => "[opt]",
        }
    }
}

/// One live compiling worker rendered in the bottom dock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerSlot {
    pub worker_id: u16,
    pub tier: JitTier,
    pub started_ms: u64,
    bytes: [u8; WORKER_SYM_BYTES],
    len: u8,
    cut: bool,
}

impl WorkerSlot {
    /// Builds a slot keeping the UTF-8 tail of `symbol` so the function name is preserved.
    pub fn new(worker_id: u16, tier: JitTier, symbol: &str, started_ms: u64) -> WorkerSlot {
        let mut bytes = [0u8; WORKER_SYM_BYTES];
        let tail = crate::utf8_tail(symbol, WORKER_SYM_BYTES);
        let len = crate::copy_prefix(&mut bytes, tail, usize::from(u8::MAX));
        WorkerSlot {
            worker_id,
            tier,
            started_ms,
            bytes,
            len: u8::try_from(len).unwrap_or(u8::MAX),
            cut: len < symbol.len(),
        }
    }

    /// Stored symbol label.
    pub fn label(&self) -> &str {
        crate::stored_str(&self.bytes, usize::from(self.len))
    }

    /// Whether a leading prefix of the original symbol path was trimmed to fit [`WORKER_SYM_BYTES`].
    pub const fn is_cut(&self) -> bool {
        self.cut
    }
}

/// Fixed-capacity snapshot of active JIT/opt workers and symbol counters feeding the bottom dock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ActiveWorkerSlots {
    slots: [Option<WorkerSlot>; MAX_DOCK_WORKERS],
    active_count: u16,
    total_workers: u16,
    compiled_syms: u32,
    opt_syms: u32,
    version: u64,
}

impl ActiveWorkerSlots {
    /// Empty worker table with zero active workers and zero compiled symbols.
    pub const EMPTY: ActiveWorkerSlots = ActiveWorkerSlots {
        slots: [None; MAX_DOCK_WORKERS],
        active_count: 0,
        total_workers: 0,
        compiled_syms: 0,
        opt_syms: 0,
        version: 0,
    };

    /// Records the configured worker pool size (e.g. `18` on an 18-core Mac).
    pub fn set_total_workers(&mut self, total: u16) {
        if self.total_workers != total {
            self.total_workers = total;
            self.version = self.version.saturating_add(1);
        }
    }

    /// Marks `(worker_id, tier)` as actively compiling `symbol` since `now_ms`.
    pub fn begin_worker(&mut self, worker_id: u16, tier: JitTier, symbol: &str, now_ms: u64) {
        let entry = WorkerSlot::new(worker_id, tier, symbol, now_ms);
        for existing in self.slots.iter_mut().flatten() {
            if existing.worker_id == worker_id && existing.tier == tier {
                *existing = entry;
                self.version = self.version.saturating_add(1);
                return;
            }
        }
        self.active_count = self.active_count.saturating_add(1);
        for slot in &mut self.slots {
            if slot.is_none() {
                *slot = Some(entry);
                self.version = self.version.saturating_add(1);
                return;
            }
        }
        if let Some(last) = self.slots.last_mut() {
            *last = Some(entry);
        }
        self.version = self.version.saturating_add(1);
    }

    /// Marks `(worker_id, tier)` idle and increments the compiled symbol count if `compiled` is true.
    pub fn end_worker(&mut self, worker_id: u16, tier: JitTier, compiled: bool) {
        let mut found = false;
        for slot in &mut self.slots {
            if matches!(slot, Some(existing) if existing.worker_id == worker_id && existing.tier == tier) {
                *slot = None;
                found = true;
                break;
            }
        }
        // An unmatched end can retire an evicted worker, but never a visible one.
        if found || usize::from(self.active_count) > self.slots.iter().flatten().count() {
            self.active_count = self.active_count.saturating_sub(1);
        }
        if compiled {
            self.record_symbol(tier);
        } else {
            self.version = self.version.saturating_add(1);
        }
    }

    /// Increments symbol counters (for symbols served from cache or compiled on demand).
    pub fn record_symbol(&mut self, tier: JitTier) {
        match tier {
            JitTier::Jit => self.compiled_syms = self.compiled_syms.saturating_add(1),
            JitTier::Opt => self.opt_syms = self.opt_syms.saturating_add(1),
        }
        self.version = self.version.saturating_add(1);
    }

    /// Clears all active worker slots while retaining total compiled symbol counts.
    pub fn clear_active(&mut self) {
        self.slots = [None; MAX_DOCK_WORKERS];
        self.active_count = 0;
        self.version = self.version.saturating_add(1);
    }

    /// Total currently busy workers (may exceed [`MAX_DOCK_WORKERS`]).
    pub const fn active_count(&self) -> u16 {
        self.active_count
    }

    /// Configured worker pool size.
    pub const fn total_workers(&self) -> u16 {
        self.total_workers
    }

    /// Total Tier-0 JIT symbols served/compiled so far.
    pub const fn compiled_syms(&self) -> u32 {
        self.compiled_syms
    }

    /// Total Tier-1 optimizing symbols compiled so far.
    pub const fn opt_syms(&self) -> u32 {
        self.opt_syms
    }

    /// Monotonic mutation counter for dirty-checking dock redraws.
    pub const fn version(&self) -> u64 {
        self.version
    }

    /// Iterates visible active worker slots (`[jit]` demand/compile slots first, then `[opt]`).
    pub fn visible_slots(&self) -> [Option<WorkerSlot>; MAX_DOCK_WORKERS] {
        let mut out = [None; MAX_DOCK_WORKERS];
        let mut destinations = out.iter_mut();
        for tier in [JitTier::Jit, JitTier::Opt] {
            let matching = self.slots.iter().flatten().filter(|slot| slot.tier == tier);
            for (slot, dst) in matching.zip(destinations.by_ref()) {
                *dst = Some(*slot);
            }
        }
        out
    }
}

/// Byte sink receiving interleaved child bytes and ANSI dock updates from [`SplitPane`].
///
/// Raw child bytes may contain arbitrary non-UTF-8 byte sequences or split UTF-8 codepoints, so
/// [`SplitSink`] accepts raw `&[u8]` directly.
pub trait SplitSink {
    fn write_bytes(&mut self, bytes: &[u8]) -> fmt::Result;
}

/// Adapts a [`SplitSink`] into [`fmt::Write`] for emitting UTF-8 ANSI control sequences.
struct SinkFmt<'a>(&'a mut dyn SplitSink);

impl fmt::Write for SinkFmt<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0.write_bytes(s.as_bytes())
    }
}

/// Lifecycle phase of [`SplitPane`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SplitMode {
    /// Off-TTY, `NO_COLOR`, `CI`, `TERM=dumb`, or terminal too small: pure byte passthrough with
    /// zero ANSI escapes.
    PassThrough,
    /// Inside the `< 150 ms` grace window: buffering child output in [`OutputRing`].
    Grace,
    /// `DECSTBM` scroll region (`1..=top_rows`) and bottom dock (`dock_start..=term_rows`) are
    /// active on the terminal.
    Active,
    /// Child exited and terminal state was cleanly restored.
    Finished,
}

/// Options for constructing [`SplitPane`] (Rule 83).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SplitPaneOpts {
    pub caps: Caps,
    /// True when `NO_COLOR` is set or `--color never` was requested: forces pure pass-through.
    pub no_color: bool,
    /// Desired bottom dock height in rows (`2..=4`; default [`DEFAULT_DOCK_ROWS`]).
    pub dock_rows: u16,
    /// Zero-flash grace window in milliseconds (default [`SPLIT_GRACE_MS`]).
    pub grace_ms: u64,
    /// Color theme for the live HUD (default [`Theme::GRUVBOX`]).
    pub theme: Theme,
}

impl SplitPaneOpts {
    /// Standard defaults for `caps` and `no_color` (Gruvbox Material warm sunset theme).
    pub const fn new(caps: Caps, no_color: bool) -> SplitPaneOpts {
        SplitPaneOpts {
            caps,
            no_color,
            dock_rows: DEFAULT_DOCK_ROWS,
            grace_ms: SPLIT_GRACE_MS,
            theme: Theme::GRUVBOX,
        }
    }
}

/// Side-effect summary returned by each [`SplitPane`] transition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SplitStep {
    /// When `Some`, the host driver must call `blaze_sys::tty::set_winsize` on the child PTY.
    pub child_winsize: Option<PaneSize>,
    /// Whether any bytes were written to the [`SplitSink`].
    pub emitted: bool,
}

impl SplitStep {
    const QUIET: SplitStep = SplitStep { child_winsize: None, emitted: false };
}

/// Track only where a dock frame can start. Never buffer child strings (OSC,
/// DCS, SOS, PM, APC), which may be arbitrarily long or contain binary data.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fragment {
    Ground,
    Utf8(u8),
    Escape,
    Intermediate,
    Csi,
    PrivateMode { value: u16, has_sync: bool },
    OtherCsi,
    DcsPrefix(usize),
    ControlString { osc: bool, tmux: bool, esc: bool },
}

impl Fragment {
    fn advance(self, byte: u8, synchronized: &mut bool) -> Self {
        use Fragment::{ControlString, Csi, DcsPrefix, Escape, Ground, Intermediate, OtherCsi, PrivateMode, Utf8};

        if matches!(byte, 0x18 | 0x1a) {
            return Ground; // CAN, SUB
        }
        if byte == 0x1b && !matches!(self, ControlString { .. } | DcsPrefix(_)) {
            return Escape;
        }
        match self {
            Utf8(left) if (0x80..=0xbf).contains(&byte) => {
                if left > 1 { Utf8(left.strict_sub(1)) } else { Ground }
            }
            Ground | Utf8(_) => match byte {
                0xc2..=0xdf => Utf8(1),
                0xe0..=0xef => Utf8(2),
                0xf0..=0xf4 => Utf8(3),
                0x00..=0xc1 | 0xf5..=0xff => Ground,
            },
            Escape | Intermediate => match byte {
                b'[' if self == Escape => Csi,
                b'P' if self == Escape => DcsPrefix(0),
                b']' | b'X' | b'^' | b'_' if self == Escape => {
                    ControlString { osc: byte == b']', tmux: false, esc: false }
                }
                0x20..=0x2f => Intermediate,
                0x30..=0x7e => Ground,
                0x00..=0x1f | 0x7f..=0xff => self,
            },
            Csi | PrivateMode { .. } | OtherCsi if byte < 0x20 || byte == 0x7f => self,
            Csi if byte == b'?' => PrivateMode { value: 0, has_sync: false },
            Csi | OtherCsi => if (0x40..=0x7e).contains(&byte) { Ground } else { OtherCsi },
            // DECSET and DECRST can change several modes in one sequence.
            PrivateMode { value, has_sync } => match byte {
                b'0'..=b'9' => PrivateMode {
                    value: value.saturating_mul(10).saturating_add(u16::from(byte.strict_sub(b'0'))),
                    has_sync,
                },
                b';' => PrivateMode { value: 0, has_sync: has_sync || value == 2026 },
                0x40..=0x7e => {
                    if (has_sync || value == 2026) && matches!(byte, b'h' | b'l') {
                        *synchronized = byte == b'h';
                    }
                    Ground
                }
                _ => OtherCsi,
            },
            DcsPrefix(n) => {
                const TMUX: &[u8] = b"tmux;";
                if TMUX.get(n) != Some(&byte) {
                    ControlString { osc: false, tmux: false, esc: byte == 0x1b }
                } else if n.strict_add(1) == TMUX.len() {
                    ControlString { osc: false, tmux: true, esc: false }
                } else {
                    DcsPrefix(n.strict_add(1))
                }
            }
            ControlString { osc, tmux, esc } => {
                if (osc && byte == 7) || (esc && byte == b'\\') {
                    Ground
                } else {
                    // tmux doubles embedded ESC bytes, including an inner ST.
                    ControlString { osc, tmux, esc: byte == 0x1b && !(tmux && esc) }
                }
            }
        }
    }
}

/// Sans-IO live split-pane coordinator over a bounded [`OutputRing`] and rolling telemetry rings.
pub struct SplitPane<const N: usize = OUTPUT_RING_CAP> {
    mode: SplitMode,
    caps: Caps,
    no_color: bool,
    desired_dock_rows: u16,
    grace_ms: u64,
    began_ms: u64,
    theme: Theme,
    geom: Option<SplitGeometry>,
    ring: OutputRing<N>,
    fragment: Fragment,
    child_sync: bool,
    telemetry: Option<RunTelemetry>,
    telemetry_version: u64,
    cpu_spark: SparklineRing<SPARKLINE_LEN>,
    io_spark: SparklineRing<SPARKLINE_LEN>,
    last_dock_draw_ms: u64,
    last_dock_version: u64,
    last_dock_telemetry_version: u64,
    last_dock_tenth: u64,
    dock_drawn: bool,
}

impl<const N: usize> SplitPane<N> {
    /// Creates a new [`SplitPane`] starting at `began_ms`.
    pub const fn new(opts: SplitPaneOpts, began_ms: u64) -> SplitPane<N> {
        let geom = if opts.caps.live && !opts.no_color {
            SplitGeometry::compute(opts.caps.rows, opts.caps.cols, opts.dock_rows)
        } else {
            None
        };
        let mode = if geom.is_some() { SplitMode::Grace } else { SplitMode::PassThrough };
        SplitPane {
            mode,
            caps: opts.caps,
            no_color: opts.no_color,
            desired_dock_rows: opts.dock_rows,
            grace_ms: opts.grace_ms,
            began_ms,
            theme: opts.theme,
            geom,
            ring: OutputRing::new(),
            fragment: Fragment::Ground,
            child_sync: false,
            telemetry: None,
            telemetry_version: 0,
            cpu_spark: SparklineRing::new(),
            io_spark: SparklineRing::new(),
            last_dock_draw_ms: began_ms,
            last_dock_version: u64::MAX,
            last_dock_telemetry_version: u64::MAX,
            last_dock_tenth: u64::MAX,
            dock_drawn: false,
        }
    }

    /// Current lifecycle mode.
    pub const fn mode(&self) -> SplitMode {
        self.mode
    }

    /// Active split geometry, or `None` in [`SplitMode::PassThrough`].
    pub const fn geometry(&self) -> Option<SplitGeometry> {
        self.geom
    }

    /// Active HUD color theme.
    pub const fn theme(&self) -> Theme {
        self.theme
    }

    /// Updates the HUD color theme dynamically (e.g. for live theme preview or hot reload).
    pub fn set_theme(&mut self, theme: Theme) {
        if self.theme != theme {
            self.theme = theme;
            self.telemetry_version = self.telemetry_version.saturating_add(1);
        }
    }

    /// Latest recorded execution telemetry sample, if any.
    pub const fn telemetry(&self) -> Option<&RunTelemetry> {
        self.telemetry.as_ref()
    }

    /// Rolling CPU% sparkline history ring.
    pub const fn cpu_sparkline(&self) -> &SparklineRing<SPARKLINE_LEN> {
        &self.cpu_spark
    }

    /// Rolling Disk I/O sparkline history ring.
    pub const fn io_sparkline(&self) -> &SparklineRing<SPARKLINE_LEN> {
        &self.io_spark
    }

    /// Initial child PTY window size to pass to `blaze_sys::tty::openpty`.
    pub const fn initial_child_size(&self) -> PaneSize {
        match self.geom {
            Some(geom) => geom.child_size(),
            None => PaneSize { rows: self.caps.rows, cols: self.caps.cols },
        }
    }

    /// Buffered bytes currently held in the grace ring.
    pub const fn buffered_len(&self) -> usize {
        self.ring.len()
    }

    /// Next injected-clock millisecond when [`Self::on_tick`] has work to do, or `None`.
    pub const fn next_deadline_ms(&self) -> Option<u64> {
        match self.mode {
            SplitMode::Grace => self.began_ms.checked_add(self.grace_ms),
            SplitMode::Active if self.child_busy() => None,
            SplitMode::Active => self.last_dock_draw_ms.checked_add(RUN_EVERY_MS),
            SplitMode::PassThrough | SplitMode::Finished => None,
        }
    }

    const fn child_busy(&self) -> bool {
        self.child_sync || !matches!(self.fragment, Fragment::Ground)
    }

    /// Processes a chunk of bytes read from the child PTY master at `now_ms`.
    pub fn on_child_output(
        &mut self,
        now_ms: u64,
        bytes: &[u8],
        workers: &ActiveWorkerSlots,
        terminal: &Terminal,
        sink: &mut dyn SplitSink,
    ) -> Result<SplitStep, fmt::Error> {
        match self.mode {
            SplitMode::PassThrough | SplitMode::Finished => {
                if bytes.is_empty() {
                    return Ok(SplitStep::QUIET);
                }
                sink.write_bytes(bytes)?;
                Ok(SplitStep { child_winsize: None, emitted: true })
            }
            SplitMode::Grace => {
                self.observe_child(bytes);
                let expired = now_ms.saturating_sub(self.began_ms) >= self.grace_ms;
                if !expired && self.ring.try_push(bytes) {
                    return Ok(SplitStep::QUIET);
                }
                self.activate(now_ms, bytes, workers, terminal, sink)?;
                Ok(SplitStep { child_winsize: None, emitted: true })
            }
            SplitMode::Active => {
                let mut emitted = false;
                if !bytes.is_empty() {
                    sink.write_bytes(bytes)?;
                    self.observe_child(bytes);
                    emitted = true;
                }
                if !self.child_busy() && self.geom.is_some_and(|g| {
                    g.term_rows != self.caps.rows || g.term_cols != self.caps.cols
                }) {
                    // SIGWINCH already informed the PTY. Apply only the latest
                    // requested geometry to the terminal at this boundary.
                    self.on_resize(now_ms, self.caps.rows, self.caps.cols, workers, terminal, sink)?;
                    return Ok(SplitStep { child_winsize: None, emitted: true });
                }
                if self.should_redraw_dock(now_ms, workers) {
                    self.draw_dock(now_ms, workers, terminal, sink, None)?;
                    emitted = true;
                }
                Ok(SplitStep { child_winsize: None, emitted })
            }
        }
    }

    /// Advances time to `now_ms` with an optional fresh [`RunTelemetry`] sample: enters
    /// split-pane when the grace window expires, updates rolling CPU/IO sparklines, and refreshes
    /// the bottom dock when workers, telemetry, or the elapsed timer changed.
    pub fn on_tick(
        &mut self,
        now_ms: u64,
        workers: &ActiveWorkerSlots,
        telemetry: Option<&RunTelemetry>,
        terminal: &Terminal,
        sink: &mut dyn SplitSink,
    ) -> Result<SplitStep, fmt::Error> {
        if let Some(sample) = telemetry {
            self.record_telemetry(sample);
        }
        match self.mode {
            SplitMode::PassThrough | SplitMode::Finished => Ok(SplitStep::QUIET),
            SplitMode::Grace => {
                if now_ms.saturating_sub(self.began_ms) >= self.grace_ms {
                    self.activate(now_ms, &[], workers, terminal, sink)?;
                    Ok(SplitStep { child_winsize: None, emitted: true })
                } else {
                    Ok(SplitStep::QUIET)
                }
            }
            SplitMode::Active => {
                if self.should_redraw_dock(now_ms, workers) {
                    self.draw_dock(now_ms, workers, terminal, sink, None)?;
                    Ok(SplitStep { child_winsize: None, emitted: true })
                } else {
                    Ok(SplitStep::QUIET)
                }
            }
        }
    }

    /// Handles a terminal resize (`SIGWINCH`) to `(term_rows, term_cols)`.
    pub fn on_resize(
        &mut self,
        now_ms: u64,
        term_rows: u16,
        term_cols: u16,
        workers: &ActiveWorkerSlots,
        terminal: &Terminal,
        sink: &mut dyn SplitSink,
    ) -> Result<SplitStep, fmt::Error> {
        self.caps.rows = term_rows;
        self.caps.cols = term_cols;
        let full = PaneSize { rows: term_rows, cols: term_cols };
        let next = if self.caps.live && !self.no_color {
            SplitGeometry::compute(term_rows, term_cols, self.desired_dock_rows)
        } else {
            None
        };
        let child_winsize = Some(next.map_or(full, SplitGeometry::child_size));
        match self.mode {
            SplitMode::Finished => Ok(SplitStep::QUIET),
            SplitMode::PassThrough => Ok(SplitStep { child_winsize: Some(full), emitted: false }),
            SplitMode::Grace => {
                self.geom = next;
                let emitted = if next.is_none() {
                    self.mode = SplitMode::PassThrough;
                    self.flush_ring_raw(sink)?
                } else {
                    false
                };
                Ok(SplitStep { child_winsize, emitted })
            }
            SplitMode::Active if self.child_busy() => Ok(SplitStep { child_winsize, emitted: false }),
            SplitMode::Active => {
                let old = self.geom;
                self.geom = next;
                if next.is_some() {
                    self.draw_dock(now_ms, workers, terminal, sink, old)?;
                } else {
                    if let Some(g) = old {
                        encode_teardown(g, self.caps, sink)?;
                    }
                    self.mode = SplitMode::PassThrough;
                    self.dock_drawn = false;
                }
                Ok(SplitStep { child_winsize, emitted: true })
            }
        }
    }

    /// Finishes the run cleanly (child exit, `Ctrl-C`, or parent error):
    /// - In [`SplitMode::Grace`]: flushes buffered child bytes verbatim with ZERO escape sequences.
    /// - In [`SplitMode::Active`]: clears ONLY the bottom dock rows (`\x1b[<dock_start>;1H\x1b[J`),
    ///   resets `DECSTBM` (`\x1b[r`), and restores cursor to the end of child output.
    pub fn on_exit(&mut self, sink: &mut dyn SplitSink) -> Result<SplitStep, fmt::Error> {
        let step = match self.mode {
            SplitMode::Grace => {
                let emitted = self.flush_ring_raw(sink)?;
                SplitStep { child_winsize: None, emitted }
            }
            SplitMode::Active => {
                if let Some(geom) = self.geom {
                    if !matches!(self.fragment, Fragment::Ground) {
                        // EOF: cancel a truncated control before restoring the scroll region.
                        sink.write_bytes(b"\x18\x1b\\")?;
                    }
                    encode_teardown(geom, self.caps, sink)?;
                    self.dock_drawn = false;
                    SplitStep { child_winsize: None, emitted: true }
                } else {
                    SplitStep::QUIET
                }
            }
            SplitMode::PassThrough | SplitMode::Finished => SplitStep::QUIET,
        };
        self.mode = SplitMode::Finished;
        Ok(step)
    }

    fn observe_child(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.fragment = self.fragment.advance(byte, &mut self.child_sync);
        }
    }

    fn record_telemetry(&mut self, sample: &RunTelemetry) {
        self.telemetry = Some(*sample);
        self.cpu_spark.push(sample.display_cpu_pct());
        self.io_spark.push(io_bps_to_pct(sample.io_total_bps()));
        self.telemetry_version = self.telemetry_version.saturating_add(1);
    }

    fn flush_ring_raw(&mut self, sink: &mut dyn SplitSink) -> Result<bool, fmt::Error> {
        if self.ring.is_empty() {
            return Ok(false);
        }
        sink.write_bytes(self.ring.as_slices().0)?;
        self.ring.clear();
        Ok(true)
    }

    fn activate(
        &mut self,
        now_ms: u64,
        extra_child_bytes: &[u8],
        workers: &ActiveWorkerSlots,
        terminal: &Terminal,
        sink: &mut dyn SplitSink,
    ) -> Result<(), fmt::Error> {
        let Some(geom) = self.geom else {
            self.mode = SplitMode::PassThrough;
            let _ = self.flush_ring_raw(sink)?;
            if !extra_child_bytes.is_empty() {
                sink.write_bytes(extra_child_bytes)?;
            }
            return Ok(());
        };
        self.mode = SplitMode::Active;

        // 1. Reserve `dock_rows` blank rows at the bottom without clobbering existing scrollback,
        //    then configure `DECSTBM` (`1..=top_rows`) while keeping the cursor at its top-pane spot.
        {
            let mut out = SinkFmt(sink);
            out.write_str("\x1b[?2026h")?;
            for _ in 0..geom.dock_rows {
                out.write_str("\n")?;
            }
            write!(out, "\x1b[{}A\x1b7\x1b[1;{}r\x1b8\x1b[?2026l", geom.dock_rows, geom.top_rows)?;
        }

        // 2. Flush any child bytes buffered during the grace window + newly arrived bytes directly
        //    into the top `DECSTBM` scroll region.
        let _ = self.flush_ring_raw(sink)?;
        if !extra_child_bytes.is_empty() {
            sink.write_bytes(extra_child_bytes)?;
        }

        // 3. Render the initial bottom dock cleanly (saving/restoring the top-pane cursor).
        if self.child_busy() {
            return Ok(());
        }
        self.draw_dock(now_ms, workers, terminal, sink, None)
    }

    fn should_redraw_dock(&self, now_ms: u64, workers: &ActiveWorkerSlots) -> bool {
        if self.child_busy() {
            return false;
        }
        if !self.dock_drawn {
            return true;
        }
        if now_ms.saturating_sub(self.last_dock_draw_ms) < RUN_EVERY_MS {
            return false;
        }
        let tenth = now_ms.saturating_sub(self.began_ms) / 100;
        workers.version() != self.last_dock_version
            || self.telemetry_version != self.last_dock_telemetry_version
            || tenth != self.last_dock_tenth
    }

    fn draw_dock(
        &mut self,
        now_ms: u64,
        workers: &ActiveWorkerSlots,
        terminal: &Terminal,
        sink: &mut dyn SplitSink,
        resized_from: Option<SplitGeometry>,
    ) -> Result<(), fmt::Error> {
        let Some(geom) = self.geom else {
            return Ok(());
        };
        let elapsed_ms = now_ms.saturating_sub(self.began_ms);
        let mut out = SinkFmt(sink);
        out.write_str("\x1b[?2026h\x1b7\x1b[?7l")?;
        if let Some(old) = resized_from {
            let clear_from = old.dock_start.min(geom.dock_start);
            write!(out, "\x1b[{clear_from};1H\x1b[J\x1b[1;{}r", geom.top_rows)?;
        }
        let ctx = DockRenderCtx {
            geom,
            unicode: self.caps.unicode,
            elapsed_ms,
            workers,
            telemetry: self.telemetry.as_ref(),
            cpu_spark: &self.cpu_spark,
            io_spark: &self.io_spark,
            theme: self.theme,
            terminal,
        };
        encode_dock_rows(&ctx, &mut out)?;
        out.write_str("\x1b[0m\x1b[?7h\x1b8\x1b[?2026l")?;
        self.last_dock_draw_ms = now_ms;
        self.last_dock_version = workers.version();
        self.last_dock_telemetry_version = self.telemetry_version;
        self.last_dock_tenth = elapsed_ms / 100;
        self.dock_drawn = true;
        Ok(())
    }
}

/// Read-only render context passed across pure dock encoders.
struct DockRenderCtx<'a> {
    geom: SplitGeometry,
    unicode: bool,
    elapsed_ms: u64,
    workers: &'a ActiveWorkerSlots,
    telemetry: Option<&'a RunTelemetry>,
    cpu_spark: &'a SparklineRing<SPARKLINE_LEN>,
    io_spark: &'a SparklineRing<SPARKLINE_LEN>,
    theme: Theme,
    terminal: &'a Terminal,
}

/// Emits synchronized scrollback-preserving teardown: clears ONLY the dock rows
/// (`dock_start..=term_rows`), resets `DECSTBM` (`\x1b[r`), re-enables autowrap and cursor,
/// and restores cursor to the exact end of the child's last output line.
fn encode_teardown(geom: SplitGeometry, caps: Caps, sink: &mut dyn SplitSink) -> fmt::Result {
    let mut out = SinkFmt(sink);
    out.write_str("\x1b[?2026h\x1b7")?;
    // After a shrink, CUP beyond the last row would erase child output there.
    if caps.cols != 0 && geom.dock_start <= caps.rows {
        write!(out, "\x1b[{};1H\x1b[J", geom.dock_start)?;
    }
    out.write_str("\x1b[r\x1b[?7h\x1b[?25h\x1b8\x1b[?2026l")
}

/// Renders all bottom dock rows strictly inside `geom.dock_start..=geom.term_rows`, clamped to
/// `geom.term_cols - 1` display columns via `blaze_unicode` with EL (`\x1b[K`) clearing.
fn encode_dock_rows(ctx: &DockRenderCtx<'_>, out: &mut dyn fmt::Write) -> fmt::Result {
    let budget = usize::from(ctx.geom.term_cols).saturating_sub(1);

    // Row 0: themed hairline divider with live CPU gauge, per-core block strip, IO, MEM, syms, timer.
    write!(out, "\x1b[{};1H", ctx.geom.dock_start)?;
    encode_divider_row(ctx, budget, out)?;
    out.write_str("\x1b[K")?;

    // Remaining rows: active JIT/opt workers + right-aligned sparklines, or live execution line.
    let visible = ctx.workers.visible_slots();
    let visible_count = visible.iter().flatten().count();
    let dock = ctx.geom.dock_start..=ctx.geom.term_rows;
    for (row_idx, term_row) in dock.skip(1).enumerate() {
        write!(out, "\x1b[{term_row};1H")?;
        if let Some(slot) = visible.get(row_idx).and_then(|s| *s) {
            encode_worker_row(ctx, budget, row_idx, &slot, out)?;
        } else if visible_count == 0 {
            if row_idx == 0 {
                if let Some(telem) = ctx.telemetry {
                    encode_running_telemetry_row(ctx, telem, budget, out)?;
                } else {
                    encode_idle_row(ctx, budget, "idle", out)?;
                }
            } else if row_idx == 1 && ctx.telemetry.is_some() {
                let total_syms = ctx.workers.compiled_syms().saturating_add(ctx.workers.opt_syms());
                if total_syms > 0 {
                    encode_idle_row(ctx, budget, "jit idle", out)?;
                }
            }
        } else if row_idx == visible_count {
            if let Some(telem) = ctx.telemetry {
                encode_running_telemetry_row(ctx, telem, budget, out)?;
            }
        }
        out.write_str("\x1b[K")?;
    }
    Ok(())
}

/// Renders Row 0 (hairline divider) strictly within `budget` columns, progressively shedding
/// optional telemetry chips on narrow terminals so it never wraps or truncates mid-token.
fn encode_divider_row(ctx: &DockRenderCtx<'_>, budget: usize, out: &mut dyn fmt::Write) -> fmt::Result {
    if budget == 0 {
        return Ok(());
    }
    let rule_char = if ctx.unicode { '─' } else { '-' };
    let sep = if ctx.unicode { " · " } else { " - " };
    let sep_w = columns(sep);

    // Pre-format compact timer (` · 11.6s `).
    let mut timer_buf = LineBuf::<19>::new();
    write_timer(&mut timer_buf, ctx.elapsed_ms)?;
    let timer_str = timer_buf.as_str();
    let timer_w = crate::row_width([sep_w, columns(timer_str), 1])?; // sep + timer + trailing space

    let lead_cols = if budget >= 24 { 3 } else { 1 };
    let mut used = write_rule_run(out, ctx.theme, ctx.terminal, rule_char, lead_cols)?;

    let title = " blaze jit";
    let title_w = columns(title);
    if crate::row_width([used, title_w])? <= budget {
        ctx.theme
            .write_styled(out, ctx.terminal, ctx.theme.accent, Token::Running, true, title)?;
        used = used.strict_add(title_w);
    } else {
        used = used.strict_add(fitting(out, title, budget.saturating_sub(used))?);
        return fill_trailing_rule(out, ctx.theme, ctx.terminal, rule_char, budget, used);
    }

    // Reserve room for timer if it fits; on ultra-narrow terminals (< 22 cols) we may fit timer alone.
    let show_timer = crate::row_width([used, timer_w])? <= budget;
    let reserve_end = if show_timer { timer_w } else { 0 };
    let avail = |u: usize| budget.saturating_sub(u).saturating_sub(reserve_end);

    // Segment 1: active JIT worker ratio (`2/18 workers`) when actively compiling or pre-telemetry.
    let show_workers_chip = ctx.workers.active_count() > 0
        || (ctx.telemetry.is_none() && ctx.workers.total_workers() > 0);
    if show_workers_chip {
        let mut wbuf = LineBuf::<32>::new();
        if ctx.workers.total_workers() > 0 {
            write!(wbuf, "{}/{} workers", ctx.workers.active_count(), ctx.workers.total_workers())?;
        } else if ctx.workers.active_count() > 0 {
            write!(wbuf, "{} active", ctx.workers.active_count())?;
        }
        let ws = wbuf.as_str();
        let ww = crate::row_width([sep_w, columns(ws)])?;
        if !ws.is_empty() && ww <= avail(used) {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, ws)?;
            used = used.strict_add(ww);
        }
    }

    // Segment 2 & 3: CPU horizontal gauge (`CPU [█████░░] 84%`) + per-core block meter (`C ▁▃▇█...`).
    if let Some(telem) = ctx.telemetry {
        let cpu_pct = telem.display_cpu_pct();
        let mut pct_buf = LineBuf::<8>::new();
        write!(pct_buf, "{cpu_pct}%")?;
        let pct_str = pct_buf.as_str();
        let pct_w = pct_str.len();

        // Full horizontal gauge: ` · CPU [█████░░] 84%`
        let full_cpu_w = crate::row_width([sep_w, 4, CPU_GAUGE_CELLS, 2, 1, pct_w])?;
        // Compact CPU: ` · CPU 84%`
        let short_cpu_w = crate::row_width([sep_w, 4, pct_w])?;
        if full_cpu_w <= avail(used) {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "CPU ")?;
            write_cpu_gauge(out, ctx.theme, ctx.terminal, ctx.unicode, cpu_pct)?;
            out.write_char(' ')?;
            ctx.theme.write_styled(
                out,
                ctx.terminal,
                ctx.theme.thermal_color(cpu_pct),
                Theme::thermal_token(cpu_pct),
                true,
                pct_str,
            )?;
            used = used.strict_add(full_cpu_w);
        } else if short_cpu_w <= avail(used) {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "CPU ")?;
            ctx.theme.write_styled(
                out,
                ctx.terminal,
                ctx.theme.thermal_color(cpu_pct),
                Theme::thermal_token(cpu_pct),
                true,
                pct_str,
            )?;
            used = used.strict_add(short_cpu_w);
        }

        // Per-core vertical block meter: ` · C ▁▃▇██▇▆▅██▇▃██▇███`
        let cores = telem.cores();
        if !cores.is_empty() {
            let room_for_cells = avail(used).saturating_sub(crate::row_width([sep_w, 2])?); // ` · C `
            let max_cells = room_for_cells.min(MAX_CORE_BAR_CELLS);
            let preferred_group = if cores.len() <= MAX_CORE_BAR_CELLS { 1 } else { 2 };
            let min_cells = cores.len().min(8);
            if max_cells >= min_cells {
                let group = choose_cores_per_cell::<8>(cores.len(), max_cells).max(preferred_group);
                let cells = cores.chunks(group).len().min(max_cells);
                let w = crate::row_width([sep_w, 2, cells])?;
                if cells > 0 && w <= avail(used) {
                    write_sep(out, ctx.theme, ctx.terminal, sep)?;
                    ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "C ")?;
                    write_per_core_strip(out, ctx.theme, ctx.terminal, ctx.unicode, cores, group, cells)?;
                    used = used.strict_add(w);
                }
            }
        }

        // Segment 4: Disk I/O throughput (` · IO 479 MB/s`) when non-zero.
        let io_total = telem.io_total_bps();
        if io_total > 0 {
            let mut io_buf = LineBuf::<20>::new();
            write_rate_bps(&mut io_buf, io_total)?;
            let io_str = io_buf.as_str();
            let io_w = crate::row_width([sep_w, 3, io_str.len()])?; // ` · IO <rate>`
            if io_w <= avail(used) {
                let io_pct = io_bps_to_pct(io_total);
                write_sep(out, ctx.theme, ctx.terminal, sep)?;
                ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "IO ")?;
                ctx.theme.write_styled(
                    out,
                    ctx.terminal,
                    ctx.theme.thermal_color(io_pct),
                    Theme::thermal_token(io_pct),
                    false,
                    io_str,
                )?;
                used = used.strict_add(io_w);
            }
        }

        // Segment 5: Physical memory footprint (` · MEM 68 MB`, Rule 50).
        if telem.phys_footprint_bytes > 0 {
            let mut mem_buf = LineBuf::<16>::new();
            write_bytes_human(&mut mem_buf, telem.phys_footprint_bytes)?;
            let mem_str = mem_buf.as_str();
            let mem_w = crate::row_width([sep_w, 4, mem_str.len()])?; // ` · MEM <size>`
            if mem_w <= avail(used) {
                write_sep(out, ctx.theme, ctx.terminal, sep)?;
                ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "MEM ")?;
                ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, mem_str)?;
                used = used.strict_add(mem_w);
            }
        }
    }

    // Segment 6: Compiled / optimized symbol counters (` · 32 syms (32 opt)` -> fallback ` · 32 syms`).
    let total_syms = ctx.workers.compiled_syms().saturating_add(ctx.workers.opt_syms());
    if total_syms > 0 {
        let mut sym_main = LineBuf::<20>::new();
        write!(sym_main, "{total_syms} syms")?;
        let sym_s = sym_main.as_str();
        let mut opt_tag = LineBuf::<20>::new();
        if ctx.workers.opt_syms() > 0 {
            write!(opt_tag, " ({} opt)", ctx.workers.opt_syms())?;
        }
        let opt_s = opt_tag.as_str();
        let full_w = crate::row_width([sep_w, sym_s.len(), opt_s.len()])?;
        let short_w = crate::row_width([sep_w, sym_s.len()])?;
        if !opt_s.is_empty() && full_w <= avail(used) {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Dim, false, sym_s)?;
            ctx.theme
                .write_styled(out, ctx.terminal, ctx.theme.accent_alt, Token::Waiting, false, opt_s)?;
            used = used.strict_add(full_w);
        } else if short_w <= avail(used) {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Dim, false, sym_s)?;
            used = used.strict_add(short_w);
        }
    }

    // Segment 7: Compact elapsed timer (` · 11.6s `).
    if show_timer && crate::row_width([used, timer_w])? <= budget {
        write_sep(out, ctx.theme, ctx.terminal, sep)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, timer_str)?;
        out.write_char(' ')?;
        used = used.strict_add(timer_w);
    } else if crate::row_width([used, 1])? <= budget {
        out.write_char(' ')?;
        used = used.strict_add(1);
    }

    fill_trailing_rule(out, ctx.theme, ctx.terminal, rule_char, budget, used)
}

/// Renders one active `[jit]`/`[opt]` worker row on the left, paired with a right-aligned dense
/// thermal sparkline or live I/O + memory summary chip when terminal width permits.
fn encode_worker_row(
    ctx: &DockRenderCtx<'_>,
    budget: usize,
    row_idx: usize,
    slot: &WorkerSlot,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    if budget == 0 {
        return Ok(());
    }
    let sep = if ctx.unicode { " · " } else { " - " };
    let sep_w = columns(sep);

    // Decide optional right-aligned telemetry chip while reserving >= 28 cols for the left symbol.
    const MIN_LEFT_FOR_CHIP: usize = 28;
    enum RightChip {
        None,
        CpuAndIoSpark,
        CpuSparkOnly,
        IoReadWriteMem,
        ThreadsAndMem,
    }

    let (chip, right_w) = match (ctx.telemetry, row_idx) {
        (Some(_), 0) => {
            // `cpu <10> · io <8>` -> 4 + 10 + sep_w + 3 + 8 = 25 + sep_w
            let full_w = crate::row_width([4, SPARKLINE_LEN, sep_w, 3, 8])?;
            // `cpu <10>` -> 14
            let cpu_only_w = 4 + SPARKLINE_LEN;
            if budget >= crate::row_width([MIN_LEFT_FOR_CHIP, 2, full_w])? {
                (RightChip::CpuAndIoSpark, full_w)
            } else if budget >= crate::row_width([MIN_LEFT_FOR_CHIP, 2, cpu_only_w])? {
                (RightChip::CpuSparkOnly, cpu_only_w)
            } else {
                (RightChip::None, 0)
            }
        }
        (Some(telem), 1) => {
            let mut rw_buf = LineBuf::<68>::new();
            format_rw_mem_chip(&mut rw_buf, telem, sep)?;
            let full_w = columns(rw_buf.as_str());
            let mut tm_buf = LineBuf::<33>::new();
            format_thr_mem_chip(&mut tm_buf, telem, sep)?;
            let short_w = columns(tm_buf.as_str());
            if full_w > 0 && budget >= crate::row_width([MIN_LEFT_FOR_CHIP, 2, full_w])? {
                (RightChip::IoReadWriteMem, full_w)
            } else if short_w > 0 && budget >= crate::row_width([MIN_LEFT_FOR_CHIP, 2, short_w])? {
                (RightChip::ThreadsAndMem, short_w)
            } else {
                (RightChip::None, 0)
            }
        }
        (None, _) | (Some(_), 2..) => (RightChip::None, 0),
    };

    let left_budget = if right_w > 0 { budget.saturating_sub(crate::row_width([right_w, 2])?) } else { budget };

    let badge = slot.tier.badge();
    let (badge_rgb, badge_token) = match slot.tier {
        JitTier::Jit => (ctx.theme.accent, Token::Running),
        JitTier::Opt => (ctx.theme.accent_alt, Token::Waiting),
    };
    let lead = "  ";
    let head_w = crate::row_width([columns(lead), columns(badge)])?;
    let mut left_used = 0usize;
    if head_w >= left_budget {
        left_used = left_used.strict_add(fitting(out, lead, left_budget)?);
        left_used = left_used.strict_add(fitting(out, badge, left_budget.saturating_sub(left_used))?);
    } else {
        out.write_str(lead)?;
        ctx.theme.write_styled(out, ctx.terminal, badge_rgb, badge_token, true, badge)?;
        left_used = left_used.strict_add(head_w);
        let room = left_budget.saturating_sub(crate::row_width([left_used, 1])?);
        if room > 0 {
            out.write_char(' ')?;
            left_used = left_used.strict_add(1);
            let ellipsis = if ctx.unicode { "…" } else { "..." };
            let styled = ctx
                .theme
                .write_fg(out, ctx.terminal, ctx.theme.text, Token::Code, false)?;
            left_used = left_used.strict_add(fit_symbol_tail(out, slot, room, ellipsis)?);
            if styled {
                out.write_str("\x1b[0m")?;
            }
        }
    }

    if right_w > 0 && crate::row_width([left_used, 2, right_w])? <= budget {
        let pad = budget.saturating_sub(crate::row_width([left_used, right_w])?);
        for _ in 0..pad {
            out.write_char(' ')?;
        }
        match chip {
            RightChip::CpuAndIoSpark | RightChip::CpuSparkOnly => {
                ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "cpu ")?;
                write_sparkline(out, ctx.theme, ctx.terminal, ctx.unicode, ctx.cpu_spark, SPARKLINE_LEN)?;
                if matches!(chip, RightChip::CpuAndIoSpark) {
                    write_sep(out, ctx.theme, ctx.terminal, sep)?;
                    ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "io ")?;
                    write_sparkline(out, ctx.theme, ctx.terminal, ctx.unicode, ctx.io_spark, 8)?;
                }
            }
            RightChip::IoReadWriteMem => {
                if let Some(telem) = ctx.telemetry {
                    write_rw_mem_styled(out, ctx, telem, sep)?;
                }
            }
            RightChip::ThreadsAndMem => {
                if let Some(telem) = ctx.telemetry {
                    write_thr_mem_styled(out, ctx, telem, sep)?;
                }
            }
            RightChip::None => {}
        }
    }
    Ok(())
}

/// Renders the live execution telemetry line when JIT workers are idle (or in a spare row):
/// `  running · 14 thr · cpu ▁▂▄▆██▇█▇█ · io ▁▃▆██▇█▆ · R 479 MB/s · W 0 B/s · mem 68 MB`
/// Progressively sheds lower-priority segments cleanly so it strictly fits `budget` columns.
fn encode_running_telemetry_row(
    ctx: &DockRenderCtx<'_>,
    telem: &RunTelemetry,
    budget: usize,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    if budget == 0 {
        return Ok(());
    }
    let sep = if ctx.unicode { " · " } else { " - " };
    let sep_w = columns(sep);
    let mut used = 0usize;

    // Lead + `running`
    let lead = "  ";
    if budget < 2 {
        return Ok(());
    }
    out.write_str(lead)?;
    used = used.strict_add(2);

    let status = "running";
    if crate::row_width([used, status.len()])? <= budget {
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.ok, Token::Success, true, status)?;
        used = used.strict_add(status.len());
    } else {
        let _ = fitting(out, status, budget.saturating_sub(used))?;
        return Ok(());
    }

    // ` · 14 thr`
    if telem.thread_count > 0 {
        let mut thr_buf = LineBuf::<16>::new();
        write!(thr_buf, "{} thr", telem.thread_count)?;
        let ts = thr_buf.as_str();
        if crate::row_width([used, sep_w, ts.len()])? <= budget {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, ts)?;
            used = used.strict_add(crate::row_width([sep_w, ts.len()])?);
        }
    }

    // ` · cpu ▁▂▄▆██▇█▇█` (or compact ` · cpu 84%` if too narrow)
    let cpu_pct = telem.display_cpu_pct();
    let cpu_spark_cells = if budget >= 68 { SPARKLINE_LEN } else { 8 };
    let full_cpu_w = crate::row_width([sep_w, 4, cpu_spark_cells])?;
    let mut pct_buf = LineBuf::<8>::new();
    write!(pct_buf, "{cpu_pct}%")?;
    let compact_cpu_w = crate::row_width([sep_w, 4, pct_buf.as_str().len()])?;
    if crate::row_width([used, full_cpu_w])? <= budget {
        write_sep(out, ctx.theme, ctx.terminal, sep)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "cpu ")?;
        write_sparkline(out, ctx.theme, ctx.terminal, ctx.unicode, ctx.cpu_spark, cpu_spark_cells)?;
        used = used.strict_add(full_cpu_w);
    } else if crate::row_width([used, compact_cpu_w])? <= budget {
        write_sep(out, ctx.theme, ctx.terminal, sep)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "cpu ")?;
        ctx.theme.write_styled(
            out,
            ctx.terminal,
            ctx.theme.thermal_color(cpu_pct),
            Theme::thermal_token(cpu_pct),
            false,
            pct_buf.as_str(),
        )?;
        used = used.strict_add(compact_cpu_w);
    }

    // ` · io ▁▃▆██▇█▆`
    let io_spark_cells = 8usize;
    let io_graph_w = crate::row_width([sep_w, 3, io_spark_cells])?;
    if crate::row_width([used, io_graph_w])? <= budget {
        write_sep(out, ctx.theme, ctx.terminal, sep)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "io ")?;
        write_sparkline(out, ctx.theme, ctx.terminal, ctx.unicode, ctx.io_spark, io_spark_cells)?;
        used = used.strict_add(io_graph_w);
    }

    // ` · R 479 MB/s · W 0 B/s` (or compact ` (R 479M W 0)` when tighter)
    let mut r_full = LineBuf::<18>::new();
    write_rate_bps(&mut r_full, telem.io_read_bps)?;
    let mut w_full = LineBuf::<18>::new();
    write_rate_bps(&mut w_full, telem.io_write_bps)?;
    let rw_full_w = crate::row_width([sep_w, 2, r_full.as_str().len(), sep_w, 2, w_full.as_str().len()])?;

    let mut r_short = LineBuf::<14>::new();
    write_rate_compact(&mut r_short, telem.io_read_bps)?;
    let mut w_short = LineBuf::<14>::new();
    write_rate_compact(&mut w_short, telem.io_write_bps)?;
    // ` (R 479M W 0)`
    let rw_short_w = crate::row_width([4, r_short.as_str().len(), 3, w_short.as_str().len(), 1])?;

    if crate::row_width([used, rw_full_w])? <= budget {
        write_sep(out, ctx.theme, ctx.terminal, sep)?;
        write_rw_styled(out, ctx, telem, sep, r_full.as_str(), w_full.as_str())?;
        used = used.strict_add(rw_full_w);
    } else if crate::row_width([used, rw_short_w])? <= budget {
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.border, Token::Dim, false, " (")?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "R ")?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, r_short.as_str())?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, " W ")?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, w_short.as_str())?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.border, Token::Dim, false, ")")?;
        used = used.strict_add(rw_short_w);
    }

    // ` · mem 68 MB`
    if telem.phys_footprint_bytes > 0 {
        let mut mem_buf = LineBuf::<16>::new();
        write_bytes_human(&mut mem_buf, telem.phys_footprint_bytes)?;
        let mem_s = mem_buf.as_str();
        let mem_w = crate::row_width([sep_w, 4, mem_s.len()])?;
        if crate::row_width([used, mem_w])? <= budget {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "mem ")?;
            ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, mem_s)?;
        }
    }
    Ok(())
}

fn encode_idle_row(
    ctx: &DockRenderCtx<'_>,
    budget: usize,
    label: &str,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    if budget == 0 {
        return Ok(());
    }
    let sep = if ctx.unicode { " · " } else { " - " };
    let mut line = LineBuf::<96>::new();
    let total_syms = ctx.workers.compiled_syms().saturating_add(ctx.workers.opt_syms());
    write!(line, "  {label}")?;
    if total_syms > 0 {
        write!(line, "{sep}{total_syms} syms ready")?;
        if ctx.workers.opt_syms() > 0 {
            write!(line, " ({} opt)", ctx.workers.opt_syms())?;
        }
    }
    let styled = ctx.theme.write_fg(out, ctx.terminal, ctx.theme.muted, Token::Dim, false)?;
    let _ = fitting(out, line.as_str(), budget)?;
    if styled {
        out.write_str("\x1b[0m")?;
    }
    Ok(())
}

fn format_rw_mem_chip(buf: &mut LineBuf<68>, telem: &RunTelemetry, sep: &str) -> fmt::Result {
    buf.write_str("R ")?;
    write_rate_bps(buf, telem.io_read_bps)?;
    buf.write_str(sep)?;
    buf.write_str("W ")?;
    write_rate_bps(buf, telem.io_write_bps)?;
    if telem.phys_footprint_bytes > 0 {
        buf.write_str(sep)?;
        buf.write_str("mem ")?;
        write_bytes_human(buf, telem.phys_footprint_bytes)?;
    }
    Ok(())
}

fn write_rw_mem_styled(
    out: &mut dyn fmt::Write,
    ctx: &DockRenderCtx<'_>,
    telem: &RunTelemetry,
    sep: &str,
) -> fmt::Result {
    let mut r_buf = LineBuf::<18>::new();
    write_rate_bps(&mut r_buf, telem.io_read_bps)?;
    let mut w_buf = LineBuf::<18>::new();
    write_rate_bps(&mut w_buf, telem.io_write_bps)?;
    write_rw_styled(out, ctx, telem, sep, r_buf.as_str(), w_buf.as_str())?;
    write_memory(out, ctx, telem, sep)
}

fn write_rw_styled(
    out: &mut dyn fmt::Write,
    ctx: &DockRenderCtx<'_>,
    telem: &RunTelemetry,
    sep: &str,
    read: &str,
    write: &str,
) -> fmt::Result {
    let rate = |out: &mut dyn fmt::Write, label: &str, bps: u64, text: &str| {
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, label)?;
        let (color, token) = if bps == 0 {
            (ctx.theme.muted, Token::Dim)
        } else {
            let pct = io_bps_to_pct(bps);
            (ctx.theme.thermal_color(pct), Theme::thermal_token(pct))
        };
        ctx.theme.write_styled(out, ctx.terminal, color, token, false, text)
    };
    rate(out, "R ", telem.io_read_bps, read)?;
    write_sep(out, ctx.theme, ctx.terminal, sep)?;
    rate(out, "W ", telem.io_write_bps, write)
}

fn format_thr_mem_chip(buf: &mut LineBuf<33>, telem: &RunTelemetry, sep: &str) -> fmt::Result {
    let mut any = false;
    if telem.thread_count > 0 {
        write!(buf, "{} thr", telem.thread_count)?;
        any = true;
    }
    if telem.phys_footprint_bytes > 0 {
        if any {
            buf.write_str(sep)?;
        }
        buf.write_str("mem ")?;
        write_bytes_human(buf, telem.phys_footprint_bytes)?;
    }
    Ok(())
}

fn write_thr_mem_styled(
    out: &mut dyn fmt::Write,
    ctx: &DockRenderCtx<'_>,
    telem: &RunTelemetry,
    sep: &str,
) -> fmt::Result {
    if telem.thread_count > 0 {
        let mut thr_buf = LineBuf::<16>::new();
        write!(thr_buf, "{} thr", telem.thread_count)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, thr_buf.as_str())?;
    }
    write_memory(out, ctx, telem, if telem.thread_count > 0 { sep } else { "" })
}

fn write_memory(
    out: &mut dyn fmt::Write,
    ctx: &DockRenderCtx<'_>,
    telem: &RunTelemetry,
    sep: &str,
) -> fmt::Result {
    if telem.phys_footprint_bytes > 0 {
        if !sep.is_empty() {
            write_sep(out, ctx.theme, ctx.terminal, sep)?;
        }
        let mut mem_buf = LineBuf::<16>::new();
        write_bytes_human(&mut mem_buf, telem.phys_footprint_bytes)?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.muted, Token::Dim, false, "mem ")?;
        ctx.theme.write_styled(out, ctx.terminal, ctx.theme.text, Token::Number, false, mem_buf.as_str())?;
    }
    Ok(())
}

/// Renders a `btop`-style horizontal thermal-gradient CPU bar (`[█████░░]`).
fn write_cpu_gauge(
    out: &mut dyn fmt::Write,
    theme: Theme,
    terminal: &Terminal,
    unicode: bool,
    pct: u8,
) -> fmt::Result {
    let width = CPU_GAUGE_CELLS;
    let clamped = pct.min(100);
    let filled = if clamped == 0 {
        0
    } else {
        usize::from(clamped).strict_mul(width).strict_add(50).strict_div(100).max(1).min(width)
    };
    let fill_ch = if unicode { '█' } else { '#' };
    let empty_ch = if unicode { '░' } else { '.' };

    theme.write_styled(out, terminal, theme.border, Token::Dim, false, "[")?;
    let mut painter = CellPainter::new(theme, terminal);
    for i in 0..width {
        if i < filled {
            // The loop bounds put the percentage in 0..=100.
            let [pos_pct, ..] = i.strict_add(1).strict_mul(100).strict_div(width).to_le_bytes();
            painter.emit(out, pos_pct, fill_ch)?;
        } else {
            painter.emit(out, 0, empty_ch)?;
        }
    }
    painter.finish(out)?;
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, "]")
}

/// Renders the per-core vertical block strip (`▁▃▇██▇▆▅██▇▃██▇███`) with cell-by-cell thermal
/// gradient coloring and SGR coalescing.
fn write_per_core_strip(
    out: &mut dyn fmt::Write,
    theme: Theme,
    terminal: &Terminal,
    unicode: bool,
    cores: &[u8],
    group: usize,
    cells: usize,
) -> fmt::Result {
    let mut painter = CellPainter::new(theme, terminal);
    for cell_idx in 0..cells {
        let start = cell_idx.saturating_mul(group);
        let end = start.saturating_add(group).min(cores.len());
        let pct = bucket_pct(cores.get(start..end).unwrap_or(&[]));
        let ch = hud_block_glyph(pct, unicode);
        painter.emit(out, pct, ch)?;
    }
    painter.finish(out)
}

/// Renders a dense rolling thermal sparkline (`▁▂▄▆██▇█▇█`) of exact width `width` cells.
fn write_sparkline<const N: usize>(
    out: &mut dyn fmt::Write,
    theme: Theme,
    terminal: &Terminal,
    unicode: bool,
    ring: &SparklineRing<N>,
    width: usize,
) -> fmt::Result {
    let mut samples = [0u8; SPARKLINE_LEN];
    let recent = samples.get_mut(..width.min(SPARKLINE_LEN)).ok_or(fmt::Error)?;
    ring.copy_recent_into(recent);
    let mut painter = CellPainter::new(theme, terminal);
    for &pct in recent.iter() {
        let ch = hud_block_glyph(pct, unicode);
        painter.emit(out, pct, ch)?;
    }
    painter.finish(out)
}

/// Coalesces consecutive cells that map to the same emitted SGR color so thermal strips stay
/// byte-compact while rendering smooth cell-by-cell gradients.
struct CellPainter<'a> {
    theme: Theme,
    terminal: &'a Terminal,
    last_key: Option<CellStyleKey>,
    sgr_open: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CellStyleKey {
    True(Rgb),
    Ansi256(u8),
    Token(Token),
}

impl<'a> CellPainter<'a> {
    fn new(theme: Theme, terminal: &'a Terminal) -> CellPainter<'a> {
        CellPainter { theme, terminal, last_key: None, sgr_open: false }
    }

    fn emit(&mut self, out: &mut dyn fmt::Write, pct: u8, ch: char) -> fmt::Result {
        if self.terminal.colors == Depth::None {
            return out.write_char(ch);
        }
        let rgb = self.theme.thermal_color(pct);
        let tok = Theme::thermal_token(pct);
        let key = if self.theme.mono || self.terminal.ground == Ground::Light || self.terminal.colors == Depth::Ansi16 {
            CellStyleKey::Token(tok)
        } else {
            match self.terminal.colors {
                Depth::True => CellStyleKey::True(rgb),
                Depth::Ansi256 => CellStyleKey::Ansi256(rgb.to_ansi256()),
                Depth::Ansi16 | Depth::None => CellStyleKey::Token(tok),
            }
        };
        if self.last_key != Some(key) {
            if self.sgr_open {
                out.write_str("\x1b[0m")?;
                self.sgr_open = false;
            }
            self.sgr_open = self.theme.write_fg(out, self.terminal, rgb, tok, false)?;
            self.last_key = Some(key);
        }
        out.write_char(ch)
    }

    fn finish(self, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.sgr_open {
            out.write_str("\x1b[0m")?;
        }
        Ok(())
    }
}

fn write_sep(out: &mut dyn fmt::Write, theme: Theme, terminal: &Terminal, sep: &str) -> fmt::Result {
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, sep)
}

fn write_rule_run(
    out: &mut dyn fmt::Write,
    theme: Theme,
    terminal: &Terminal,
    ch: char,
    count: usize,
) -> Result<usize, fmt::Error> {
    if count == 0 {
        return Ok(0);
    }
    let styled = theme.write_fg(out, terminal, theme.border, Token::Dim, false)?;
    for _ in 0..count {
        out.write_char(ch)?;
    }
    if styled {
        out.write_str("\x1b[0m")?;
    }
    Ok(count)
}

fn fill_trailing_rule(
    out: &mut dyn fmt::Write,
    theme: Theme,
    terminal: &Terminal,
    ch: char,
    budget: usize,
    used: usize,
) -> fmt::Result {
    let trail = budget.saturating_sub(used);
    if trail > 0 {
        let _ = write_rule_run(out, theme, terminal, ch, trail)?;
    }
    Ok(())
}

/// Binary memory sizes and decimal transfer rates share the same rounding thresholds.
fn write_scaled(
    out: &mut dyn fmt::Write,
    value: u64,
    kilo: u64,
    [unit, k, m, g]: [&str; 4],
    compact: bool,
) -> fmt::Result {
    let kilo = u128::from(kilo);
    let value = u128::from(value);
    let mega = kilo.strict_mul(kilo);
    let giga = mega.checked_mul(kilo).ok_or(fmt::Error)?;
    if value < kilo {
        return write!(out, "{value}{unit}");
    }
    if value < mega {
        return write!(out, "{}{k}", value.strict_add(kilo / 2).strict_div(kilo));
    }
    if value < giga && (compact || value >= mega.strict_mul(10)) {
        return write!(out, "{}{m}", value.strict_add(mega / 2).strict_div(mega));
    }
    let (scale, suffix) = if value < giga { (mega, m) } else { (giga, g) };
    let tenths = value.strict_mul(10).strict_add(scale / 2).checked_div(scale).ok_or(fmt::Error)?;
    write!(out, "{}.{}{suffix}", tenths / 10, tenths % 10)
}

fn write_bytes_human(out: &mut dyn fmt::Write, bytes: u64) -> fmt::Result {
    write_scaled(out, bytes, 1024, [" B", " KB", " MB", " GB"], false)
}

fn write_rate_bps(out: &mut dyn fmt::Write, bps: u64) -> fmt::Result {
    write_scaled(out, bps, 1000, [" B/s", " KB/s", " MB/s", " GB/s"], false)
}

fn write_rate_compact(out: &mut dyn fmt::Write, bps: u64) -> fmt::Result {
    if bps == 0 {
        out.write_char('0')
    } else {
        write_scaled(out, bps, 1000, ["B", "K", "M", "G"], true)
    }
}

fn fit_symbol_tail(
    out: &mut dyn fmt::Write,
    slot: &WorkerSlot,
    max_cols: usize,
    ellipsis: &str,
) -> Result<usize, fmt::Error> {
    let symbol = slot.label();
    if !slot.is_cut() && columns(symbol) <= max_cols {
        return fitting(out, symbol, max_cols);
    }
    let ell_w = columns(ellipsis);
    if max_cols <= ell_w {
        return fitting(out, symbol, max_cols);
    }
    let tail_budget = max_cols.strict_sub(ell_w);
    let tail = crate::encode::fitting_tail(symbol, tail_budget);
    out.write_str(ellipsis)?;
    let tail_used = fitting(out, tail, tail_budget)?;
    Ok(ell_w.strict_add(tail_used))
}

#[cfg(test)]
mod tests {
    extern crate alloc;
    use alloc::string::String;
    use alloc::vec::Vec;

    use blaze_report::{
        Caps as ReportCaps,
        palette::{Depth, Ground},
        terminal::Terminal,
    };

    use super::*;

    fn rich_terminal() -> Terminal {
        Terminal {
            caps: ReportCaps { color: true, links: false, width: Some(120) },
            progress: false,
            tmux: false,
            colors: Depth::True,
            ground: Ground::Dark,
            ..Terminal::PIPE
        }
    }

    struct VecSink(Vec<u8>);

    impl VecSink {
        fn new() -> Self {
            Self(Vec::new())
        }

        fn as_str(&self) -> &str {
            core::str::from_utf8(&self.0).expect("valid utf8 in test")
        }

        fn clear(&mut self) {
            self.0.clear();
        }
    }

    impl SplitSink for VecSink {
        fn write_bytes(&mut self, bytes: &[u8]) -> fmt::Result {
            self.0.extend_from_slice(bytes);
            Ok(())
        }
    }

    fn rich_caps(cols: u16, rows: u16) -> Caps {
        Caps { live: true, cols, rows, unicode: true }
    }

    /// Strips ANSI CSI and DECSC/DECRC escapes to inspect visible display text.
    fn strip_ansi(raw: &str) -> String {
        let mut out = String::new();
        let bytes = raw.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == 0x1b {
                if i + 1 < bytes.len() && (bytes[i + 1] == b'7' || bytes[i + 1] == b'8') {
                    i += 2;
                    continue;
                }
                if i + 1 < bytes.len() && bytes[i + 1] == b'[' {
                    i += 2;
                    while i < bytes.len() && !(0x40..=0x7e).contains(&bytes[i]) {
                        i += 1;
                    }
                    if i < bytes.len() {
                        i += 1;
                    }
                    continue;
                }
            }
            if let Some(ch) = raw[i..].chars().next() {
                out.push(ch);
                i += ch.len_utf8();
            } else {
                break;
            }
        }
        out
    }

    /// Splits a rendered dock buffer into plain visible lines indexed by 1-based terminal row.
    fn extract_dock_lines(raw: &str, dock_start: u16, dock_rows: u16) -> Vec<String> {
        let mut lines = Vec::new();
        for offset in 0..dock_rows {
            let row = dock_start + offset;
            let marker = alloc::format!("\x1b[{row};1H");
            let Some(start) = raw.find(&marker) else {
                lines.push(String::new());
                continue;
            };
            let rest = &raw[start + marker.len()..];
            let end = rest.find("\x1b[K").unwrap_or(rest.len());
            lines.push(strip_ansi(&rest[..end]));
        }
        lines
    }

    /// Minimal VT100/DECSTBM oracle verifying cursor boundaries, scroll region bounds, and that
    /// dock writes never bleed into `1..=top_rows` and exit leaves `DECSTBM` reset.
    struct VtOracle {
        term_rows: u16,
        term_cols: u16,
        scroll_top: u16,
        scroll_bot: u16,
        cur_row: u16,
        cur_col: u16,
        saved_row: u16,
        saved_col: u16,
        autowrap: bool,
        sync_depth: i32,
        saw_clear_whole_screen: bool,
        cleared_from_row: Option<u16>,
        dock_write_rows: Vec<u16>,
    }

    impl VtOracle {
        fn new(rows: u16, cols: u16) -> Self {
            Self {
                term_rows: rows,
                term_cols: cols,
                scroll_top: 1,
                scroll_bot: rows,
                cur_row: 1,
                cur_col: 1,
                saved_row: 1,
                saved_col: 1,
                autowrap: true,
                sync_depth: 0,
                saw_clear_whole_screen: false,
                cleared_from_row: None,
                dock_write_rows: Vec::new(),
            }
        }

        fn resize(&mut self, rows: u16, cols: u16) {
            let was_full = self.scroll_top == 1 && self.scroll_bot == self.term_rows;
            self.term_rows = rows;
            self.term_cols = cols;
            if was_full {
                self.scroll_bot = rows;
            } else {
                self.scroll_bot = self.scroll_bot.min(rows).max(1);
                self.scroll_top = self.scroll_top.min(self.scroll_bot);
            }
            self.cur_row = self.cur_row.min(rows).max(1);
            self.cur_col = self.cur_col.min(cols).max(1);
        }

        fn feed(&mut self, bytes: &[u8], track_dock_writes: bool) {
            let mut i = 0usize;
            while i < bytes.len() {
                if bytes[i] == 0x1b {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'7' {
                        self.saved_row = self.cur_row;
                        self.saved_col = self.cur_col;
                        i += 2;
                        continue;
                    }
                    if i + 1 < bytes.len() && bytes[i + 1] == b'8' {
                        self.cur_row = self.saved_row;
                        self.cur_col = self.saved_col;
                        i += 2;
                        continue;
                    }
                    if i + 1 < bytes.len() && bytes[i + 1] == b'[' {
                        let start = i + 2;
                        let mut end = start;
                        while end < bytes.len() && !(0x40..=0x7e).contains(&bytes[end]) {
                            end += 1;
                        }
                        if end < bytes.len() {
                            let final_b = bytes[end];
                            let params = core::str::from_utf8(&bytes[start..end]).unwrap_or("");
                            self.handle_csi(params, final_b);
                            i = end + 1;
                            continue;
                        }
                    }
                    i += 1;
                    continue;
                }
                match bytes[i] {
                    b'\n' => {
                        if self.cur_row < self.scroll_bot {
                            self.cur_row += 1;
                        }
                    }
                    b'\r' => self.cur_col = 1,
                    b if b >= 0x20 => {
                        if track_dock_writes && self.sync_depth > 0 {
                            self.dock_write_rows.push(self.cur_row);
                        }
                        if self.cur_col < self.term_cols {
                            self.cur_col += 1;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
        }

        fn handle_csi(&mut self, params: &str, final_b: u8) {
            match (params, final_b) {
                ("?2026", b'h') => self.sync_depth += 1,
                ("?2026", b'l') => self.sync_depth -= 1,
                ("?7", b'l') => self.autowrap = false,
                ("?7", b'h') => self.autowrap = true,
                ("2", b'J') => self.saw_clear_whole_screen = true,
                ("" | "0", b'J') => self.cleared_from_row = Some(self.cur_row),
                (p, b'r') => {
                    if p.is_empty() {
                        self.scroll_top = 1;
                        self.scroll_bot = self.term_rows;
                    } else if let Some((a, b)) = p.split_once(';') {
                        self.scroll_top = a.parse().unwrap_or(1);
                        self.scroll_bot = b.parse().unwrap_or(self.term_rows);
                    }
                    self.cur_row = 1;
                    self.cur_col = 1;
                }
                (p, b'H') => {
                    if let Some((a, b)) = p.split_once(';') {
                        self.cur_row = a.parse().unwrap_or(1);
                        self.cur_col = b.parse().unwrap_or(1);
                    } else {
                        self.cur_row = 1;
                        self.cur_col = 1;
                    }
                }
                (p, b'A') => {
                    let n: u16 = p.parse().unwrap_or(1).max(1);
                    self.cur_row = self.cur_row.saturating_sub(n).max(1);
                }
                _ => {}
            }
        }
    }

    #[test]
    fn fast_exit_under_150ms_emits_zero_escapes_and_preserves_exact_bytes() {
        let mut pane = SplitPane::<OUTPUT_RING_CAP>::new(SplitPaneOpts::new(rich_caps(100, 30), false), 1_000);
        assert_eq!(pane.mode(), SplitMode::Grace);
        assert_eq!(pane.initial_child_size(), PaneSize { rows: 27, cols: 100 });

        let workers = ActiveWorkerSlots::EMPTY;
        let term = rich_terminal();
        let mut sink = VecSink::new();

        let s1 = pane.on_child_output(1_020, b"crates/foo.rs:12:seize\n", &workers, &term, &mut sink).unwrap();
        assert!(!s1.emitted, "must buffer silently during < 150 ms grace window");
        assert!(sink.0.is_empty());

        let s2 = pane.on_child_output(1_045, b"crates/bar.rs:99:seize\n", &workers, &term, &mut sink).unwrap();
        assert!(!s2.emitted);
        assert!(sink.0.is_empty());

        let tick = pane.on_tick(1_149, &workers, None, &term, &mut sink).unwrap();
        assert!(!tick.emitted, "149 ms is still inside < 150 ms grace window");
        assert_eq!(pane.mode(), SplitMode::Grace);

        let exit = pane.on_exit(&mut sink).unwrap();
        assert!(exit.emitted);
        assert_eq!(pane.mode(), SplitMode::Finished);
        assert_eq!(
            sink.0.as_slice(),
            b"crates/foo.rs:12:seize\ncrates/bar.rs:99:seize\n",
            "fast exit must emit exact byte-for-byte child output with ZERO DECSTBM or dock escapes"
        );
        assert!(!sink.as_str().contains('\x1b'));
    }

    #[test]
    fn active_split_pane_decstbm_dock_resize_and_scrollback_preserving_exit() {
        let mut pane = SplitPane::<OUTPUT_RING_CAP>::new(SplitPaneOpts::new(rich_caps(100, 30), false), 0);
        let mut workers = ActiveWorkerSlots::EMPTY;
        workers.set_total_workers(18);
        workers.begin_worker(0, JitTier::Jit, "regex_automata::meta::strategy::Core::new", 10);
        workers.begin_worker(1, JitTier::Opt, "bstr::ext_slice::find", 20);
        for _ in 0..412 {
            workers.record_symbol(JitTier::Jit);
        }

        let term = rich_terminal();
        let mut sink = VecSink::new();
        let mut oracle = VtOracle::new(30, 100);

        let _ = pane.on_child_output(50, b"line 1\n", &workers, &term, &mut sink).unwrap();
        assert!(sink.0.is_empty());

        let act = pane.on_tick(150, &workers, None, &term, &mut sink).unwrap();
        assert!(act.emitted);
        assert_eq!(pane.mode(), SplitMode::Active);
        assert_eq!(
            pane.geometry(),
            Some(SplitGeometry { term_rows: 30, term_cols: 100, top_rows: 27, dock_start: 28, dock_rows: 3 })
        );
        let out_str = sink.as_str();
        assert!(out_str.contains("\x1b[1;27r"), "must configure DECSTBM 1..=27: {out_str:?}");
        assert!(out_str.contains("\x1b[28;1H"), "divider must render at dock_start=28");
        assert!(out_str.contains("\x1b[29;1H"), "worker row 1 must render at row 29");
        assert!(out_str.contains("\x1b[30;1H"), "worker row 2 must render at row 30");
        assert!(out_str.contains("blaze jit"));
        assert!(out_str.contains("2/18 workers"));
        assert!(out_str.contains("412 syms"));
        assert!(out_str.contains("[jit]"));
        assert!(out_str.contains("Core::new"));
        assert!(out_str.contains("[opt]"));
        assert!(out_str.contains("bstr::ext_slice::find"));
        assert!(out_str.contains("line 1\n"));

        oracle.feed(&sink.0, false);
        assert_eq!((oracle.scroll_top, oracle.scroll_bot), (1, 27));
        assert!(!oracle.saw_clear_whole_screen, "must never emit full-screen \\x1b[2J");
        assert!(oracle.cur_row <= 27, "cursor must return to top pane after dock draw, got {}", oracle.cur_row);
        assert_eq!(oracle.sync_depth, 0, "DEC synchronized updates must be balanced");
        assert!(oracle.autowrap, "autowrap must be re-enabled after dock draw");

        // Subsequent dock redraw must write ONLY inside rows 28..=30 with zero bleed into 1..=27.
        sink.clear();
        workers.end_worker(0, JitTier::Jit, true);
        let redraw = pane.on_tick(250, &workers, None, &term, &mut sink).unwrap();
        assert!(redraw.emitted);
        oracle.dock_write_rows.clear();
        oracle.feed(&sink.0, true);
        assert!(!oracle.dock_write_rows.is_empty());
        for &row in &oracle.dock_write_rows {
            assert!((28..=30).contains(&row), "dock write leaked outside 28..=30 into row {row}");
        }
        assert!(oracle.cur_row <= 27, "cursor must stay in top pane after dock refresh");

        // SIGWINCH resize from 30x100 -> 20x80: updates DECSTBM to 1..=17 and child winsize to 17x80.
        sink.clear();
        oracle.resize(20, 80);
        let resized = pane.on_resize(300, 20, 80, &workers, &term, &mut sink).unwrap();
        assert_eq!(resized.child_winsize, Some(PaneSize { rows: 17, cols: 80 }));
        assert!(resized.emitted);
        assert!(sink.as_str().contains("\x1b[1;17r"), "resize must emit new DECSTBM 1..=17");
        oracle.dock_write_rows.clear();
        oracle.feed(&sink.0, true);
        assert_eq!((oracle.scroll_top, oracle.scroll_bot), (1, 17));
        for &row in &oracle.dock_write_rows {
            assert!((18..=20).contains(&row), "resized dock leaked into row {row}");
        }

        // Exit: clears ONLY dock rows (`18..=20`), resets DECSTBM (`\x1b[r`), keeps cursor in top pane.
        sink.clear();
        let exit = pane.on_exit(&mut sink).unwrap();
        assert!(exit.emitted);
        assert_eq!(pane.mode(), SplitMode::Finished);
        assert!(sink.as_str().contains("\x1b[18;1H\x1b[J"), "must clear only dock rows from 18");
        assert!(sink.as_str().contains("\x1b[r"), "must reset DECSTBM scroll region");
        oracle.feed(&sink.0, false);
        assert_eq!((oracle.scroll_top, oracle.scroll_bot), (1, 20));
        assert_eq!(oracle.cleared_from_row, Some(18));
        assert!(!oracle.saw_clear_whole_screen);
        assert_eq!(oracle.sync_depth, 0);
        assert!(oracle.autowrap);
    }

    #[test]
    fn per_core_bars_cover_all_load_bands_and_16_64_128_core_grouping() {
        // Explicit band check: 0%, 25%, 50%, 85%, 100%.
        assert_eq!(hud_block_glyph(0, true), '▁');
        assert_eq!(hud_block_glyph(25, true), '▃');
        assert_eq!(hud_block_glyph(50, true), '▅');
        assert_eq!(hud_block_glyph(85, true), '█');
        assert_eq!(hud_block_glyph(100, true), '█');

        assert_eq!(hud_block_glyph(0, false), '.');
        assert_eq!(hud_block_glyph(25, false), '-');
        assert_eq!(hud_block_glyph(50, false), '=');
        assert_eq!(hud_block_glyph(85, false), '#');
        assert_eq!(hud_block_glyph(100, false), '#');

        let term = rich_terminal();
        let workers = ActiveWorkerSlots::EMPTY;

        // 16-core machine: 1 char per core (16 chars in `C <16>`).
        let mut t16 = RunTelemetry::EMPTY;
        t16.set_core_busy_pct(&[0, 10, 25, 40, 50, 65, 80, 85, 95, 100, 90, 75, 60, 45, 20, 5]);
        t16.phys_footprint_bytes = 68 * 1024 * 1024;
        t16.thread_count = 14;
        let mut pane16 = SplitPane::<256>::new(SplitPaneOpts::new(rich_caps(140, 30), false), 0);
        let mut sink16 = VecSink::new();
        pane16.on_tick(200, &workers, Some(&t16), &term, &mut sink16).unwrap();
        let lines16 = extract_dock_lines(sink16.as_str(), 28, 3);
        assert!(
            lines16[0].contains("C ▁▂▃▄▅▆▇████▇▅▄▃▂"),
            "expected exact 16-core bar in header, got: {:?}",
            lines16[0]
        );
        // Gruvbox truecolor thermal escapes present (track #3c3836 + peak #ea6962).
        assert!(sink16.as_str().contains("38;2;60;56;54m"));
        assert!(sink16.as_str().contains("38;2;234;105;98m"));

        // 64-core server: groups 2 cores per cell into exact 32-cell bar!
        let mut cores64 = [0u8; 64];
        for (i, c) in cores64.iter_mut().enumerate() {
            *c = if i < 32 { 90 } else { 25 };
        }
        let mut t64 = RunTelemetry::EMPTY;
        t64.set_core_busy_pct(&cores64);
        assert_eq!(t64.core_count, 64);
        let mut pane64 = SplitPane::<256>::new(SplitPaneOpts::new(rich_caps(140, 30), false), 0);
        let mut sink64 = VecSink::new();
        pane64.on_tick(200, &workers, Some(&t64), &term, &mut sink64).unwrap();
        let lines64 = extract_dock_lines(sink64.as_str(), 28, 3);
        let expected_32 = "C ████████████████▃▃▃▃▃▃▃▃▃▃▃▃▃▃▃▃";
        assert!(
            lines64[0].contains(expected_32),
            "expected 64 cores grouped 2-per-cell into 32 cells, got: {:?}",
            lines64[0]
        );

        // 128-core server: folds pairs into 64 entries on ingest, then groups 2-per-cell -> 32 cells.
        let cores128 = [80u8; 128];
        let mut t128 = RunTelemetry::EMPTY;
        t128.set_core_busy_pct(&cores128);
        assert_eq!(t128.core_count, 64);
        assert_eq!(t128.cores_mean_pct(), 80);
    }

    #[test]
    fn dock_waits_for_fragmented_child_output_even_across_resize() {
        let workers = ActiveWorkerSlots::EMPTY;
        let term = rich_terminal();
        let units: &[&[u8]] = &[
            "🦀".as_bytes(),
            b"\x1b[38;5;201m",
            b"\x1b(B",
            b"\x1b]0;title\x07",
            b"\x1b]8;;url\x1b\\",
            b"\x1bPpayload\x07\x1b\\",
            b"\x1bPtmux;\x1b\x1b]0;title\x1b\x1b\\\x1b\\",
            b"\x1b[?2026hchild\x1b[?2026l",
            b"\x1b[?25;2026hchild\x1b[?2026;25l",
            b"\x1b[?02026;7hchild\x1b[?7;02026l",
        ];
        for &unit in units {
            for split in 1..unit.len() {
                let mut pane = SplitPane::<64>::new(SplitPaneOpts::new(rich_caps(100, 30), false), 0);
                let mut sink = VecSink::new();
                pane.on_child_output(10, &unit[..split], &workers, &term, &mut sink).unwrap();
                pane.on_tick(150, &workers, None, &term, &mut sink).unwrap();
                assert!(sink.0.ends_with(&unit[..split]));
                assert_eq!(pane.next_deadline_ms(), None);
                let resize = pane.on_resize(200, 20, 80, &workers, &term, &mut sink).unwrap();
                assert_eq!(resize.child_winsize, Some(PaneSize { rows: 17, cols: 80 }));
                assert!(!resize.emitted);
                assert!(!pane.on_tick(300, &workers, None, &term, &mut sink).unwrap().emitted);
                pane.on_child_output(310, &unit[split..], &workers, &term, &mut sink).unwrap();
                assert!(sink.0.windows(unit.len()).any(|chunk| chunk == unit));
                assert!(sink.as_str().contains("\x1b[1;17r"));
                assert!(pane.next_deadline_ms().is_some());
            }
        }
    }

    #[test]
    fn sparkline_keeps_chronology_past_byte_sized_indices() {
        let mut ring = SparklineRing::<300>::new();
        for i in 0..560 {
            ring.push(u8::try_from(i % 101).unwrap());
        }
        assert_eq!(ring.len(), 300);
        for i in 0..300 {
            assert_eq!(usize::from(ring.get(i)), (i + 260) % 101);
        }
    }

    #[test]
    fn rolling_cpu_and_io_sparkline_rings_update_and_evict_chronologically() {
        let mut pane = SplitPane::<256>::new(SplitPaneOpts::new(rich_caps(140, 30), false), 0);
        let workers = ActiveWorkerSlots::EMPTY;
        let term = rich_terminal();
        let mut sink = VecSink::new();

        // Feed 14 ticks (exceeding SPARKLINE_LEN = 10) with rising CPU and I/O throughput.
        for i in 0..14u64 {
            let mut t = RunTelemetry::EMPTY;
            let cpu = u8::try_from(((i + 1) * 7).min(100)).expect("percentage fits in u8");
            t.set_core_busy_pct(&[cpu; 8]);
            t.io_read_bps = i * 40_000_000;
            t.phys_footprint_bytes = 68 * 1024 * 1024;
            t.thread_count = 14;
            sink.clear();
            pane.on_tick(200 + i * 100, &workers, Some(&t), &term, &mut sink).unwrap();
        }

        assert_eq!(pane.cpu_sparkline().len(), SPARKLINE_LEN);
        assert_eq!(pane.io_sparkline().len(), SPARKLINE_LEN);
        // Oldest 4 samples (7, 14, 21, 28) were evicted; ring now holds samples 4..14: 35..=98.
        assert_eq!(pane.cpu_sparkline().get(0), 35);
        assert_eq!(pane.cpu_sparkline().get(SPARKLINE_LEN - 1), 98);
        assert!(pane.io_sparkline().get(SPARKLINE_LEN - 1) > pane.io_sparkline().get(0));
    }

    #[test]
    fn active_worker_vs_idle_running_hud_rendering_and_ascii_fallback() {
        let term = rich_terminal();
        let mut telem = RunTelemetry::EMPTY;
        telem.set_core_busy_pct(&[10, 30, 80, 95, 90, 78, 65, 55, 92, 88, 76, 30, 95, 92, 84, 96, 91, 94]);
        telem.proc_cpu_pct = 1512; // 18 * 84%
        telem.io_read_bps = 479_000_000;
        telem.io_write_bps = 0;
        telem.phys_footprint_bytes = 68 * 1024 * 1024;
        telem.thread_count = 14;

        let mut workers = ActiveWorkerSlots::EMPTY;
        workers.set_total_workers(18);
        for _ in 0..32 {
            workers.record_symbol(JitTier::Opt);
        }

        // 1. Idle JIT workers -> live running telemetry row + secondary jit idle row.
        let mut pane = SplitPane::<256>::new(SplitPaneOpts::new(rich_caps(140, 30), false), 0);
        let mut sink = VecSink::new();
        pane.on_tick(11_600, &workers, Some(&telem), &term, &mut sink).unwrap();
        let idle_lines = extract_dock_lines(sink.as_str(), 28, 3);
        assert!(idle_lines[0].contains("blaze jit"), "header: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("CPU ["), "header missing gauge: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("C "), "header missing per-core strip: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("IO 479 MB/s"), "header missing IO: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("MEM 68 MB"), "header missing MEM: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("32 syms (32 opt)"), "header missing syms: {:?}", idle_lines[0]);
        assert!(idle_lines[0].contains("11.6s"), "header missing timer: {:?}", idle_lines[0]);
        assert!(idle_lines[1].contains("running"), "row 1 missing running: {:?}", idle_lines[1]);
        assert!(idle_lines[1].contains("14 thr"), "row 1 missing threads: {:?}", idle_lines[1]);
        assert!(idle_lines[1].contains("cpu "), "row 1 missing cpu sparkline: {:?}", idle_lines[1]);
        assert!(idle_lines[1].contains("io "), "row 1 missing io sparkline: {:?}", idle_lines[1]);
        assert!(idle_lines[1].contains("R 479 MB/s"), "row 1 missing read rate: {:?}", idle_lines[1]);
        assert!(idle_lines[1].contains("mem 68 MB"), "row 1 missing mem: {:?}", idle_lines[1]);
        assert!(idle_lines[2].contains("jit idle"), "row 2 missing jit idle: {:?}", idle_lines[2]);

        // 2. Active JIT workers -> `[jit]`/`[opt]` left + right-aligned thermal sparklines & IO/mem!
        workers.begin_worker(0, JitTier::Jit, "regex_automata::meta::strategy::Core::new", 11_650);
        workers.begin_worker(1, JitTier::Opt, "bstr::ext_slice::find", 11_650);
        sink.clear();
        pane.on_tick(11_750, &workers, Some(&telem), &term, &mut sink).unwrap();
        let active_lines = extract_dock_lines(sink.as_str(), 28, 3);
        assert!(active_lines[1].contains("[jit]"), "active row 1 missing [jit]: {:?}", active_lines[1]);
        assert!(active_lines[1].contains("Core::new"), "active row 1 missing symbol: {:?}", active_lines[1]);
        assert!(active_lines[1].contains("cpu "), "active row 1 missing right cpu sparkline: {:?}", active_lines[1]);
        assert!(active_lines[1].contains("io "), "active row 1 missing right io sparkline: {:?}", active_lines[1]);
        assert!(active_lines[2].contains("[opt]"), "active row 2 missing [opt]: {:?}", active_lines[2]);
        assert!(active_lines[2].contains("R 479 MB/s"), "active row 2 missing right IO/mem: {:?}", active_lines[2]);

        // 3. Non-UTF8 ASCII fallback (`unicode = false`): 100% pure ASCII across every row!
        let ascii_caps = Caps { live: true, cols: 120, rows: 30, unicode: false };
        let mut ascii_pane = SplitPane::<256>::new(SplitPaneOpts::new(ascii_caps, false), 0);
        sink.clear();
        ascii_pane.on_tick(500, &workers, Some(&telem), &term, &mut sink).unwrap();
        let ascii_lines = extract_dock_lines(sink.as_str(), 28, 3);
        for (idx, line) in ascii_lines.iter().enumerate() {
            assert!(line.is_ascii(), "row {idx} emitted non-ASCII in ASCII mode: {line:?}");
        }
    }

    #[test]
    fn unmatched_worker_end_never_retires_a_visible_slot() {
        let mut workers = ActiveWorkerSlots::EMPTY;
        let limit = u16::try_from(MAX_DOCK_WORKERS).unwrap();
        for id in 0..=limit {
            workers.begin_worker(id, JitTier::Jit, "task", 0);
        }
        assert_eq!(workers.active_count(), limit + 1);
        workers.end_worker(limit - 1, JitTier::Jit, false);
        assert_eq!(workers.active_count(), limit);
        workers.end_worker(limit - 1, JitTier::Jit, false);
        assert_eq!(workers.active_count(), limit);
        workers.end_worker(limit, JitTier::Jit, false);
        assert_eq!(workers.active_count(), limit - 1);
    }

    #[test]
    fn narrow_dock_keeps_the_tail_of_a_preclipped_symbol() -> fmt::Result {
        let mut symbol = String::new();
        for _ in 0..WORKER_SYM_BYTES {
            symbol.push('a');
        }
        symbol.push_str("::界main");
        let slot = WorkerSlot::new(0, JitTier::Jit, &symbol, 0);
        assert!(slot.is_cut());
        let mut out = String::new();
        assert_eq!(fit_symbol_tail(&mut out, &slot, 7, "…")?, 7);
        assert_eq!(out, "…界main");
        Ok(())
    }

    #[test]
    fn narrow_terminals_never_exceed_term_cols_budget() {
        let term = rich_terminal();
        let mut telem = RunTelemetry::EMPTY;
        telem.set_core_busy_pct(&[85; 18]);
        telem.proc_cpu_pct = 1530;
        telem.io_read_bps = 479_000_000;
        telem.io_write_bps = 12_500_000;
        telem.phys_footprint_bytes = 68 * 1024 * 1024;
        telem.thread_count = 14;

        let mut active_workers = ActiveWorkerSlots::EMPTY;
        active_workers.set_total_workers(18);
        active_workers.begin_worker(0, JitTier::Jit, "very::deep::module::path::SomeVeryLongSymbolName::execute", 0);
        active_workers.begin_worker(1, JitTier::Opt, "another::deep::module::path::optimize_inner_loop", 0);
        for _ in 0..128 {
            active_workers.record_symbol(JitTier::Opt);
        }

        let idle_workers = ActiveWorkerSlots::EMPTY;

        for cols in [20u16, 24, 30, 40, 50, 60, 70, 80, 100, 120, 140] {
            let budget = usize::from(cols).saturating_sub(1);
            for unicode in [true, false] {
                for workers in [&active_workers, &idle_workers] {
                    let caps = Caps { live: true, cols, rows: 24, unicode };
                    let mut pane = SplitPane::<256>::new(SplitPaneOpts::new(caps, false), 0);
                    let mut sink = VecSink::new();
                    pane.on_tick(2_400, workers, Some(&telem), &term, &mut sink).unwrap();
                    let g = pane.geometry().expect("valid geom");
                    let lines = extract_dock_lines(sink.as_str(), g.dock_start, g.dock_rows);
                    for (idx, line) in lines.iter().enumerate() {
                        let w = blaze_unicode::str_width(line.as_str());
                        assert!(
                            w <= budget,
                            "cols={cols} unicode={unicode} row={idx} overflowed budget {budget} with {w}: {line:?}"
                        );
                        if !unicode {
                            assert!(line.is_ascii(), "cols={cols} row={idx} non-ASCII: {line:?}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn non_tty_no_color_ci_dumb_and_tiny_terminal_passthrough_emits_zero_escapes() {
        let env = |pairs: &'static [(&'static str, &'static str)]| {
            move |name: &str| pairs.iter().find(|(k, _)| *k == name).map(|(_, v)| *v)
        };
        assert!(split_pane_allowed(env(&[("TERM", "xterm-256color")]), true, true));
        assert!(!split_pane_allowed(env(&[("TERM", "xterm-256color")]), false, true));
        assert!(!split_pane_allowed(env(&[("TERM", "xterm-256color")]), true, false));
        assert!(!split_pane_allowed(env(&[("NO_COLOR", "1")]), true, true));
        assert!(!split_pane_allowed(env(&[("CI", "true")]), true, true));
        assert!(!split_pane_allowed(env(&[("TERM", "dumb")]), true, true));
        assert!(!split_pane_allowed(env(&[("BLAZE_UI", "plain")]), true, true));

        let cases = [
            SplitPaneOpts::new(Caps::PIPE, false),
            SplitPaneOpts::new(rich_caps(100, 30), true),
            SplitPaneOpts::new(rich_caps(100, 5), false),
            SplitPaneOpts::new(rich_caps(19, 30), false),
        ];
        let workers = ActiveWorkerSlots::EMPTY;
        let term = Terminal::PIPE;
        for opts in cases {
            let mut pane = SplitPane::<1024>::new(opts, 0);
            assert_eq!(pane.mode(), SplitMode::PassThrough);
            let mut sink = VecSink::new();
            let s = pane.on_child_output(0, b"raw stdout\n", &workers, &term, &mut sink).unwrap();
            assert!(s.emitted);
            let _ = pane.on_tick(500, &workers, None, &term, &mut sink).unwrap();
            let _ = pane.on_resize(600, 40, 120, &workers, &term, &mut sink).unwrap();
            let _ = pane.on_exit(&mut sink).unwrap();
            assert_eq!(sink.0.as_slice(), b"raw stdout\n", "passthrough must never inject escapes");
        }
    }

    #[test]
    fn zero_size_resize_defers_teardown_until_utf8_is_complete() -> fmt::Result {
        let mut pane = SplitPane::<0>::new(SplitPaneOpts::new(rich_caps(20, 6), false), 0);
        let workers = ActiveWorkerSlots::EMPTY;
        let term = rich_terminal();
        let mut sink = VecSink::new();
        pane.on_child_output(1, b"\xe7", &workers, &term, &mut sink)?;
        assert_eq!(pane.mode(), SplitMode::Active);
        let step = pane.on_resize(2, 0, 0, &workers, &term, &mut sink)?;
        assert_eq!(step.child_winsize, Some(PaneSize { rows: 0, cols: 0 }));
        assert!(!step.emitted);
        pane.on_child_output(3, b"\x95\x8c", &workers, &term, &mut sink)?;
        assert_eq!(pane.mode(), SplitMode::PassThrough);
        assert!(sink.as_str().contains('界'));
        assert!(sink.as_str().contains("\x1b[r"));
        assert!(!sink.as_str().contains("\x1b[J"));
        Ok(())
    }

    #[test]
    fn ring_overflow_during_grace_flushes_immediately_without_losing_bytes() {
        let mut pane = SplitPane::<16>::new(SplitPaneOpts::new(rich_caps(80, 24), false), 0);
        let workers = ActiveWorkerSlots::EMPTY;
        let term = rich_terminal();
        let mut sink = VecSink::new();

        let s1 = pane.on_child_output(10, b"0123456789", &workers, &term, &mut sink).unwrap();
        assert!(!s1.emitted);
        assert_eq!(pane.buffered_len(), 10);

        let s2 = pane.on_child_output(20, b"abcdefghij", &workers, &term, &mut sink).unwrap();
        assert!(s2.emitted);
        assert_eq!(pane.mode(), SplitMode::Active);
        assert_eq!(pane.buffered_len(), 0);
        assert!(sink.as_str().contains("0123456789abcdefghij"));
    }

    #[test]
    fn blaze_sim_state_machine_invariants_across_random_transcripts() {
        blaze_sim::check(blaze_sim::Config { cases: 64, ..blaze_sim::Config::DEFAULT }, |tape| {
            let term_rows = tape.int_in(4u16..=48, "term_rows");
            let term_cols = tape.int_in(12u16..=150, "term_cols");
            let live = tape.bool("live");
            let no_color = tape.bool("no_color");
            let unicode = tape.bool("unicode");
            let dock_rows = tape.int_in(1u16..=5, "dock_rows");
            let theme_idx = usize::from(tape.int_in(0u8..=4, "theme_idx"));
            let theme = crate::theme::ThemePreset::ALL[theme_idx].theme();

            let opts = SplitPaneOpts {
                caps: Caps { live, cols: term_cols, rows: term_rows, unicode },
                no_color,
                dock_rows,
                grace_ms: SPLIT_GRACE_MS,
                theme,
            };
            let mut pane = SplitPane::<256>::new(opts, 0);
            let mut workers = ActiveWorkerSlots::EMPTY;
            workers.set_total_workers(18);
            let terminal = if no_color || !live { Terminal::PIPE } else { rich_terminal() };
            let mut oracle = VtOracle::new(term_rows, term_cols);
            let mut now = 0u64;
            let mut expected_passthrough_bytes = Vec::new();
            let mut actual_passthrough_bytes = Vec::new();
            let was_always_passthrough = pane.mode() == SplitMode::PassThrough;
            let mut sink = VecSink::new();

            let steps = usize::from(tape.int_in(1u16..=25, "steps"));
            for _ in 0..steps {
                now = now.saturating_add(u64::from(tape.int_in(0u16..=90, "dt_ms")));
                let action = tape.int_in(0u8..=5, "action");
                sink.clear();
                match action {
                    0 => {
                        let len = usize::from(tape.int_in(0u16..=40, "chunk_len"));
                        let mut chunk = String::new();
                        for _ in 0..len {
                            chunk.push('a');
                        }
                        if was_always_passthrough {
                            expected_passthrough_bytes.extend_from_slice(chunk.as_bytes());
                        }
                        let _ = pane.on_child_output(now, chunk.as_bytes(), &workers, &terminal, &mut sink).unwrap();
                    }
                    1 => {
                        let wid = tape.int_in(0u16..=7, "wid");
                        let tier = if tape.bool("is_jit") { JitTier::Jit } else { JitTier::Opt };
                        if tape.bool("begin") {
                            workers.begin_worker(wid, tier, "crate::mod::fn_item", now);
                        } else {
                            workers.end_worker(wid, tier, tape.bool("compiled"));
                        }
                        let _ = pane.on_tick(now, &workers, None, &terminal, &mut sink).unwrap();
                    }
                    2 => {
                        let nr = tape.int_in(4u16..=48, "new_rows");
                        let nc = tape.int_in(12u16..=150, "new_cols");
                        oracle.resize(nr, nc);
                        let _ = pane.on_resize(now, nr, nc, &workers, &terminal, &mut sink).unwrap();
                    }
                    3 => {
                        let mut telem = RunTelemetry::EMPTY;
                        let ncores = usize::from(tape.int_in(1u8..=64, "ncores"));
                        let load = tape.int_in(0u8..=100, "load");
                        let mut buf = [0u8; MAX_HUD_CORES];
                        for slot in buf.iter_mut().take(ncores) {
                            *slot = load;
                        }
                        telem.set_core_busy_pct(&buf[..ncores]);
                        telem.proc_cpu_pct = tape.int_in(0u16..=3200, "proc_cpu");
                        telem.io_read_bps = u64::from(tape.int_in(0u32..=1_000_000_000, "io_r"));
                        telem.io_write_bps = u64::from(tape.int_in(0u32..=200_000_000, "io_w"));
                        telem.phys_footprint_bytes = u64::from(tape.int_in(0u32..=500_000_000, "mem"));
                        telem.thread_count = tape.int_in(0u16..=64, "thr");
                        let _ = pane.on_tick(now, &workers, Some(&telem), &terminal, &mut sink).unwrap();
                    }
                    _ => {
                        let _ = pane.on_tick(now, &workers, None, &terminal, &mut sink).unwrap();
                    }
                }
                if was_always_passthrough {
                    actual_passthrough_bytes.extend_from_slice(&sink.0);
                    assert!(!sink.0.contains(&0x1b), "passthrough mode must never emit ANSI escapes");
                } else {
                    oracle.feed(&sink.0, false);
                    assert!(!oracle.saw_clear_whole_screen, "must never emit \\x1b[2J");
                    assert_eq!(oracle.sync_depth, 0, "DEC sync frames must always balance");
                    if let Some(g) = pane.geometry() {
                        if pane.mode() == SplitMode::Active {
                            assert_eq!((oracle.scroll_top, oracle.scroll_bot), (1, g.top_rows));
                            if !sink.0.is_empty() && sink.as_str().contains(&alloc::format!("\x1b[{};1H", g.dock_start)) {
                                let budget = usize::from(g.term_cols).saturating_sub(1);
                                let lines = extract_dock_lines(sink.as_str(), g.dock_start, g.dock_rows);
                                for (row_i, line) in lines.iter().enumerate() {
                                    let w = blaze_unicode::str_width(line.as_str());
                                    assert!(
                                        w <= budget,
                                        "sim dock row {row_i} overflowed budget {budget} with {w}: {line:?}"
                                    );
                                }
                            }
                        }
                    }
                }
            }

            sink.clear();
            let _ = pane.on_exit(&mut sink).unwrap();
            assert_eq!(pane.mode(), SplitMode::Finished);
            if was_always_passthrough {
                actual_passthrough_bytes.extend_from_slice(&sink.0);
                assert_eq!(actual_passthrough_bytes, expected_passthrough_bytes);
            } else {
                oracle.feed(&sink.0, false);
                assert_eq!(oracle.scroll_top, 1);
                assert_eq!(oracle.scroll_bot, oracle.term_rows);
                assert_eq!(oracle.sync_depth, 0);
                assert!(oracle.autowrap);
            }
        });
    }
}
