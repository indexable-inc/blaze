//! Themeable `btop`-grade sans-IO TUI fleet monitor for `blaze top` (`#![no_std]`, zero alloc,
//! `#![forbid(unsafe_code)]`).
//!
//! Renders all running Blaze builds, checks, tests, and `blaze run` processes alongside live host
//! CPU sparklines, per-core mini utilization bars, host RAM/swap gauges, load averages, and a
//! sortable interactive process table using [`crate::theme::Theme`] (Gruvbox Material default,
//! live-cyclable via `t` across `gruvbox`, `tokyo`, `catppuccin`, `nord`, and `mono`).
//!
//! Every frame is wrapped in DEC synchronized updates (`\x1b[?2026h`…`\x1b[?2026l`), clears each
//! row with EL-only (`\x1b[K`), and strictly enforces `visible_width <= cols` so narrow (`40×12`),
//! standard (`120×36`), and ultrawide (`220×60`) terminals never wrap or panic.

use core::cmp::Ordering;
use core::fmt::{self, Write as _};

use blaze_report::{palette::Token, terminal::Terminal};

use crate::live_slot::{LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LiveKind, LiveSlot};
use crate::run_line::LineBuf;
use crate::split_pane::{MAX_HUD_CORES, SparklineRing, hud_block_glyph, io_bps_to_pct};
use crate::theme::{Rgb, Theme, ThemePreset};

/// Maximum live Blaze processes tracked and rendered in one [`TopSnapshot`] (Rule 18 bound).
pub const MAX_TOP_PROCS: usize = 64;
/// Rolling sample history length for the host CPU sparkline strip.
pub const TOP_SPARKLINE_LEN: usize = 32;
/// Default poll interval in milliseconds.
pub const DEFAULT_TOP_INTERVAL_MS: u64 = 250;
/// Minimum allowed poll interval in milliseconds.
pub const MIN_TOP_INTERVAL_MS: u64 = 50;
/// Maximum allowed poll interval in milliseconds.
pub const MAX_TOP_INTERVAL_MS: u64 = 5_000;

/// Escape sequence entering alternate screen and hiding cursor for `blaze top` interactive TUI.
pub const ENTER_TOP_ALT: &[u8] = b"\x1b[?1049h\x1b[?25l\x1b[?7l";
/// Escape sequence leaving alternate screen and restoring cursor/autowrap cleanly on exit.
pub const LEAVE_TOP_ALT: &[u8] = b"\x1b[0m\x1b[?7h\x1b[?25h\x1b[?1049l";

/// Sort key for the `blaze top` process table.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum TopSort {
    #[default]
    Cpu,
    Footprint,
    Io,
    Pid,
    Uptime,
}

impl TopSort {
    /// Canonical lowercase name accepted by `--sort <col>`.
    pub const fn name(self) -> &'static str {
        match self {
            TopSort::Cpu => "cpu",
            TopSort::Footprint => "footprint",
            TopSort::Io => "io",
            TopSort::Pid => "pid",
            TopSort::Uptime => "uptime",
        }
    }

    /// Parses a sort key name (`cpu`, `footprint`, `io`, `pid`, `uptime`, ASCII case-insensitive).
    pub fn parse(raw: &str) -> Option<TopSort> {
        let s = raw.trim();
        if s.eq_ignore_ascii_case("cpu") {
            Some(TopSort::Cpu)
        } else if s.eq_ignore_ascii_case("footprint") {
            Some(TopSort::Footprint)
        } else if s.eq_ignore_ascii_case("io") {
            Some(TopSort::Io)
        } else if s.eq_ignore_ascii_case("pid") {
            Some(TopSort::Pid)
        } else if s.eq_ignore_ascii_case("uptime") {
            Some(TopSort::Uptime)
        } else {
            None
        }
    }

    /// Cycles to the next sort column (`cpu -> footprint -> io -> pid -> uptime -> cpu`).
    pub const fn next(self) -> TopSort {
        match self {
            TopSort::Cpu => TopSort::Footprint,
            TopSort::Footprint => TopSort::Io,
            TopSort::Io => TopSort::Pid,
            TopSort::Pid => TopSort::Uptime,
            TopSort::Uptime => TopSort::Cpu,
        }
    }
}

/// Interactive key events understood by [`TopView::handle_key`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TopKey {
    Quit,
    Up,
    Down,
    CycleSort,
    ReverseSort,
    CycleTheme,
    Faster,
    Slower,
    TogglePause,
    Home,
    End,
}

/// Parses one key event from raw terminal stdin bytes, returning `(key, bytes_consumed)`.
pub fn parse_key_bytes(bytes: &[u8]) -> Option<(TopKey, usize)> {
    let (&first, rest) = bytes.split_first()?;
    match first {
        b'q' | b'Q' | 0x03 => Some((TopKey::Quit, 1)),
        b'k' | b'K' => Some((TopKey::Up, 1)),
        b'j' | b'J' => Some((TopKey::Down, 1)),
        b's' | b'S' => Some((TopKey::CycleSort, 1)),
        b'r' | b'R' => Some((TopKey::ReverseSort, 1)),
        b't' | b'T' => Some((TopKey::CycleTheme, 1)),
        b'+' | b'=' => Some((TopKey::Faster, 1)),
        b'-' | b'_' => Some((TopKey::Slower, 1)),
        b'p' | b'P' | b' ' => Some((TopKey::TogglePause, 1)),
        b'g' => Some((TopKey::Home, 1)),
        b'G' => Some((TopKey::End, 1)),
        0x1b => match rest {
            [b'[', b'A', ..] => Some((TopKey::Up, 3)),
            [b'[', b'B', ..] => Some((TopKey::Down, 3)),
            [b'[', b'H', ..] => Some((TopKey::Home, 3)),
            [b'[', b'F', ..] => Some((TopKey::End, 3)),
            [b'O', b'A', ..] => Some((TopKey::Up, 3)),
            [b'O', b'B', ..] => Some((TopKey::Down, 3)),
            [] => Some((TopKey::Quit, 1)),
            _ => Some((TopKey::Quit, 1)),
        },
        _ => None,
    }
}

/// Action returned by [`TopView::handle_key`] to the thin host driver.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TopAction {
    None,
    Quit,
    IntervalChanged(u64),
    ThemeChanged(ThemePreset),
}

/// Point-in-time host machine metrics rendered in the system telemetry strip.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostSnapshot {
    /// Per-core utilization percentages (`0..=100`).
    pub core_busy_pct: [u8; MAX_HUD_CORES],
    /// Number of valid core buckets (`0..=MAX_HUD_CORES`).
    pub core_count: u8,
    /// Aggregate host CPU utilization (`0..=100`).
    pub cpu_total_pct: u8,
    /// Host RAM used in bytes.
    pub mem_used_bytes: u64,
    /// Host RAM total in bytes.
    pub mem_total_bytes: u64,
    /// Host swap used in bytes.
    pub swap_used_bytes: u64,
    /// Host swap total in bytes.
    pub swap_total_bytes: u64,
    /// 1-, 5-, and 15-minute load averages scaled by 100 (`142` = `1.42`).
    pub load_avg_x100: [u32; 3],
    /// Display wall-clock `(hour, minute, second)`.
    pub clock_hms: (u8, u8, u8),
}

impl HostSnapshot {
    /// Zeroed host snapshot.
    pub const EMPTY: HostSnapshot = HostSnapshot {
        core_busy_pct: [0; MAX_HUD_CORES],
        core_count: 0,
        cpu_total_pct: 0,
        mem_used_bytes: 0,
        mem_total_bytes: 0,
        swap_used_bytes: 0,
        swap_total_bytes: 0,
        load_avg_x100: [0; 3],
        clock_hms: (0, 0, 0),
    };

    /// Populates `core_busy_pct` (folding >64 cores into uniform buckets) and computes
    /// `cpu_total_pct` as the rounded mean across all sampled cores.
    pub fn set_core_busy_pct(&mut self, samples: &[u8]) {
        if samples.is_empty() {
            self.core_count = 0;
            self.cpu_total_pct = 0;
            return;
        }
        let sum_all: u64 = samples.iter().map(|&p| u64::from(p.min(100))).sum();
        let count_all = u64::try_from(samples.len()).expect("sample count fits in u64");
        self.cpu_total_pct = u8::try_from(((sum_all + count_all / 2) / count_all).min(100))
            .expect("percentage fits in u8");

        if samples.len() <= MAX_HUD_CORES {
            for (dst, &src) in self.core_busy_pct.iter_mut().zip(samples.iter()) {
                *dst = src.min(100);
            }
            self.core_count = u8::try_from(samples.len()).expect("HUD core count fits in u8");
            return;
        }
        let step = samples.len().div_ceil(MAX_HUD_CORES);
        let mut count = 0usize;
        for (dst, chunk) in self.core_busy_pct.iter_mut().zip(samples.chunks(step)) {
            let s: u64 = chunk.iter().map(|&p| u64::from(p.min(100))).sum();
            let c = u64::try_from(chunk.len().max(1)).expect("sample count fits in u64");
            *dst = u8::try_from(((s + c / 2) / c).min(100)).expect("percentage fits in u8");
            count += 1;
        }
        self.core_count = u8::try_from(count).expect("HUD core count fits in u8");
    }

    /// Valid slice of per-core busy percentages.
    pub fn cores(&self) -> &[u8] {
        let len = usize::from(self.core_count).min(MAX_HUD_CORES);
        self.core_busy_pct.get(..len).unwrap_or(&[])
    }

    /// Host memory used percentage (`0..=100`).
    pub const fn mem_used_pct(&self) -> u8 {
        if self.mem_total_bytes == 0 {
            return 0;
        }
        let total = u64_to_u128(self.mem_total_bytes);
        let num = u64_to_u128(self.mem_used_bytes)
            .saturating_mul(100)
            .saturating_add(total >> 1);
        let pct = match num.checked_div(total) {
            Some(v) => v,
            None => 0,
        };
        if pct > 100 { 100 } else { pct.to_le_bytes()[0] }
    }
}

const fn u64_to_u128(value: u64) -> u128 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    u128::from_le_bytes([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0])
}

impl Default for HostSnapshot {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// One live Blaze process entry combining its [`LiveSlot`] metadata with live OS telemetry rates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TopProcRow {
    pub slot: LiveSlot,
    /// Instantaneous disk read throughput in bytes/second.
    pub io_read_bps: u64,
    /// Instantaneous disk write throughput in bytes/second.
    pub io_write_bps: u64,
    /// Elapsed wall-clock uptime in milliseconds (`now_ms - started_ms`).
    pub uptime_ms: u64,
}

impl TopProcRow {
    /// Combined instantaneous disk I/O throughput in bytes/second.
    pub const fn io_total_bps(&self) -> u64 {
        self.io_read_bps.saturating_add(self.io_write_bps)
    }

    /// Effective I/O metric for sorting (instantaneous throughput, breaking ties by cumulative I/O).
    pub const fn io_sort_key(&self) -> (u64, u64) {
        (
            self.io_total_bps(),
            self.slot.read_bytes.saturating_add(self.slot.write_bytes),
        )
    }
}

/// Complete fleet & host snapshot passed into [`TopView::update`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TopSnapshot {
    pub now_ms: u64,
    pub host: HostSnapshot,
    procs: [Option<TopProcRow>; MAX_TOP_PROCS],
    proc_count: usize,
}

impl TopSnapshot {
    /// Empty snapshot at timestamp `now_ms`.
    pub const fn empty(now_ms: u64) -> TopSnapshot {
        TopSnapshot {
            now_ms,
            host: HostSnapshot::EMPTY,
            procs: [None; MAX_TOP_PROCS],
            proc_count: 0,
        }
    }

    /// Appends a process row if capacity (`MAX_TOP_PROCS`) remains.
    pub fn push_proc(&mut self, row: TopProcRow) {
        if let Some(slot) = self.procs.get_mut(self.proc_count) {
            *slot = Some(row);
            self.proc_count += 1;
        }
    }

    /// Number of live Blaze processes recorded in this snapshot.
    pub const fn proc_count(&self) -> usize {
        self.proc_count
    }

    /// Iterates all live process rows in insertion order.
    pub fn iter_procs(&self) -> impl Iterator<Item = &TopProcRow> {
        self.procs.iter().take(self.proc_count).flatten()
    }

    /// Returns the `idx`-th row if present.
    pub fn proc_at(&self, idx: usize) -> Option<&TopProcRow> {
        self.procs.get(idx)?.as_ref()
    }

    /// Sum of `cpu_pct_x10` across all live Blaze processes.
    pub fn total_cpu_pct_x10(&self) -> u32 {
        self.iter_procs().fold(0u32, |acc, p| acc.saturating_add(p.slot.cpu_pct_x10))
    }

    /// Sum of physical footprint bytes across all live Blaze processes.
    pub fn total_footprint_bytes(&self) -> u64 {
        self.iter_procs().fold(0u64, |acc, p| acc.saturating_add(p.slot.footprint_bytes))
    }

    /// Sum of RSS bytes across all live Blaze processes.
    pub fn total_rss_bytes(&self) -> u64 {
        self.iter_procs().fold(0u64, |acc, p| acc.saturating_add(p.slot.rss_bytes))
    }

    /// Sum of instantaneous I/O read+write bytes/second across all live Blaze processes.
    pub fn total_io_bps(&self) -> u64 {
        self.iter_procs().fold(0u64, |acc, p| acc.saturating_add(p.io_total_bps()))
    }
}

impl Default for TopSnapshot {
    fn default() -> Self {
        Self::empty(0)
    }
}

/// Construction options for [`TopView`] (Rule 83).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TopViewOpts {
    pub theme: Theme,
    pub preset: ThemePreset,
    pub sort: TopSort,
    pub sort_desc: bool,
    pub interval_ms: u64,
    pub unicode: bool,
}

impl TopViewOpts {
    /// Standard defaults (Gruvbox Material, sort by CPU descending, 250 ms refresh, Unicode).
    pub const DEFAULT: TopViewOpts = TopViewOpts {
        theme: Theme::GRUVBOX,
        preset: ThemePreset::Gruvbox,
        sort: TopSort::Cpu,
        sort_desc: true,
        interval_ms: DEFAULT_TOP_INTERVAL_MS,
        unicode: true,
    };
}

impl Default for TopViewOpts {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Sans-IO interactive state machine & renderer for `blaze top`.
pub struct TopView {
    theme: Theme,
    preset: ThemePreset,
    sort: TopSort,
    sort_desc: bool,
    selected: usize,
    scroll_offset: usize,
    interval_ms: u64,
    paused: bool,
    unicode: bool,
    cpu_history: SparklineRing<TOP_SPARKLINE_LEN>,
    snapshot: TopSnapshot,
}

impl TopView {
    /// Creates a new [`TopView`] with clamped `interval_ms`.
    pub const fn new(opts: TopViewOpts) -> TopView {
        let interval_ms = clamp_interval_ms(opts.interval_ms);
        TopView {
            theme: opts.theme,
            preset: opts.preset,
            sort: opts.sort,
            sort_desc: opts.sort_desc,
            selected: 0,
            scroll_offset: 0,
            interval_ms,
            paused: false,
            unicode: opts.unicode,
            cpu_history: SparklineRing::new(),
            snapshot: TopSnapshot::empty(0),
        }
    }

    /// Active [`Theme`].
    pub const fn theme(&self) -> Theme {
        self.theme
    }

    /// Active [`ThemePreset`] name tag.
    pub const fn preset(&self) -> ThemePreset {
        self.preset
    }

    /// Active [`TopSort`] column.
    pub const fn sort(&self) -> TopSort {
        self.sort
    }

    /// Whether sorting is descending (`true`) or ascending (`false`).
    pub const fn sort_desc(&self) -> bool {
        self.sort_desc
    }

    /// Active refresh interval in milliseconds.
    pub const fn interval_ms(&self) -> u64 {
        self.interval_ms
    }

    /// Whether live snapshot updates are paused (`p`).
    pub const fn is_paused(&self) -> bool {
        self.paused
    }

    /// Current selected row index in sorted order.
    pub const fn selected(&self) -> usize {
        self.selected
    }

    /// Latest stored [`TopSnapshot`].
    pub const fn snapshot(&self) -> &TopSnapshot {
        &self.snapshot
    }

    /// Ingests a freshly sampled [`TopSnapshot`] (no-op while paused) and clamps selection.
    pub fn update(&mut self, snap: TopSnapshot) {
        if self.paused {
            return;
        }
        self.cpu_history.push(snap.host.cpu_total_pct);
        self.snapshot = snap;
        self.clamp_selection();
    }

    /// Applies one interactive [`TopKey`] to the sans-IO view state.
    pub fn handle_key(&mut self, key: TopKey) -> TopAction {
        match key {
            TopKey::Quit => TopAction::Quit,
            TopKey::Up => {
                self.selected = self.selected.saturating_sub(1);
                if self.selected < self.scroll_offset {
                    self.scroll_offset = self.selected;
                }
                TopAction::None
            }
            TopKey::Down => {
                let count = self.snapshot.proc_count();
                if count > 0 && self.selected + 1 < count {
                    self.selected += 1;
                }
                TopAction::None
            }
            TopKey::Home => {
                self.selected = 0;
                self.scroll_offset = 0;
                TopAction::None
            }
            TopKey::End => {
                let count = self.snapshot.proc_count();
                if count > 0 {
                    self.selected = count - 1;
                }
                TopAction::None
            }
            TopKey::CycleSort => {
                self.sort = self.sort.next();
                self.sort_desc = !matches!(self.sort, TopSort::Pid);
                self.clamp_selection();
                TopAction::None
            }
            TopKey::ReverseSort => {
                self.sort_desc = !self.sort_desc;
                TopAction::None
            }
            TopKey::CycleTheme => {
                self.preset = self.preset.next();
                self.theme = self.preset.theme();
                TopAction::ThemeChanged(self.preset)
            }
            TopKey::Faster => {
                let next = next_faster_interval(self.interval_ms);
                self.interval_ms = next;
                TopAction::IntervalChanged(next)
            }
            TopKey::Slower => {
                let next = next_slower_interval(self.interval_ms);
                self.interval_ms = next;
                TopAction::IntervalChanged(next)
            }
            TopKey::TogglePause => {
                self.paused = !self.paused;
                TopAction::None
            }
        }
    }

    /// Populates `out` with indices into `self.snapshot` sorted by `(self.sort, self.sort_desc)`
    /// with deterministic `pid` tie-breaking, returning the number of valid entries.
    pub fn sorted_indices(&self, out: &mut [usize; MAX_TOP_PROCS]) -> usize {
        let count = self.snapshot.proc_count().min(MAX_TOP_PROCS);
        for (i, slot) in out.iter_mut().take(count).enumerate() {
            *slot = i;
        }
        let sort = self.sort;
        let desc = self.sort_desc;
        if let Some(slice) = out.get_mut(..count) {
            slice.sort_unstable_by(|&a, &b| {
                let Some(pa) = self.snapshot.proc_at(a) else {
                    return Ordering::Equal;
                };
                let Some(pb) = self.snapshot.proc_at(b) else {
                    return Ordering::Equal;
                };
                compare_rows(pa, pb, sort, desc)
            });
        }
        count
    }

    /// Renders a complete synchronized frame (`cols × rows`) into `out` using `theme` and
    /// `terminal` color capabilities.
    pub fn render(
        &self,
        cols: u16,
        rows: u16,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let cols = usize::from(cols.max(20));
        let rows = usize::from(rows.max(6));
        let uni = self.unicode;

        let mut order = [0usize; MAX_TOP_PROCS];
        let proc_count = self.sorted_indices(&mut order);
        let selected_idx = if proc_count == 0 {
            None
        } else {
            let sel = self.selected.min(proc_count - 1);
            order.get(sel).copied()
        };

        // DEC synchronized update start + cursor home (zero flicker, tmux-safe).
        if terminal.caps.color {
            out.write_str("\x1b[?2026h\x1b[H")?;
        }

        let mut row_num = 0usize;

        // 1. Header bar (1 row)
        self.render_header(cols, terminal, theme, out)?;
        finish_row(terminal, out, row_num + 1 < rows)?;
        row_num += 1;

        // 2. System telemetry strip (2 to 4 rows depending on terminal height)
        let show_detail = rows >= 14;
        let footer_rows = if show_detail { 2 } else { 1 };
        let show_cores_row = rows >= 11 && self.snapshot.host.core_count > 0;
        let show_mem_row = rows >= 9;

        // Top border of system panel
        if row_num + footer_rows + 3 < rows {
            render_section_border(cols, " SYSTEM ", true, uni, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        // Host CPU sparkline + load average row
        if row_num + footer_rows + 2 < rows {
            self.render_cpu_strip(cols, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        // Per-core mini utilization bars row(s)
        if show_cores_row && row_num + footer_rows + 2 < rows {
            let max_core_rows = if rows >= 24 && self.snapshot.host.core_count > 8 { 2 } else { 1 };
            let used = self.render_cores_grid(cols, max_core_rows, terminal, theme, out, row_num, rows)?;
            row_num += used;
        }

        // Host memory & swap bar row
        if show_mem_row && row_num + footer_rows + 2 < rows {
            self.render_mem_strip(cols, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        // 3. Process table divider + column header
        if row_num + footer_rows + 1 < rows {
            render_section_border(cols, " FLEET PROCESSES ", false, uni, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        let layout = TableLayout::for_cols(cols);
        if row_num + footer_rows < rows {
            self.render_table_header(&layout, cols, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        // 4. Process table body (fills all remaining rows above footer)
        let table_rows = rows.saturating_sub(row_num + footer_rows);
        let scroll = compute_scroll(self.selected, self.scroll_offset, proc_count, table_rows);

        if proc_count == 0 {
            for r in 0..table_rows {
                if r == table_rows / 2 {
                    render_empty_fleet_row(cols, uni, terminal, theme, out)?;
                } else {
                    render_blank_bordered_row(cols, uni, terminal, theme, out)?;
                }
                finish_row(terminal, out, row_num + 1 < rows)?;
                row_num += 1;
            }
        } else {
            for r in 0..table_rows {
                let rank = scroll + r;
                if let Some(&idx) = order.get(rank)
                    && rank < proc_count
                    && let Some(proc_row) = self.snapshot.proc_at(idx)
                {
                    let is_selected = rank == self.selected.min(proc_count - 1);
                    self.render_proc_row(&layout, cols, proc_row, is_selected, terminal, theme, out)?;
                } else {
                    render_blank_bordered_row(cols, uni, terminal, theme, out)?;
                }
                finish_row(terminal, out, row_num + 1 < rows)?;
                row_num += 1;
            }
        }

        // 5. Optional selected-process detail bar
        if show_detail && row_num + 1 < rows {
            let selected_proc = selected_idx.and_then(|idx| self.snapshot.proc_at(idx));
            self.render_detail_row(cols, selected_proc, terminal, theme, out)?;
            finish_row(terminal, out, row_num + 1 < rows)?;
            row_num += 1;
        }

        // 6. Keybindings footer row
        if row_num < rows {
            self.render_keybind_footer(cols, terminal, theme, out)?;
            finish_row(terminal, out, false)?;
        }

        if terminal.caps.color {
            out.write_str("\x1b[0m\x1b[?2026l")?;
        }
        Ok(())
    }

    fn clamp_selection(&mut self) {
        let count = self.snapshot.proc_count();
        if count == 0 {
            self.selected = 0;
            self.scroll_offset = 0;
        } else if self.selected >= count {
            self.selected = count - 1;
        }
    }

    fn render_header(
        &self,
        cols: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let mut used = 0usize;
        let sep = if self.unicode { " · " } else { " | " };

        used += write_clipped(out, cols, used, |w| {
            theme.write_styled(w, terminal, theme.accent, Token::Running, true, "blaze top")
        }, 9)?;

        let mut theme_badge = LineBuf::<32>::new();
        let _ = write!(theme_badge, "[{}]", self.preset.name());
        used += write_clipped(out, cols, used, |w| {
            w.write_str(" ")?;
            theme.write_styled(w, terminal, theme.accent_alt, Token::Warning, false, theme_badge.as_str())
        }, 1 + theme_badge.as_str().len())?;

        if self.paused {
            used += write_clipped(out, cols, used, |w| {
                w.write_str(" ")?;
                theme.write_styled(w, terminal, theme.thermal_peak, Token::Failure, true, "PAUSED")
            }, 7)?;
        }

        let (hh, mm, ss) = self.snapshot.host.clock_hms;
        let mut clock_buf = LineBuf::<32>::new();
        let _ = write!(clock_buf, "{hh:02}:{mm:02}:{ss:02}");
        used += write_clipped(out, cols, used, |w| {
            theme.write_styled(w, terminal, theme.border, Token::Dim, false, sep)?;
            theme.write_styled(w, terminal, theme.text, Token::Code, false, clock_buf.as_str())
        }, sep.chars().count() + clock_buf.as_str().len())?;

        let mut rate_buf = LineBuf::<16>::new();
        let _ = write!(rate_buf, "{}ms", self.interval_ms);
        used += write_clipped(out, cols, used, |w| {
            theme.write_styled(w, terminal, theme.border, Token::Dim, false, sep)?;
            theme.write_styled(w, terminal, theme.muted, Token::Dim, false, rate_buf.as_str())
        }, sep.chars().count() + rate_buf.as_str().len())?;

        // Fleet summary totals
        let count = self.snapshot.proc_count();
        let total_cpu_x10 = self.snapshot.total_cpu_pct_x10();
        let total_fp = self.snapshot.total_footprint_bytes();
        let mut summary = LineBuf::<64>::new();
        let _ = write!(
            summary,
            "{count} proc{}  CPU {}.{}%  MEM ",
            if count == 1 { "" } else { "s" },
            total_cpu_x10 / 10,
            total_cpu_x10 % 10
        );
        format_bytes_short(total_fp, &mut summary);

        let _ = write_clipped(out, cols, used, |w| {
            theme.write_styled(w, terminal, theme.border, Token::Dim, false, sep)?;
            theme.write_styled(w, terminal, theme.ok, Token::Success, false, summary.as_str())
        }, sep.chars().count() + summary.as_str().len())?;

        Ok(())
    }

    fn render_cpu_strip(
        &self,
        cols: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let uni = self.unicode;
        let vbar = if uni { "│" } else { "|" };
        let inner = cols.saturating_sub(2);
        let mut used = 0usize;

        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;

        let cpu_pct = self.snapshot.host.cpu_total_pct;
        let mut pct_str = LineBuf::<16>::new();
        let _ = write!(pct_str, " CPU {cpu_pct:>3}% ");
        used += write_clipped(out, inner, used, |w| {
            theme.write_styled(w, terminal, theme.thermal_color(cpu_pct), Theme::thermal_token(cpu_pct), true, pct_str.as_str())
        }, pct_str.as_str().len())?;

        // Gauge bar [████░░░]
        let gauge_cells = if inner >= 80 { 12 } else if inner >= 50 { 8 } else { 5 };
        if used + gauge_cells + 3 <= inner {
            theme.write_styled(out, terminal, theme.border, Token::Dim, false, "[")?;
            let filled = (usize::from(cpu_pct) * gauge_cells + 50) / 100;
            let fill_ch = if uni { "█" } else { "#" };
            let empty_ch = if uni { "░" } else { "." };
            for i in 0..gauge_cells {
                if i < filled {
                    let stop_pct = u8::try_from((((i + 1) * 100) / gauge_cells).min(100))
                        .expect("percentage fits in u8");
                    theme.write_styled(out, terminal, theme.thermal_color(stop_pct), Theme::thermal_token(stop_pct), false, fill_ch)?;
                } else {
                    theme.write_styled(out, terminal, theme.track, Token::Dim, false, empty_ch)?;
                }
            }
            theme.write_styled(out, terminal, theme.border, Token::Dim, false, "] ")?;
            used += gauge_cells + 3;
        }

        // Load average text (measure first so sparkline uses exact remaining budget)
        let [l1, l5, l15] = self.snapshot.host.load_avg_x100;
        let mut load_buf = LineBuf::<40>::new();
        let _ = write!(
            load_buf,
            " load {}.{:02} {}.{:02} {}.{:02} ",
            l1 / 100,
            l1 % 100,
            l5 / 100,
            l5 % 100,
            l15 / 100,
            l15 % 100
        );
        let load_w = if inner >= 60 { load_buf.as_str().len() } else { 0 };

        // Rolling thermal sparkline
        let spark_avail = inner.saturating_sub(used + load_w);
        let spark_w = spark_avail.min(TOP_SPARKLINE_LEN);
        if spark_w >= 4 {
            let mut recent = [0u8; TOP_SPARKLINE_LEN];
            if let Some(window) = recent.get_mut(..spark_w) {
                self.cpu_history.copy_recent_into(window);
                for &pct in window.iter() {
                    let glyph = hud_block_glyph(pct, uni);
                    let mut gbuf = [0u8; 4];
                    let gstr = glyph.encode_utf8(&mut gbuf);
                    theme.write_styled(
                        out,
                        terminal,
                        theme.thermal_color(pct),
                        Theme::thermal_token(pct),
                        false,
                        gstr,
                    )?;
                }
                used += spark_w;
            }
        }

        if load_w > 0 && used + load_w <= inner {
            let pad = inner.saturating_sub(used + load_w);
            write_spaces(out, pad)?;
            theme.write_styled(out, terminal, theme.muted, Token::Dim, false, load_buf.as_str())?;
            used += pad + load_w;
        }

        write_spaces(out, inner.saturating_sub(used))?;
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        Ok(())
    }

    fn render_cores_grid(
        &self,
        cols: usize,
        max_rows: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
        start_row: usize,
        total_rows: usize,
    ) -> Result<usize, fmt::Error> {
        let uni = self.unicode;
        let vbar = if uni { "│" } else { "|" };
        let inner = cols.saturating_sub(2);
        let cores = self.snapshot.host.cores();
        if cores.is_empty() || max_rows == 0 {
            return Ok(0);
        }

        // Wide layout: compact labeled cells `C00 ▆ 42% ` (10 chars each)
        const CELL_W: usize = 10;
        let cells_per_row = inner.saturating_sub(1) / CELL_W;

        if cells_per_row >= 4 && cores.len() <= cells_per_row * max_rows {
            let mut emitted = 0usize;
            for (row_idx, chunk) in cores.chunks(cells_per_row).take(max_rows).enumerate() {
                theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
                out.write_char(' ')?;
                let mut used = 1usize;
                for (offset, &pct) in chunk.iter().enumerate() {
                    let core_id = row_idx * cells_per_row + offset;
                    let mut lbl = LineBuf::<8>::new();
                    let _ = write!(lbl, "C{core_id:02} ");
                    theme.write_styled(out, terminal, theme.muted, Token::Dim, false, lbl.as_str())?;
                    let glyph = hud_block_glyph(pct, uni);
                    let mut gbuf = [0u8; 4];
                    let gstr = glyph.encode_utf8(&mut gbuf);
                    theme.write_styled(
                        out,
                        terminal,
                        theme.thermal_color(pct),
                        Theme::thermal_token(pct),
                        false,
                        gstr,
                    )?;
                    let mut num = LineBuf::<8>::new();
                    let _ = write!(num, "{pct:>3}% ");
                    theme.write_styled(out, terminal, theme.text, Token::Code, false, num.as_str())?;
                    used += CELL_W;
                }
                write_spaces(out, inner.saturating_sub(used))?;
                theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
                finish_row(terminal, out, start_row + emitted + 1 < total_rows)?;
                emitted += 1;
            }
            return Ok(emitted);
        }

        // Compact single-row thermal bar strip for narrow terminals or high core counts.
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        let mut prefix = LineBuf::<24>::new();
        let _ = write!(prefix, " CORES({}) ", cores.len());
        let mut used = 0usize;
        used += write_clipped(out, inner, used, |w| {
            theme.write_styled(w, terminal, theme.muted, Token::Dim, false, prefix.as_str())
        }, prefix.as_str().len())?;

        let avail = inner.saturating_sub(used + 1);
        let step = if avail > 0 && cores.len() > avail { cores.len().div_ceil(avail) } else { 1 };
        for chunk in cores.chunks(step) {
            if used >= inner {
                break;
            }
            let sum: u64 = chunk.iter().map(|&p| u64::from(p)).sum();
            let count = u64::try_from(chunk.len()).expect("sample count fits in u64");
            let pct = u8::try_from(((sum + count / 2) / count.max(1)).min(100))
                .expect("percentage fits in u8");
            let glyph = hud_block_glyph(pct, uni);
            let mut gbuf = [0u8; 4];
            let gstr = glyph.encode_utf8(&mut gbuf);
            theme.write_styled(out, terminal, theme.thermal_color(pct), Theme::thermal_token(pct), false, gstr)?;
            used += 1;
        }
        write_spaces(out, inner.saturating_sub(used))?;
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        finish_row(terminal, out, start_row + 1 < total_rows)?;
        Ok(1)
    }

    fn render_mem_strip(
        &self,
        cols: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let uni = self.unicode;
        let vbar = if uni { "│" } else { "|" };
        let inner = cols.saturating_sub(2);
        let mut used = 0usize;

        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;

        let mem_pct = self.snapshot.host.mem_used_pct();
        let mut lbl = LineBuf::<16>::new();
        let _ = write!(lbl, " MEM {mem_pct:>3}% ");
        used += write_clipped(out, inner, used, |w| {
            theme.write_styled(w, terminal, theme.thermal_color(mem_pct), Theme::thermal_token(mem_pct), true, lbl.as_str())
        }, lbl.as_str().len())?;

        let bar_cells = if inner >= 80 { 16 } else if inner >= 50 { 10 } else { 5 };
        if used + bar_cells + 3 <= inner {
            theme.write_styled(out, terminal, theme.border, Token::Dim, false, "[")?;
            let filled = (usize::from(mem_pct) * bar_cells + 50) / 100;
            let fill_ch = if uni { "█" } else { "#" };
            let empty_ch = if uni { "░" } else { "." };
            for i in 0..bar_cells {
                if i < filled {
                    let stop_pct = u8::try_from((((i + 1) * 100) / bar_cells).min(100))
                        .expect("percentage fits in u8");
                    theme.write_styled(out, terminal, theme.thermal_color(stop_pct), Theme::thermal_token(stop_pct), false, fill_ch)?;
                } else {
                    theme.write_styled(out, terminal, theme.track, Token::Dim, false, empty_ch)?;
                }
            }
            theme.write_styled(out, terminal, theme.border, Token::Dim, false, "] ")?;
            used += bar_cells + 3;
        }

        let mut mem_text = LineBuf::<64>::new();
        format_bytes_short(self.snapshot.host.mem_used_bytes, &mut mem_text);
        let _ = mem_text.write_str(" / ");
        format_bytes_short(self.snapshot.host.mem_total_bytes, &mut mem_text);
        if self.snapshot.host.swap_total_bytes > 0 && inner >= 65 {
            let _ = mem_text.write_str("  SWAP ");
            format_bytes_short(self.snapshot.host.swap_used_bytes, &mut mem_text);
            let _ = mem_text.write_str(" / ");
            format_bytes_short(self.snapshot.host.swap_total_bytes, &mut mem_text);
        }
        used += write_clipped(out, inner, used, |w| {
            theme.write_styled(w, terminal, theme.text, Token::Code, false, mem_text.as_str())
        }, mem_text.as_str().len())?;

        write_spaces(out, inner.saturating_sub(used))?;
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        Ok(())
    }

    fn render_table_header(
        &self,
        layout: &TableLayout,
        cols: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let vbar = if self.unicode { "│" } else { "|" };
        let arrow = match (self.sort_desc, self.unicode) {
            (true, true) => "▼",
            (false, true) => "▲",
            (true, false) => "v",
            (false, false) => "^",
        };
        let inner = cols.saturating_sub(2);
        let mut used = 0usize;

        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        out.write_str("  ")?;
        used += 2;

        let write_col = |out: &mut dyn fmt::Write, used: &mut usize, width: usize, name: &str, active: bool, right_align: bool| -> fmt::Result {
            if width == 0 || *used >= inner {
                return Ok(());
            }
            let take = width.min(inner.saturating_sub(*used));
            let mut buf = LineBuf::<32>::new();
            if active {
                let _ = write!(buf, "{name}{arrow}");
            } else {
                let _ = buf.write_str(name);
            }
            let color = if active { theme.accent } else { theme.muted };
            let token = if active { Token::Running } else { Token::Dim };
            let styled = theme.write_fg(out, terminal, color, token, active)?;
            write_padded(out, buf.as_str(), take, right_align)?;
            if styled {
                out.write_str("\x1b[0m")?;
            }
            *used += take;
            if *used < inner {
                out.write_char(' ')?;
                *used += 1;
            }
            Ok(())
        };

        write_col(out, &mut used, layout.pid_w, "PID", self.sort == TopSort::Pid, true)?;
        write_col(out, &mut used, layout.kind_w, "KIND", false, false)?;
        write_col(out, &mut used, layout.target_w, "TARGET", false, false)?;
        write_col(out, &mut used, layout.phase_w, "PHASE", false, false)?;
        write_col(out, &mut used, layout.cpu_w, "CPU%", self.sort == TopSort::Cpu, true)?;
        write_col(out, &mut used, layout.mem_w, "FOOTPRINT", self.sort == TopSort::Footprint, true)?;
        write_col(out, &mut used, layout.io_w, "IO R/W", self.sort == TopSort::Io, true)?;
        write_col(out, &mut used, layout.tasks_w, "TASKS", false, true)?;
        write_col(out, &mut used, layout.uptime_w, "UPTIME", self.sort == TopSort::Uptime, true)?;
        write_col(out, &mut used, layout.ws_w, "WORKSPACE", false, false)?;

        write_spaces(out, inner.saturating_sub(used))?;
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "renders one process row with layout, terminal, and theme")]
    fn render_proc_row(
        &self,
        layout: &TableLayout,
        cols: usize,
        row: &TopProcRow,
        selected: bool,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let vbar = if self.unicode { "│" } else { "|" };
        let cursor = if selected {
            if self.unicode { "▸ " } else { "> " }
        } else {
            "  "
        };
        let inner = cols.saturating_sub(2);
        let mut used = 0usize;

        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;

        if selected {
            // Render the whole inner row inside the selection highlight for crisp readability.
            let styled = theme.write_selected_start(out, terminal)?;
            out.write_str(cursor)?;
            used += 2;

            let mut pid_s = LineBuf::<16>::new();
            let _ = write!(pid_s, "{}", row.slot.pid);
            let mut cpu_s = LineBuf::<16>::new();
            let _ = write!(cpu_s, "{}.{}%", row.slot.cpu_pct_x10 / 10, row.slot.cpu_pct_x10 % 10);
            let mut mem_s = LineBuf::<16>::new();
            format_bytes_short(row.slot.footprint_bytes, &mut mem_s);
            let mut io_s = LineBuf::<24>::new();
            format_io_pair(row.io_read_bps, row.io_write_bps, &mut io_s);
            let mut tasks_s = LineBuf::<24>::new();
            format_tasks(row.slot.tasks_done, row.slot.tasks_total, &mut tasks_s);
            let mut up_s = LineBuf::<16>::new();
            format_uptime_short(row.uptime_ms, &mut up_s);
            let target = if row.slot.target_str().is_empty() { "-" } else { row.slot.target_str() };
            let phase = if row.slot.phase_str().is_empty() { "-" } else { row.slot.phase_str() };
            let ws = if row.slot.workspace_str().is_empty() { "-" } else { row.slot.workspace_str() };

            used += write_plain_cell(out, inner, used, layout.pid_w, pid_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.kind_w, row.slot.kind.label(), false)?;
            used += write_plain_cell(out, inner, used, layout.target_w, target, false)?;
            used += write_plain_cell(out, inner, used, layout.phase_w, phase, false)?;
            used += write_plain_cell(out, inner, used, layout.cpu_w, cpu_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.mem_w, mem_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.io_w, io_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.tasks_w, tasks_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.uptime_w, up_s.as_str(), true)?;
            used += write_plain_cell(out, inner, used, layout.ws_w, ws, false)?;

            write_spaces(out, inner.saturating_sub(used))?;
            if styled {
                out.write_str("\x1b[0m")?;
            }
            theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
            return Ok(());
        }

        out.write_str(cursor)?;
        used += 2;

        let mut pid_s = LineBuf::<16>::new();
        let _ = write!(pid_s, "{}", row.slot.pid);
        used += write_styled_cell(out, inner, used, layout.pid_w, pid_s.as_str(), true, terminal, theme, theme.muted, Token::Dim, false)?;

        let kind_rgb = kind_color(row.slot.kind, theme);
        used += write_styled_cell(out, inner, used, layout.kind_w, row.slot.kind.label(), false, terminal, theme, kind_rgb, Token::Running, true)?;

        let target = if row.slot.target_str().is_empty() { "-" } else { row.slot.target_str() };
        used += write_styled_cell(out, inner, used, layout.target_w, target, false, terminal, theme, theme.text, Token::Code, false)?;

        let phase = if row.slot.phase_str().is_empty() { "-" } else { row.slot.phase_str() };
        used += write_styled_cell(out, inner, used, layout.phase_w, phase, false, terminal, theme, theme.accent_alt, Token::Warning, false)?;

        let mut cpu_s = LineBuf::<16>::new();
        let _ = write!(cpu_s, "{}.{}%", row.slot.cpu_pct_x10 / 10, row.slot.cpu_pct_x10 % 10);
        let cpu_heat = u8::try_from((row.slot.cpu_pct_x10 / 10).min(100)).expect("percentage fits in u8");
        used += write_styled_cell(
            out,
            inner,
            used,
            layout.cpu_w,
            cpu_s.as_str(),
            true,
            terminal,
            theme,
            if row.slot.cpu_pct_x10 == 0 { theme.muted } else { theme.thermal_color(cpu_heat) },
            Theme::thermal_token(cpu_heat),
            cpu_heat >= 75,
        )?;

        let mut mem_s = LineBuf::<16>::new();
        format_bytes_short(row.slot.footprint_bytes, &mut mem_s);
        let mem_heat = footprint_heat_pct(row.slot.footprint_bytes);
        used += write_styled_cell(
            out,
            inner,
            used,
            layout.mem_w,
            mem_s.as_str(),
            true,
            terminal,
            theme,
            if row.slot.footprint_bytes == 0 { theme.muted } else { theme.thermal_color(mem_heat) },
            Theme::thermal_token(mem_heat),
            false,
        )?;

        let mut io_s = LineBuf::<24>::new();
        format_io_pair(row.io_read_bps, row.io_write_bps, &mut io_s);
        let io_heat = io_bps_to_pct(row.io_total_bps());
        used += write_styled_cell(
            out,
            inner,
            used,
            layout.io_w,
            io_s.as_str(),
            true,
            terminal,
            theme,
            if io_heat == 0 { theme.muted } else { theme.thermal_color(io_heat) },
            Theme::thermal_token(io_heat),
            false,
        )?;

        let mut tasks_s = LineBuf::<24>::new();
        format_tasks(row.slot.tasks_done, row.slot.tasks_total, &mut tasks_s);
        used += write_styled_cell(out, inner, used, layout.tasks_w, tasks_s.as_str(), true, terminal, theme, theme.text, Token::Code, false)?;

        let mut up_s = LineBuf::<16>::new();
        format_uptime_short(row.uptime_ms, &mut up_s);
        used += write_styled_cell(out, inner, used, layout.uptime_w, up_s.as_str(), true, terminal, theme, theme.muted, Token::Dim, false)?;

        let ws = if row.slot.workspace_str().is_empty() { "-" } else { row.slot.workspace_str() };
        used += write_styled_cell(out, inner, used, layout.ws_w, ws, false, terminal, theme, theme.muted, Token::Dim, false)?;

        write_spaces(out, inner.saturating_sub(used))?;
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
        Ok(())
    }

    fn render_detail_row(
        &self,
        cols: usize,
        selected: Option<&TopProcRow>,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let uni = self.unicode;
        let bl = if uni { "╰" } else { "+" };
        let br = if uni { "╯" } else { "+" };
        let hbar = if uni { "─" } else { "-" };

        let Some(row) = selected else {
            return render_bottom_border(cols, uni, terminal, theme, out);
        };

        let mut detail = LineBuf::<256>::new();
        let _ = write!(detail, " pid={} ppid={} thr={}", row.slot.pid, row.slot.ppid, row.slot.threads);
        if (row.slot.flags & LIVE_FLAG_JIT) != 0 {
            let _ = detail.write_str(" [jit]");
        }
        if (row.slot.flags & LIVE_FLAG_AOT) != 0 {
            let _ = detail.write_str(" [aot]");
        }
        if (row.slot.flags & LIVE_FLAG_LIVE_RELOAD) != 0 {
            let _ = detail.write_str(" [live]");
        }
        let _ = detail.write_str(" rss=");
        format_bytes_short(row.slot.rss_bytes, &mut detail);
        let _ = detail.write_str(" R=");
        format_bytes_short(row.slot.read_bytes, &mut detail);
        let _ = detail.write_str(" W=");
        format_bytes_short(row.slot.write_bytes, &mut detail);
        if !row.slot.workspace_str().is_empty() {
            let _ = write!(detail, " ws={}", row.slot.workspace_str());
        }
        let _ = detail.write_char(' ');

        let inner = cols.saturating_sub(2);
        let clip_w = detail.as_str().chars().count().min(inner);

        theme.write_styled(out, terminal, theme.border, Token::Dim, false, bl)?;
        let styled = theme.write_fg(out, terminal, theme.text, Token::Code, false)?;
        truncate_display(out, detail.as_str(), inner)?;
        if styled {
            out.write_str("\x1b[0m")?;
        }
        let fill = inner.saturating_sub(clip_w);
        if fill > 0 {
            let styled = theme.write_fg(out, terminal, theme.border, Token::Dim, false)?;
            for _ in 0..fill {
                out.write_str(hbar)?;
            }
            if styled {
                out.write_str("\x1b[0m")?;
            }
        }
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, br)?;
        Ok(())
    }

    fn render_keybind_footer(
        &self,
        cols: usize,
        terminal: &Terminal,
        theme: &Theme,
        out: &mut dyn fmt::Write,
    ) -> fmt::Result {
        let mut line = LineBuf::<160>::new();
        let _ = write!(
            line,
            "[q] quit  [j/k] select  [s] sort:{}  [r] {}  [t] theme:{}  [+/-] {}ms  [p] {}",
            self.sort.name(),
            if self.sort_desc { "desc" } else { "asc" },
            self.preset.name(),
            self.interval_ms,
            if self.paused { "resume" } else { "pause" },
        );
        let styled = theme.write_fg(out, terminal, theme.muted, Token::Dim, false)?;
        truncate_display(out, line.as_str(), cols)?;
        if styled {
            out.write_str("\x1b[0m")?;
        }
        Ok(())
    }
}

/// Responsive column widths computed for the current terminal width.
#[derive(Clone, Copy, Debug)]
struct TableLayout {
    pid_w: usize,
    kind_w: usize,
    target_w: usize,
    phase_w: usize,
    cpu_w: usize,
    mem_w: usize,
    io_w: usize,
    tasks_w: usize,
    uptime_w: usize,
    ws_w: usize,
}

impl TableLayout {
    fn for_cols(cols: usize) -> TableLayout {
        // Inner width excluding left/right borders and 2-char selection cursor.
        let avail = cols.saturating_sub(4);

        let pid_w = 7;
        let kind_w = 6;
        let cpu_w = 7;
        let mem_w = 9;

        if avail < 52 {
            // Narrow mode (`40x12`): PID KIND TARGET CPU% FOOTPRINT
            let fixed = pid_w + kind_w + cpu_w + mem_w + 4;
            let target_w = avail.saturating_sub(fixed).max(6);
            return TableLayout {
                pid_w,
                kind_w,
                target_w,
                phase_w: 0,
                cpu_w,
                mem_w,
                io_w: 0,
                tasks_w: 0,
                uptime_w: 0,
                ws_w: 0,
            };
        }

        if avail < 92 {
            // Medium mode (`80x24`): PID KIND TARGET PHASE CPU% FOOTPRINT UPTIME
            let phase_w = 10;
            let uptime_w = 7;
            let fixed = pid_w + kind_w + phase_w + cpu_w + mem_w + uptime_w + 6;
            let target_w = avail.saturating_sub(fixed).max(10);
            return TableLayout {
                pid_w,
                kind_w,
                target_w,
                phase_w,
                cpu_w,
                mem_w,
                io_w: 0,
                tasks_w: 0,
                uptime_w,
                ws_w: 0,
            };
        }

        // Full `btop` mode (`>= 96` cols): all 10 columns
        let phase_w = 11;
        let io_w = 15;
        let tasks_w = 9;
        let uptime_w = 8;
        let fixed = pid_w + kind_w + phase_w + cpu_w + mem_w + io_w + tasks_w + uptime_w + 9;
        let flex = avail.saturating_sub(fixed);
        let target_w = (flex * 2 / 5).clamp(12, 34);
        let ws_w = flex.saturating_sub(target_w);

        TableLayout {
            pid_w,
            kind_w,
            target_w,
            phase_w,
            cpu_w,
            mem_w,
            io_w,
            tasks_w,
            uptime_w,
            ws_w,
        }
    }
}

fn compare_rows(a: &TopProcRow, b: &TopProcRow, sort: TopSort, desc: bool) -> Ordering {
    let primary = match sort {
        TopSort::Cpu => a.slot.cpu_pct_x10.cmp(&b.slot.cpu_pct_x10),
        TopSort::Footprint => a.slot.footprint_bytes.cmp(&b.slot.footprint_bytes),
        TopSort::Io => a.io_sort_key().cmp(&b.io_sort_key()),
        TopSort::Pid => a.slot.pid.cmp(&b.slot.pid),
        TopSort::Uptime => a.uptime_ms.cmp(&b.uptime_ms),
    };
    let ordered = if desc { primary.reverse() } else { primary };
    ordered.then_with(|| a.slot.pid.cmp(&b.slot.pid))
}

const fn clamp_interval_ms(ms: u64) -> u64 {
    if ms < MIN_TOP_INTERVAL_MS {
        MIN_TOP_INTERVAL_MS
    } else if ms > MAX_TOP_INTERVAL_MS {
        MAX_TOP_INTERVAL_MS
    } else {
        ms
    }
}

const fn next_faster_interval(cur: u64) -> u64 {
    if cur > 2_000 {
        2_000
    } else if cur > 1_000 {
        1_000
    } else if cur > 500 {
        500
    } else if cur > 250 {
        250
    } else if cur > 100 {
        100
    } else {
        MIN_TOP_INTERVAL_MS
    }
}

const fn next_slower_interval(cur: u64) -> u64 {
    if cur < 100 {
        100
    } else if cur < 250 {
        250
    } else if cur < 500 {
        500
    } else if cur < 1_000 {
        1_000
    } else if cur < 2_000 {
        2_000
    } else {
        MAX_TOP_INTERVAL_MS
    }
}

const fn compute_scroll(selected: usize, current_scroll: usize, count: usize, visible: usize) -> usize {
    if count == 0 || visible == 0 {
        return 0;
    }
    let sel = if selected >= count { count - 1 } else { selected };
    let mut scroll = current_scroll;
    if sel < scroll {
        scroll = sel;
    } else if sel >= scroll + visible {
        scroll = sel + 1 - visible;
    }
    let max_scroll = count.saturating_sub(visible);
    if scroll > max_scroll { max_scroll } else { scroll }
}

const fn kind_color(kind: LiveKind, theme: &Theme) -> Rgb {
    match kind {
        LiveKind::Check => theme.accent,
        LiveKind::Build => theme.accent_alt,
        LiveKind::Run => theme.ok,
        LiveKind::Test => theme.thermal_high,
        LiveKind::Top => theme.muted,
        LiveKind::Unknown => theme.muted,
    }
}

const fn footprint_heat_pct(bytes: u64) -> u8 {
    // 0 -> 0%, 64 MiB -> 20%, 512 MiB -> 50%, 2 GiB -> 80%, >= 4 GiB -> 100%
    if bytes == 0 {
        0
    } else if bytes < 64 * 1024 * 1024 {
        15
    } else if bytes < 512 * 1024 * 1024 {
        40
    } else if bytes < 2 * 1024 * 1024 * 1024 {
        70
    } else if bytes < 4 * 1024 * 1024 * 1024 {
        88
    } else {
        100
    }
}

fn finish_row(terminal: &Terminal, out: &mut dyn fmt::Write, newline: bool) -> fmt::Result {
    if terminal.caps.color {
        out.write_str("\x1b[K")?;
    }
    if newline {
        out.write_str("\r\n")?;
    }
    Ok(())
}

fn render_section_border(
    cols: usize,
    title: &str,
    top: bool,
    unicode: bool,
    terminal: &Terminal,
    theme: &Theme,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let (l, r, h) = match (top, unicode) {
        (true, true) => ("╭", "╮", "─"),
        (false, true) => ("├", "┤", "─"),
        (_, false) => ("+", "+", "-"),
    };
    let inner = cols.saturating_sub(2);
    let title_w = title.chars().count();
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, l)?;
    if inner > title_w + 2 {
        theme.write_styled(out, terminal, theme.border, Token::Dim, false, h)?;
        theme.write_styled(out, terminal, theme.accent, Token::Running, true, title)?;
        let rem = inner.saturating_sub(1 + title_w);
        let styled = theme.write_fg(out, terminal, theme.border, Token::Dim, false)?;
        for _ in 0..rem {
            out.write_str(h)?;
        }
        if styled {
            out.write_str("\x1b[0m")?;
        }
    } else {
        let styled = theme.write_fg(out, terminal, theme.border, Token::Dim, false)?;
        for _ in 0..inner {
            out.write_str(h)?;
        }
        if styled {
            out.write_str("\x1b[0m")?;
        }
    }
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, r)?;
    Ok(())
}

fn render_bottom_border(
    cols: usize,
    unicode: bool,
    terminal: &Terminal,
    theme: &Theme,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let (l, r, h) = if unicode { ("╰", "╯", "─") } else { ("+", "+", "-") };
    let inner = cols.saturating_sub(2);
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, l)?;
    let styled = theme.write_fg(out, terminal, theme.border, Token::Dim, false)?;
    for _ in 0..inner {
        out.write_str(h)?;
    }
    if styled {
        out.write_str("\x1b[0m")?;
    }
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, r)?;
    Ok(())
}

fn render_blank_bordered_row(
    cols: usize,
    unicode: bool,
    terminal: &Terminal,
    theme: &Theme,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let vbar = if unicode { "│" } else { "|" };
    let inner = cols.saturating_sub(2);
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
    write_spaces(out, inner)?;
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
    Ok(())
}

fn render_empty_fleet_row(
    cols: usize,
    unicode: bool,
    terminal: &Terminal,
    theme: &Theme,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let vbar = if unicode { "│" } else { "|" };
    let inner = cols.saturating_sub(2);
    let msg = "No active Blaze processes — run `blaze check|build|run|test` to monitor live";
    let mut clipped = LineBuf::<96>::new();
    truncate_display(&mut clipped, msg, inner)?;
    let w = clipped.as_str().chars().count();
    let left_pad = inner.saturating_sub(w) / 2;
    let right_pad = inner.saturating_sub(left_pad + w);

    theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
    write_spaces(out, left_pad)?;
    theme.write_styled(out, terminal, theme.muted, Token::Dim, false, clipped.as_str())?;
    write_spaces(out, right_pad)?;
    theme.write_styled(out, terminal, theme.border, Token::Dim, false, vbar)?;
    Ok(())
}

fn write_clipped(
    out: &mut dyn fmt::Write,
    budget: usize,
    used: usize,
    f: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result,
    width: usize,
) -> Result<usize, fmt::Error> {
    if used + width > budget {
        return Ok(0);
    }
    f(out)?;
    Ok(width)
}

fn write_plain_cell(
    out: &mut dyn fmt::Write,
    inner: usize,
    used: usize,
    width: usize,
    text: &str,
    right_align: bool,
) -> Result<usize, fmt::Error> {
    if width == 0 || used >= inner {
        return Ok(0);
    }
    let take = width.min(inner.saturating_sub(used));
    write_padded(out, text, take, right_align)?;
    let mut written = take;
    if used + written < inner {
        out.write_char(' ')?;
        written += 1;
    }
    Ok(written)
}

#[expect(clippy::too_many_arguments, reason = "cell formatting with width, alignment, terminal, and theme")]
fn write_styled_cell(
    out: &mut dyn fmt::Write,
    inner: usize,
    used: usize,
    width: usize,
    text: &str,
    right_align: bool,
    terminal: &Terminal,
    theme: &Theme,
    rgb: Rgb,
    fallback: Token,
    bold: bool,
) -> Result<usize, fmt::Error> {
    if width == 0 || used >= inner {
        return Ok(0);
    }
    let take = width.min(inner.saturating_sub(used));
    let styled = theme.write_fg(out, terminal, rgb, fallback, bold)?;
    write_padded(out, text, take, right_align)?;
    if styled {
        out.write_str("\x1b[0m")?;
    }
    let mut written = take;
    if used + written < inner {
        out.write_char(' ')?;
        written += 1;
    }
    Ok(written)
}

fn write_padded(out: &mut dyn fmt::Write, text: &str, width: usize, right_align: bool) -> fmt::Result {
    let len = text.chars().count().min(width);
    let pad = width.saturating_sub(len);
    if right_align {
        write_spaces(out, pad)?;
        truncate_display(out, text, width)
    } else {
        truncate_display(out, text, width)?;
        write_spaces(out, pad)
    }
}

fn truncate_display(out: &mut dyn fmt::Write, text: &str, max_chars: usize) -> fmt::Result {
    if max_chars == 0 {
        return Ok(());
    }
    let total = text.chars().count();
    if total <= max_chars {
        return out.write_str(text);
    }
    if max_chars <= 1 {
        return out.write_char('~');
    }
    for ch in text.chars().take(max_chars - 1) {
        out.write_char(ch)?;
    }
    out.write_char('~')
}

fn write_spaces(out: &mut dyn fmt::Write, count: usize) -> fmt::Result {
    const SPACES: &str = "                                ";
    let mut rem = count;
    while rem > 0 {
        let take = rem.min(SPACES.len());
        out.write_str(SPACES.get(..take).unwrap_or(" "))?;
        rem -= take;
    }
    Ok(())
}

/// Formats byte sizes concisely (`0B`, `512K`, `68.4M`, `18.4G`).
pub fn format_bytes_short(bytes: u64, out: &mut dyn fmt::Write) {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    if bytes >= GIB {
        let tenths = (bytes.saturating_mul(10) + GIB / 2) / GIB;
        let _ = write!(out, "{}.{}G", tenths / 10, tenths % 10);
    } else if bytes >= MIB {
        let tenths = (bytes.saturating_mul(10) + MIB / 2) / MIB;
        let _ = write!(out, "{}.{}M", tenths / 10, tenths % 10);
    } else if bytes >= KIB {
        let k = (bytes + KIB / 2) / KIB;
        let _ = write!(out, "{k}K");
    } else {
        let _ = write!(out, "{bytes}B");
    }
}

fn format_io_pair(read_bps: u64, write_bps: u64, out: &mut dyn fmt::Write) {
    if read_bps == 0 && write_bps == 0 {
        let _ = out.write_str("-");
        return;
    }
    format_bytes_short(read_bps, out);
    let _ = out.write_char('/');
    format_bytes_short(write_bps, out);
}

fn format_tasks(done: u32, total: u32, out: &mut dyn fmt::Write) {
    if total == 0 && done == 0 {
        let _ = out.write_str("-");
    } else if total > 0 {
        let _ = write!(out, "{done}/{total}");
    } else {
        let _ = write!(out, "{done}");
    }
}

fn format_uptime_short(uptime_ms: u64, out: &mut dyn fmt::Write) {
    let secs = uptime_ms / 1_000;
    if secs < 60 {
        let tenths = (uptime_ms % 1_000) / 100;
        let _ = write!(out, "{secs}.{tenths}s");
    } else if secs < 3_600 {
        let _ = write!(out, "{}m{:02}s", secs / 60, secs % 60);
    } else {
        let _ = write!(out, "{}h{:02}m", secs / 3_600, (secs % 3_600) / 60);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_report::{
        Caps as ReportCaps,
        palette::{Depth, Ground},
    };

    fn truecolor_term() -> Terminal {
        Terminal {
            caps: ReportCaps { color: true, links: false, width: Some(120) },
            progress: false,
            tmux: false,
            colors: Depth::True,
            ground: Ground::Dark,
            ..Terminal::PIPE
        }
    }

    fn make_proc(
        pid: u32,
        kind: LiveKind,
        target: &str,
        phase: &str,
        cpu_x10: u32,
        footprint: u64,
        io_r: u64,
        uptime_ms: u64,
    ) -> TopProcRow {
        let mut slot = LiveSlot {
            pid,
            ppid: 1,
            kind,
            flags: LIVE_FLAG_JIT,
            cpu_pct_x10: cpu_x10,
            threads: 8,
            footprint_bytes: footprint,
            rss_bytes: footprint + 1024 * 1024,
            read_bytes: io_r * 2,
            write_bytes: 1024 * 1024,
            tasks_done: 42,
            tasks_total: 100,
            ..LiveSlot::EMPTY
        };
        slot.set_target(target);
        slot.set_phase(phase);
        slot.set_workspace("/Volumes/Projects/blaze");
        TopProcRow { slot, io_read_bps: io_r, io_write_bps: 0, uptime_ms }
    }

    fn sample_snapshot() -> TopSnapshot {
        let mut snap = TopSnapshot::empty(10_000);
        snap.host.set_core_busy_pct(&[12, 45, 78, 95, 22, 60, 88, 30]);
        snap.host.mem_total_bytes = 32 * 1024 * 1024 * 1024;
        snap.host.mem_used_bytes = 18 * 1024 * 1024 * 1024;
        snap.host.load_avg_x100 = [245, 198, 172];
        snap.host.clock_hms = (14, 32, 9);
        snap.push_proc(make_proc(1001, LiveKind::Check, "blaze-screen", "bodies", 120, 96 * 1024 * 1024, 5_000_000, 4_200));
        snap.push_proc(make_proc(1002, LiveKind::Build, "blaze-cli", "emit", 845, 512 * 1024 * 1024, 1_000_000, 12_500));
        snap.push_proc(make_proc(1003, LiveKind::Run, "demo-app", "running", 350, 64 * 1024 * 1024, 90_000_000, 95_000));
        snap
    }

    #[test]
    fn renders_cleanly_across_narrow_normal_and_wide_sizes_with_theme_colors() {
        let mut view = TopView::new(TopViewOpts::DEFAULT);
        view.update(sample_snapshot());
        let term = truecolor_term();
        let theme = view.theme();

        for (cols, rows) in [(20u16, 6u16), (40, 12), (80, 24), (120, 36), (220, 60)] {
            let mut buf = LineBuf::<65536>::new();
            view.render(cols, rows, &term, &theme, &mut buf)
                .expect("render fits buffer without error");
            let text = buf.as_str();
            assert!(text.contains("blaze top"), "missing header at {cols}x{rows}");
            assert!(text.contains("\x1b[?2026h"), "missing DEC sync start at {cols}x{rows}");
            assert!(text.contains("\x1b[?2026l"), "missing DEC sync end at {cols}x{rows}");
            assert!(!text.contains("\x1b[2J"), "must never emit full-screen clear");
            // Gruvbox border RGB (124, 111, 100) and accent RGB (125, 174, 163)
            assert!(text.contains("38;2;125;174;163m"), "missing Gruvbox accent at {cols}x{rows}");
            if rows >= 12 {
                assert!(text.contains("1002"), "missing top CPU process row at {cols}x{rows}");
                assert!(text.contains("blaze-cli") || text.contains("blaze~"), "missing target at {cols}x{rows}");
            }
        }

        // Pipe terminal emits zero ANSI escape sequences.
        let mut plain = LineBuf::<32768>::new();
        view.render(120, 36, &Terminal::PIPE, &theme, &mut plain).expect("plain render");
        assert!(!plain.as_str().contains('\x1b'), "plain terminal must emit zero ANSI escapes");
        assert!(plain.as_str().contains("blaze-cli"));
        assert!(plain.as_str().contains("14:32:09"));
    }

    #[test]
    fn empty_fleet_renders_helpful_message() {
        let mut view = TopView::new(TopViewOpts::DEFAULT);
        let mut empty = TopSnapshot::empty(5_000);
        empty.host.set_core_busy_pct(&[5, 10, 15, 20]);
        empty.host.mem_total_bytes = 16 * 1024 * 1024 * 1024;
        empty.host.mem_used_bytes = 4 * 1024 * 1024 * 1024;
        view.update(empty);

        let mut buf = LineBuf::<32768>::new();
        view.render(100, 24, &Terminal::PIPE, &Theme::GRUVBOX, &mut buf).expect("render empty");
        assert!(buf.as_str().contains("No active Blaze processes"));
    }

    #[test]
    fn sorting_reverse_theme_cycling_interval_and_key_parsing() {
        let mut view = TopView::new(TopViewOpts::DEFAULT);
        view.update(sample_snapshot());

        let mut order = [0usize; MAX_TOP_PROCS];
        // Default: CPU descending -> 1002 (84.5%), 1003 (35.0%), 1001 (12.0%)
        assert_eq!(view.sorted_indices(&mut order), 3);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1002);
        assert_eq!(view.snapshot().proc_at(order[1]).unwrap().slot.pid, 1003);
        assert_eq!(view.snapshot().proc_at(order[2]).unwrap().slot.pid, 1001);

        // Reverse (`r`) -> ascending CPU: 1001, 1003, 1002
        view.handle_key(TopKey::ReverseSort);
        view.sorted_indices(&mut order);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1001);

        // Cycle sort (`s`): Cpu -> Footprint (desc: 1002 512M, 1001 96M, 1003 64M)
        view.handle_key(TopKey::CycleSort);
        assert_eq!(view.sort(), TopSort::Footprint);
        view.sorted_indices(&mut order);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1002);
        assert_eq!(view.snapshot().proc_at(order[1]).unwrap().slot.pid, 1001);

        // Cycle sort (`s`): Footprint -> Io (desc: 1003 90MB/s, 1001 5MB/s, 1002 1MB/s)
        view.handle_key(TopKey::CycleSort);
        assert_eq!(view.sort(), TopSort::Io);
        view.sorted_indices(&mut order);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1003);

        // Cycle sort (`s`): Io -> Pid (asc: 1001, 1002, 1003)
        view.handle_key(TopKey::CycleSort);
        assert_eq!(view.sort(), TopSort::Pid);
        view.sorted_indices(&mut order);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1001);

        // Cycle sort (`s`): Pid -> Uptime (desc: 1003 95s, 1002 12.5s, 1001 4.2s)
        view.handle_key(TopKey::CycleSort);
        assert_eq!(view.sort(), TopSort::Uptime);
        view.sorted_indices(&mut order);
        assert_eq!(view.snapshot().proc_at(order[0]).unwrap().slot.pid, 1003);

        // Theme cycling (`t`)
        assert_eq!(view.preset(), ThemePreset::Gruvbox);
        assert_eq!(view.handle_key(TopKey::CycleTheme), TopAction::ThemeChanged(ThemePreset::Tokyo));
        assert_eq!(view.theme(), Theme::TOKYO);
        assert_eq!(view.handle_key(TopKey::CycleTheme), TopAction::ThemeChanged(ThemePreset::Catppuccin));
        assert_eq!(view.handle_key(TopKey::CycleTheme), TopAction::ThemeChanged(ThemePreset::Nord));
        assert_eq!(view.handle_key(TopKey::CycleTheme), TopAction::ThemeChanged(ThemePreset::Mono));
        assert_eq!(view.handle_key(TopKey::CycleTheme), TopAction::ThemeChanged(ThemePreset::Gruvbox));

        // Pause (`p`) ignores updates until resumed
        view.handle_key(TopKey::TogglePause);
        assert!(view.is_paused());
        view.update(TopSnapshot::empty(99_999));
        assert_eq!(view.snapshot().proc_count(), 3);
        view.handle_key(TopKey::TogglePause);
        assert!(!view.is_paused());

        // Interval adjustment (`+` / `-`)
        assert_eq!(view.handle_key(TopKey::Faster), TopAction::IntervalChanged(100));
        assert_eq!(view.handle_key(TopKey::Slower), TopAction::IntervalChanged(250));

        // Raw key byte parsing
        assert_eq!(parse_key_bytes(b"q"), Some((TopKey::Quit, 1)));
        assert_eq!(parse_key_bytes(&[0x03]), Some((TopKey::Quit, 1)));
        assert_eq!(parse_key_bytes(&[0x1b]), Some((TopKey::Quit, 1)));
        assert_eq!(parse_key_bytes(b"\x1b[A"), Some((TopKey::Up, 3)));
        assert_eq!(parse_key_bytes(b"\x1b[B"), Some((TopKey::Down, 3)));
        assert_eq!(parse_key_bytes(b"j"), Some((TopKey::Down, 1)));
        assert_eq!(parse_key_bytes(b"k"), Some((TopKey::Up, 1)));
        assert_eq!(parse_key_bytes(b"t"), Some((TopKey::CycleTheme, 1)));
    }
}
