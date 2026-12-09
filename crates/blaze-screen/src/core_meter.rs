//! Shared live per-core CPU & worker utilization meter (`#![no_std]`, zero alloc, sans-IO).
//!
//! One shared home (Rule 30) rendered by both [`crate::dashboard`] (`blaze check` / `blaze build`)
//! and [`crate::test_tui`] (`blaze test`).
//!
//! Visual design (`btop`-style compact live bar strip):
//! - Idle `< 5%`: dim `▁` (`Token::Dim`)
//! - Low `5–49%`: cool sky/teal `▂▃▄` (`Token::Running`)
//! - Busy `50–84%`: bright emerald `▅▆▇` (`Token::Success`)
//! - Saturated `85–100%`: warm amber/ember `█` (`Token::Warning`)
//! - ASCII fallback (`!unicode`): `._-=#` with `" - "` separators (100% pure ASCII).
//!
//! Example on an 18-core Apple Silicon Mac:
//! ` cores [██▇█▆█▇██▅▇██▁▂▁█▆] 74% · 13/18 active`
//!
//! On > 32 cores (64- and 128-core Linux servers) or narrow terminals (`60` cols), cores compact
//! cleanly into uniform `2c`/`4c`/`8c` buckets (`<= 64` cells max) so the strip strictly fits
//! `cols - 1` display columns and never wraps or clips mid-character.

use core::fmt;
use core::fmt::Write as _;

use blaze_report::{palette::Token, terminal::Terminal};

use crate::dashboard::MAX_WORKERS;
use crate::run_line::LineBuf;

/// Maximum logical cores represented in [`CoreUtilization`] (Rule 18 bound; 128-core servers).
pub const MAX_CORES: usize = 128;

/// Minimum utilization percentage (`5%`) for a core or worker slot to count as active.
pub const CORE_ACTIVE_THRESHOLD_PCT: u8 = 5;

/// Sliding-window depth (in samples) for [`WorkerDutyTracker`] (8 × ~200–250 ms ≈ 1.6–2.0 s).
pub const WORKER_DUTY_WINDOW: u8 = 8;

/// Maximum number of bar cells emitted even on wide 128-core servers so the bar stays scannable.
const MAX_BAR_CELLS: usize = 64;

/// Provenance of the active per-core / per-worker utilization readings in [`CoreUtilization`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum CoreSampleSource {
    /// No utilization samples have been recorded yet.
    #[default]
    None,
    /// Real per-core OS CPU utilization deltas (`0..=100%` from `blaze-sys`).
    OsCpu,
    /// Blaze's own per-worker-slot sliding-window busy duty cycle (`0..=100%`).
    WorkerSlots,
}

/// Fixed-capacity, zero-allocation snapshot of live per-core CPU and per-worker-slot utilization.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CoreUtilization {
    /// Per-core OS CPU utilization (`0..=100` percent).
    pub pct: [u8; MAX_CORES],
    /// Number of valid entries in `pct` (`0..=MAX_CORES`).
    pub count: u8,
    /// Primary source displayed by the meter (`OsCpu` when available, else `WorkerSlots`).
    pub source: CoreSampleSource,
    /// Blaze's own per-worker-slot sliding-window busy percentage (`0..=100`).
    pub worker_busy_pct: [u8; MAX_WORKERS],
    /// Number of valid worker slots in `worker_busy_pct` (`0..=MAX_WORKERS`).
    pub worker_slot_count: u8,
}

impl CoreUtilization {
    /// Empty snapshot with no readings.
    pub const EMPTY: Self = Self {
        pct: [0; MAX_CORES],
        count: 0,
        source: CoreSampleSource::None,
        worker_busy_pct: [0; MAX_WORKERS],
        worker_slot_count: 0,
    };

    /// Builds a snapshot populated from OS per-core CPU utilization percentages (`0..=100`).
    pub fn from_os_pct(samples: &[u8]) -> Self {
        let mut out = Self::EMPTY;
        out.set_os_pct(samples);
        out
    }

    /// Builds a snapshot populated from Blaze's per-worker-slot busy percentages (`0..=100`).
    pub fn from_worker_busy_pct(samples: &[u8]) -> Self {
        let mut out = Self::EMPTY;
        out.set_worker_busy_pct(samples);
        out
    }

    /// Replaces the OS per-core CPU percentages (clamping each value to `0..=100`).
    pub fn set_os_pct(&mut self, samples: &[u8]) {
        let n = samples.len().min(MAX_CORES);
        let mut i = 0usize;
        while i < n {
            if let (Some(&src), Some(dst)) = (samples.get(i), self.pct.get_mut(i)) {
                *dst = src.min(100);
            }
            i += 1;
        }
        self.count = u8::try_from(n).expect("core count fits in u8");
        if n > 0 {
            self.source = CoreSampleSource::OsCpu;
        } else if self.worker_slot_count > 0 {
            self.source = CoreSampleSource::WorkerSlots;
        } else {
            self.source = CoreSampleSource::None;
        }
    }

    /// Replaces Blaze's per-worker-slot busy percentages (clamping each value to `0..=100`).
    pub fn set_worker_busy_pct(&mut self, samples: &[u8]) {
        let n = samples.len().min(MAX_WORKERS);
        let mut i = 0usize;
        while i < n {
            if let (Some(&src), Some(dst)) = (samples.get(i), self.worker_busy_pct.get_mut(i)) {
                *dst = src.min(100);
            }
            i += 1;
        }
        self.worker_slot_count = u8::try_from(n).expect("worker count fits in u8");
        if self.count == 0 {
            self.source = if n > 0 { CoreSampleSource::WorkerSlots } else { CoreSampleSource::None };
        }
    }

    /// Merges non-empty OS CPU and/or worker-slot readings from `other` into `self` without
    /// discarding existing telemetry of the other kind.
    pub fn merge_from(&mut self, other: &Self) {
        if other.count > 0 && other.source == CoreSampleSource::OsCpu {
            let n = usize::from(other.count).min(MAX_CORES);
            self.set_os_pct(&other.pct[..n]);
        }
        if other.worker_slot_count > 0 {
            let n = usize::from(other.worker_slot_count).min(MAX_WORKERS);
            self.set_worker_busy_pct(&other.worker_busy_pct[..n]);
        }
    }

    /// Returns the primary utilization slice and its source: OS per-core CPU when available,
    /// otherwise Blaze's per-worker-slot busy percentages.
    pub fn active_slice(&self) -> (&[u8], CoreSampleSource) {
        if self.source == CoreSampleSource::OsCpu && self.count > 0 {
            let len = usize::from(self.count).min(MAX_CORES);
            (&self.pct[..len], CoreSampleSource::OsCpu)
        } else if self.worker_slot_count > 0 {
            let len = usize::from(self.worker_slot_count).min(MAX_WORKERS);
            (&self.worker_busy_pct[..len], CoreSampleSource::WorkerSlots)
        } else {
            (&[], CoreSampleSource::None)
        }
    }

    /// Whether no OS CPU or worker-slot samples are present.
    pub fn is_empty(&self) -> bool {
        self.active_slice().0.is_empty()
    }

    /// Rounded mean utilization (`0..=100`) across the active slice.
    pub fn aggregate_pct(&self) -> u8 {
        mean_pct(self.active_slice().0)
    }

    /// Rounded mean busy percentage across Blaze's own worker slots, if tracked.
    pub fn worker_aggregate_pct(&self) -> Option<u8> {
        let len = usize::from(self.worker_slot_count).min(MAX_WORKERS);
        if len == 0 {
            None
        } else {
            Some(mean_pct(&self.worker_busy_pct[..len]))
        }
    }

    /// Number of cores/slots in the active slice at or above [`CORE_ACTIVE_THRESHOLD_PCT`] (`5%`).
    pub fn active_count(&self) -> usize {
        self.active_slice()
            .0
            .iter()
            .filter(|&&p| p >= CORE_ACTIVE_THRESHOLD_PCT)
            .count()
    }

    /// Peak utilization (`0..=100`) across the active slice.
    pub fn peak_pct(&self) -> u8 {
        self.active_slice().0.iter().copied().max().unwrap_or(0).min(100)
    }
}

impl Default for CoreUtilization {
    fn default() -> Self {
        Self::EMPTY
    }
}

fn mean_pct(slice: &[u8]) -> u8 {
    if slice.is_empty() {
        return 0;
    }
    let mut sum = 0u32;
    for &v in slice {
        sum = sum.saturating_add(u32::from(v.min(100)));
    }
    let n = u32::try_from(slice.len()).expect("core or worker count fits in u32");
    let avg = sum.saturating_add(n / 2) / n;
    u8::try_from(avg).unwrap_or(100).min(100)
}

/// Zero-allocation sliding-window duty-cycle tracker for up to [`MAX_WORKERS`] (64) worker slots.
///
/// Stores an 8-tick bitmask per slot so each ~200–250 ms sample yields a smooth `0..=100%`
/// saturation reading over the trailing ~1.6–2.0 s window even when OS CPU sampling is unavailable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerDutyTracker {
    history: [u8; MAX_WORKERS],
    slot_count: u8,
    samples: u8,
}

impl WorkerDutyTracker {
    pub const EMPTY: Self = Self { history: [0; MAX_WORKERS], slot_count: 0, samples: 0 };

    pub const fn new() -> Self {
        Self::EMPTY
    }

    /// Records one tick of per-slot busy booleans (`busy.len()` clamped to [`MAX_WORKERS`]).
    pub fn record_busy(&mut self, busy: &[bool]) {
        let count = busy.len().min(MAX_WORKERS);
        if count == 0 {
            return;
        }
        let count_u8 = u8::try_from(count).expect("worker count fits in u8");
        if count_u8 > self.slot_count {
            self.slot_count = count_u8;
        }
        self.samples = self.samples.saturating_add(1).min(WORKER_DUTY_WINDOW);
        let limit = usize::from(self.slot_count).min(MAX_WORKERS);
        for i in 0..limit {
            let is_busy = busy.get(i).copied().unwrap_or(false);
            if let Some(mask) = self.history.get_mut(i) {
                *mask = (*mask << 1) | u8::from(is_busy);
            }
        }
    }

    /// Convenience tick when only `(active, total)` worker counts are known: marks slots
    /// `0..active` busy and `active..total` idle.
    pub fn record_active_count(&mut self, active: usize, total: usize) {
        let count = total.max(active).min(MAX_WORKERS);
        if count == 0 {
            return;
        }
        let mut flags = [false; MAX_WORKERS];
        let busy_n = active.min(count);
        for slot in flags.iter_mut().take(busy_n) {
            *slot = true;
        }
        self.record_busy(&flags[..count]);
    }

    /// Writes each tracked worker slot's sliding-window busy percentage (`0..=100`) into `out`
    /// and returns the number of valid slots.
    pub fn write_pct(&self, out: &mut [u8; MAX_WORKERS]) -> u8 {
        let count = usize::from(self.slot_count).min(MAX_WORKERS);
        let denom = u32::from(self.samples);
        if count == 0 || denom == 0 {
            return 0;
        }
        let valid_mask: u8 = if self.samples >= 8 { u8::MAX } else { (1u8 << self.samples) - 1 };
        for i in 0..count {
            let bits = self.history.get(i).copied().unwrap_or(0) & valid_mask;
            let ones = bits.count_ones();
            let pct = ones.saturating_mul(100).saturating_add(denom / 2) / denom;
            if let Some(dst) = out.get_mut(i) {
                *dst = u8::try_from(pct).unwrap_or(100).min(100);
            }
        }
        self.slot_count
    }

    /// Builds a [`CoreUtilization`] populated from this tracker's worker-slot busy percentages.
    pub fn to_utilization(&self) -> CoreUtilization {
        let mut pcts = [0u8; MAX_WORKERS];
        let count = usize::from(self.write_pct(&mut pcts)).min(MAX_WORKERS);
        CoreUtilization::from_worker_busy_pct(&pcts[..count])
    }
}

impl Default for WorkerDutyTracker {
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Semantic heat color token for a core/worker load percentage (`0..=100`):
/// - `< 5%`: `Token::Dim` (idle)
/// - `5–49%`: `Token::Running` (cool sky/teal)
/// - `50–84%`: `Token::Success` (bright emerald)
/// - `85–100%`: `Token::Warning` (warm amber/ember)
pub const fn core_load_heat_token(pct: u8) -> Token {
    if pct < CORE_ACTIVE_THRESHOLD_PCT {
        Token::Dim
    } else if pct < 50 {
        Token::Running
    } else if pct < 85 {
        Token::Success
    } else {
        Token::Warning
    }
}

/// 8-level Unicode (`▁▂▃▄▅▆▇█`) or 5-level ASCII (`._-=#`) bar glyph for a `0..=100` load value.
pub const fn core_load_glyph(pct: u8, unicode: bool) -> char {
    if unicode {
        match pct {
            0..5 => '▁',
            5..20 => '▂',
            20..35 => '▃',
            35..50 => '▄',
            50..62 => '▅',
            62..74 => '▆',
            74..85 => '▇',
            _ => '█',
        }
    } else {
        match pct {
            0..5 => '.',
            5..25 => '_',
            25..50 => '-',
            50..85 => '=',
            _ => '#',
        }
    }
}

/// Computes the cell utilization for a bucket of `cores_per_cell` consecutive cores.
///
/// Uses the bucket average so aggregate brightness stays honest, while nudging a bucket with an
/// active core (`max >= 5%`) to at least `5%` so a single hot core in a 4-core server bucket never
/// disappears into dim idle `▁`.
fn bucket_pct(slice: &[u8]) -> u8 {
    if slice.is_empty() {
        return 0;
    }
    let avg = mean_pct(slice);
    if avg < CORE_ACTIVE_THRESHOLD_PCT
        && slice.iter().any(|&p| p >= CORE_ACTIVE_THRESHOLD_PCT)
    {
        CORE_ACTIVE_THRESHOLD_PCT
    } else {
        avg
    }
}

/// Picks the smallest clean power-of-two bucket size (`1, 2, 4, 8, 16`) such that
/// `ceil(core_count / k) <= max_cells`, falling back to `ceil(core_count / max_cells)` on
/// extremely narrow terminals.
fn choose_cores_per_cell(core_count: usize, max_cells: usize) -> usize {
    if max_cells == 0 || core_count == 0 {
        return 1;
    }
    for k in [1usize, 2, 4, 8, 16] {
        if core_count.div_ceil(k) <= max_cells {
            return k;
        }
    }
    core_count.div_ceil(max_cells).max(1)
}

/// Renders one complete live per-core utilization meter row into `out`, strictly bounded to
/// `budget` (`<= cols - 1`) display columns with balanced SGR escapes and zero allocations.
///
/// Used by both `dashboard.rs` (`blaze check` / `blaze build`) and `test_tui.rs` (`blaze test`).
pub fn write_core_meter(
    util: &CoreUtilization,
    budget: usize,
    wide: bool,
    unicode: bool,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let (samples, source) = util.active_slice();
    if samples.is_empty() || budget < 12 {
        return Ok(());
    }

    let n = samples.len();
    let agg = util.aggregate_pct();
    let active = util.active_count();
    let peak = util.peak_pct();
    let sep = if unicode { " · " } else { " - " };

    let prefix = match (source, budget >= 28) {
        (CoreSampleSource::OsCpu, true) => "cores ",
        (CoreSampleSource::OsCpu, false) => "cpu ",
        (CoreSampleSource::WorkerSlots, true) => "workers ",
        (CoreSampleSource::WorkerSlots, false) => "wrk ",
        (CoreSampleSource::None, _) => return Ok(()),
    };

    let mut agg_buf = LineBuf::<12>::new();
    write!(agg_buf, " {agg}%")?;
    let mut full_tail = LineBuf::<32>::new();
    write!(full_tail, "{sep}{active}/{n} active")?;
    let mut short_tail = LineBuf::<24>::new();
    write!(short_tail, "{sep}{active}/{n}")?;

    let prefix_w = prefix.len(); // ASCII
    let overhead = 1 + prefix_w + 2; // leading space + prefix + '[' + ']'
    let agg_w = agg_buf.as_str().len();
    let full_tail_w = str_cols(full_tail.as_str());
    let short_tail_w = str_cols(short_tail.as_str());

    let min_preferred_cells = if n <= 32 { n } else { 32 };
    let avail_full = budget.saturating_sub(overhead + agg_w + full_tail_w);
    let avail_short = budget.saturating_sub(overhead + agg_w + short_tail_w);
    let avail_agg = budget.saturating_sub(overhead + agg_w);

    let (tail_str, tail_w, avail_cells) = if avail_full >= min_preferred_cells
        || (avail_full >= 8 && avail_short < min_preferred_cells)
    {
        (full_tail.as_str(), full_tail_w, avail_full)
    } else if avail_short >= 8 {
        (short_tail.as_str(), short_tail_w, avail_short)
    } else if avail_agg >= 4 {
        ("", 0, avail_agg)
    } else {
        // Ultra-narrow terminal: emit compact `" cores 74%"` within budget.
        return write_ultra_compact(prefix, agg_buf.as_str(), budget, terminal, out);
    };

    let max_cells = avail_cells.min(MAX_BAR_CELLS).min(n);
    if max_cells == 0 {
        return write_ultra_compact(prefix, agg_buf.as_str(), budget, terminal, out);
    }

    let cores_per_cell = choose_cores_per_cell(n, max_cells);
    let cells = n.div_ceil(cores_per_cell).min(max_cells);

    let mut used = 0usize;
    out.write_char(' ')?;
    used += 1;

    write_styled(out, terminal, Token::Dim, prefix)?;
    used += prefix_w;
    write_styled(out, terminal, Token::Dim, "[")?;
    used += 1;

    // Emit bar cells, coalescing adjacent cells sharing a heat `Token` into one SGR span.
    let mut open_token: Option<Token> = None;
    for cell_idx in 0..cells {
        let start = cell_idx.saturating_mul(cores_per_cell);
        let end = start.saturating_add(cores_per_cell).min(n);
        let pct = bucket_pct(samples.get(start..end).unwrap_or(&[]));
        let token = core_load_heat_token(pct);
        let ch = core_load_glyph(pct, unicode);
        if open_token != Some(token) {
            if open_token.is_some_and(|prev| !terminal.sgr(prev).is_empty()) {
                out.write_str("\x1b[0m")?;
            }
            let code = terminal.sgr(token);
            if !code.is_empty() {
                write!(out, "\x1b[{code}m")?;
            }
            open_token = Some(token);
        }
        out.write_char(ch)?;
        used += 1;
    }
    if open_token.is_some_and(|prev| !terminal.sgr(prev).is_empty()) {
        out.write_str("\x1b[0m")?;
    }

    write_styled(out, terminal, Token::Dim, "]")?;
    used += 1;

    if used + agg_w <= budget {
        write_styled(out, terminal, Token::Number, agg_buf.as_str())?;
        used += agg_w;
    }
    if tail_w > 0 && used + tail_w <= budget {
        write_styled(out, terminal, Token::Dim, tail_str)?;
        used += tail_w;
    }

    // Optional wide-terminal detail chips (`· 2c/cell`, `· workers 82%`, `· peak 98%`) whenever
    // ample horizontal room remains.
    if cores_per_cell > 1 {
        let mut group_chip = LineBuf::<24>::new();
        write!(group_chip, "{sep}{cores_per_cell}c/cell")?;
        let gw = str_cols(group_chip.as_str());
        if used + gw <= budget {
            write_styled(out, terminal, Token::Dim, group_chip.as_str())?;
            used += gw;
        }
    }

    if wide {
        if source == CoreSampleSource::OsCpu
            && let Some(wpct) = util.worker_aggregate_pct()
        {
            let mut w_chip = LineBuf::<24>::new();
            write!(w_chip, "workers {wpct}%")?;
            let sep_w = str_cols(sep);
            let ww = str_cols(w_chip.as_str());
            if used + sep_w + ww <= budget {
                write_styled(out, terminal, Token::Dim, sep)?;
                write_styled(out, terminal, core_load_heat_token(wpct), w_chip.as_str())?;
                used += sep_w + ww;
            }
        }
        let mut peak_chip = LineBuf::<20>::new();
        write!(peak_chip, "peak {peak}%")?;
        let sep_w = str_cols(sep);
        let pw = str_cols(peak_chip.as_str());
        if used + sep_w + pw <= budget {
            write_styled(out, terminal, Token::Dim, sep)?;
            write_styled(out, terminal, core_load_heat_token(peak), peak_chip.as_str())?;
        }
    }

    Ok(())
}

fn write_ultra_compact(
    prefix: &str,
    agg: &str,
    budget: usize,
    terminal: &Terminal,
    out: &mut dyn fmt::Write,
) -> fmt::Result {
    let trimmed = prefix.trim_end();
    let total_w = 1 + trimmed.len() + agg.len();
    if total_w > budget {
        return Ok(());
    }
    out.write_char(' ')?;
    write_styled(out, terminal, Token::Dim, trimmed)?;
    write_styled(out, terminal, Token::Number, agg)
}

fn write_styled(
    out: &mut dyn fmt::Write,
    terminal: &Terminal,
    token: Token,
    text: &str,
) -> fmt::Result {
    if text.is_empty() {
        return Ok(());
    }
    let code = terminal.sgr(token);
    if !code.is_empty() {
        write!(out, "\x1b[{code}m")?;
    }
    out.write_str(text)?;
    if !code.is_empty() {
        out.write_str("\x1b[0m")?;
    }
    Ok(())
}

fn str_cols(text: &str) -> usize {
    text.chars().filter(|c| !c.is_control()).map(|c| blaze_unicode::char_width(c).unwrap_or(0)).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_report::{
        Caps as ReportCaps,
        palette::{Depth, Ground},
    };
    use blaze_sim::{Config, check};

    fn rich_term() -> Terminal {
        Terminal {
            caps: ReportCaps { color: true, links: false, width: Some(140) },
            progress: false,
            tmux: false,
            colors: Depth::True,
            ground: Ground::Dark,
            ..Terminal::PIPE
        }
    }

    fn strip_ansi(raw: &str) -> LineBuf<1024> {
        let mut out = LineBuf::<1024>::new();
        let bytes = raw.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == 0x1b && bytes.get(i + 1) == Some(&b'[') {
                i += 2;
                while i < bytes.len() && !bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
                continue;
            }
            if let Some(ch) = raw[i..].chars().next() {
                out.write_char(ch).expect("plain buffer fits");
                i += ch.len_utf8();
            } else {
                break;
            }
        }
        out
    }

    #[test]
    fn heat_tokens_and_glyphs_match_load_bands() {
        assert_eq!(core_load_heat_token(0), Token::Dim);
        assert_eq!(core_load_heat_token(4), Token::Dim);
        assert_eq!(core_load_glyph(0, true), '▁');
        assert_eq!(core_load_glyph(4, true), '▁');

        assert_eq!(core_load_heat_token(5), Token::Running);
        assert_eq!(core_load_heat_token(49), Token::Running);
        assert_eq!(core_load_glyph(10, true), '▂');
        assert_eq!(core_load_glyph(25, true), '▃');
        assert_eq!(core_load_glyph(45, true), '▄');

        assert_eq!(core_load_heat_token(50), Token::Success);
        assert_eq!(core_load_heat_token(84), Token::Success);
        assert_eq!(core_load_glyph(55, true), '▅');
        assert_eq!(core_load_glyph(68, true), '▆');
        assert_eq!(core_load_glyph(80, true), '▇');

        assert_eq!(core_load_heat_token(85), Token::Warning);
        assert_eq!(core_load_heat_token(100), Token::Warning);
        assert_eq!(core_load_glyph(92, true), '█');

        assert_eq!(core_load_glyph(0, false), '.');
        assert_eq!(core_load_glyph(15, false), '_');
        assert_eq!(core_load_glyph(40, false), '-');
        assert_eq!(core_load_glyph(70, false), '=');
        assert_eq!(core_load_glyph(95, false), '#');
    }

    #[test]
    fn apple_silicon_18_core_strip_matches_expected_layout_and_colors() {
        // 18 cores spanning idle, cool sky, emerald, and warm amber bands.
        let loads: [u8; 18] = [96, 92, 80, 90, 68, 95, 78, 88, 91, 56, 82, 94, 89, 2, 12, 1, 90, 70];
        let util = CoreUtilization::from_os_pct(&loads);
        assert_eq!(util.active_count(), 16);
        assert_eq!(util.peak_pct(), 96);

        let term = rich_term();
        let mut raw = LineBuf::<1024>::new();
        write_core_meter(&util, 79, false, true, &term, &mut raw).expect("fits");
        let raw_s = raw.as_str();
        // All four heat color tokens must appear in the truecolor output.
        assert!(raw_s.contains(term.sgr(Token::Dim)), "missing Dim heat SGR");
        assert!(raw_s.contains(term.sgr(Token::Running)), "missing Running heat SGR");
        assert!(raw_s.contains(term.sgr(Token::Success)), "missing Success heat SGR");
        assert!(raw_s.contains(term.sgr(Token::Warning)), "missing Warning heat SGR");

        let plain = strip_ansi(raw_s);
        let p = plain.as_str();
        assert_eq!(p, " cores [██▇█▆█▇██▅▇██▁▂▁█▆] 71% · 16/18 active");
        assert!(blaze_unicode::str_width(p) < 80);
    }

    #[test]
    fn core_counts_1_8_18_64_128_fit_all_widths_60_80_100_140() {
        let term = rich_term();
        let counts: [usize; 5] = [1, 8, 18, 64, 128];
        let widths: [u16; 4] = [60, 80, 100, 140];

        for count in counts {
            let mut samples = [0u8; MAX_CORES];
            for (i, slot) in samples.iter_mut().take(count).enumerate() {
                *slot = u8::try_from((i * 19 + 13) % 101).unwrap_or(50);
            }
            let util = CoreUtilization::from_os_pct(&samples[..count]);

            for cols in widths {
                let budget = usize::from(cols).saturating_sub(1);
                let wide = cols >= 110;
                for unicode in [true, false] {
                    let mut raw = LineBuf::<2048>::new();
                    write_core_meter(&util, budget, wide, unicode, &term, &mut raw).expect("fits");
                    let plain = strip_ansi(raw.as_str());
                    let s = plain.as_str();
                    let w = blaze_unicode::str_width(s);
                    assert!(
                        w <= budget,
                        "count={count} cols={cols} unicode={unicode} overflowed budget {budget} with {w}: {s:?}"
                    );
                    assert!(s.contains('['), "missing bar bracket for count={count} cols={cols}: {s:?}");
                    assert!(s.contains(']'), "missing closing bracket for count={count} cols={cols}: {s:?}");
                    assert!(s.contains('%'), "missing aggregate pct for count={count} cols={cols}: {s:?}");
                    if !unicode {
                        assert!(s.is_ascii(), "ASCII mode emitted non-ASCII: {s:?}");
                    }
                    // On 128 cores, bar must always compact cleanly to <= 64 cells.
                    let lb = s.find('[').expect("lb");
                    let rb = s.find(']').expect("rb");
                    let bar_cells = s[lb + 1..rb].chars().count();
                    assert!(bar_cells > 0 && bar_cells <= MAX_BAR_CELLS, "bar_cells={bar_cells} for count={count}");
                    if count <= 32 {
                        assert_eq!(bar_cells, count, "expected 1 cell per core for {count} cores at {cols} cols: {s:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn worker_duty_tracker_computes_sliding_window_and_falls_back_cleanly() {
        let mut tracker = WorkerDutyTracker::new();
        // 4 workers: slot 0 always busy, slot 1 half busy, slot 2 quarter busy, slot 3 idle.
        for tick in 0..8u8 {
            tracker.record_busy(&[true, tick % 2 == 0, tick % 4 == 0, false]);
        }
        let util = tracker.to_utilization();
        assert_eq!(util.source, CoreSampleSource::WorkerSlots);
        assert_eq!(util.worker_slot_count, 4);
        assert_eq!(&util.worker_busy_pct[..4], &[100, 50, 25, 0]);
        assert_eq!(util.aggregate_pct(), 44);
        assert_eq!(util.active_count(), 3);

        let mut raw = LineBuf::<512>::new();
        write_core_meter(&util, 79, false, true, &Terminal::PIPE, &mut raw).expect("fits");
        assert_eq!(raw.as_str(), " workers [█▅▃▁] 44% · 3/4 active");
    }

    #[test]
    fn blaze_sim_core_meter_never_overflows_any_width_or_core_count() {
        let term = rich_term();
        check(Config::cases(160), |tape| {
            let count = usize::try_from(tape.int_in(1..=128, "cores")).unwrap_or(18);
            let cols = u16::try_from(tape.int_in(12..=200, "cols")).unwrap_or(80);
            let unicode = tape.bool("unicode");
            let use_os = tape.bool("use_os");
            let has_workers = tape.bool("has_workers");

            let mut util = CoreUtilization::EMPTY;
            let mut loads = [0u8; MAX_CORES];
            for slot in loads.iter_mut().take(count) {
                *slot = u8::try_from(tape.below(101, "pct")).unwrap_or(0);
            }
            if use_os {
                util.set_os_pct(&loads[..count]);
            }
            if has_workers || !use_os {
                let wcount = count.min(MAX_WORKERS);
                util.set_worker_busy_pct(&loads[..wcount]);
            }

            let budget = usize::from(cols).saturating_sub(1);
            let mut raw = LineBuf::<2048>::new();
            write_core_meter(&util, budget, cols >= 110, unicode, &term, &mut raw).expect("fits");
            let plain = strip_ansi(raw.as_str());
            let w = blaze_unicode::str_width(plain.as_str());
            assert!(
                w <= budget,
                "sim overflow: count={count} cols={cols} unicode={unicode} w={w} > budget={budget}: {:?}",
                plain.as_str()
            );
            if !unicode {
                assert!(plain.as_str().is_ascii(), "sim ASCII mode emitted non-ASCII: {:?}", plain.as_str());
            }
        });
    }
}
