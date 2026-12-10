//! Built-in live JIT telemetry (`#![no_std]`-clean, sans-IO core, zero overhead when disabled).
//!
//! When `BLAZE_JIT_TRACE=1` or [`enable_trace`] is active, records per-function tiering, compile
//! time, execution time, call count, stack frame bytes, `CodeRecord` cache hit/miss status, and
//! cache-bust reason into a bounded [`JitTelemetryLog`].
//!
//! [`JitTelemetryReport::analyze`] produces a deterministic analytical summary covering:
//! - Interpreted vs Tier-1 vs Tier-2 function counts, calls, compile time, and exec time,
//! - Cold-compile waste detection (`compile_ns > 10 * exec_ns` or `call_count == 1 && compile_ns > 1ms`)
//!   with a `🚨` alert whenever `>50%` of total JIT compile time was wasted on cold/1-shot code,
//! - `CodeRecord` cache hit rate and grouped breakdown by [`BustReason`],
//! - Top-10 largest stack frames, flagging any frame `>= 64 KiB` as a stack-overflow risk,
//! - Deterministic compact `blaze-tab` ([`JitTelemetryReport::render_blaze_tab`]) and JSON
//!   ([`JitTelemetryReport::render_json`]) output consumed by `blaze prof --jit`.

use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, Ordering};

use crate::symbolize::{InlineText, SYMBOL_TEXT_CAP};

/// Default per-log record capacity.
pub const DEFAULT_TELEMETRY_CAP: usize = 512;

/// Number of largest stack frames retained in [`JitTelemetryReport::top_frames`].
pub const TOP_FRAMES_CAP: usize = 10;

/// Number of largest cold-compile waste offenders retained in [`JitTelemetryReport::top_cold_waste`].
pub const TOP_COLD_WASTE_CAP: usize = 10;

/// Stack frame threshold (`64 KiB`) above which a function is flagged as a stack-overflow risk.
pub const STACK_RISK_THRESHOLD_BYTES: u32 = 64 * 1024;

/// Single-shot compile time threshold (`1 ms` in nanoseconds) for cold-compile waste detection.
pub const ONE_SHOT_WASTE_NS: u64 = 1_000_000;

/// Execution tier recorded for a JIT function event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum JitTier {
    Interp = 0,
    Tier1 = 1,
    Tier2 = 2,
}

impl JitTier {
    /// Canonical lowercase tier identifier for `blaze-tab` and JSON outputs.
    pub const fn name(self) -> &'static str {
        match self {
            JitTier::Interp => "interp",
            JitTier::Tier1 => "tier1",
            JitTier::Tier2 => "tier2",
        }
    }

    /// Parses a tier name produced by [`JitTier::name`].
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "interp" | "Interp" => Some(JitTier::Interp),
            "tier1" | "Tier1" => Some(JitTier::Tier1),
            "tier2" | "Tier2" => Some(JitTier::Tier2),
            _ => None,
        }
    }

    /// Array index in `JitTelemetryReport::tiers`.
    pub const fn index(self) -> usize {
        match self {
            JitTier::Interp => 0,
            JitTier::Tier1 => 1,
            JitTier::Tier2 => 2,
        }
    }

    /// All tiers in canonical order.
    pub const ALL: [JitTier; 3] = [JitTier::Interp, JitTier::Tier1, JitTier::Tier2];
}

/// Reason a `CodeRecord` cache miss / recompilation occurred.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum BustReason {
    Cold = 0,
    SourceChanged = 1,
    TargetChanged = 2,
    AbiChanged = 3,
    PgoTierUp = 4,
}

impl BustReason {
    /// Canonical identifier for `blaze-tab` and JSON outputs.
    pub const fn name(self) -> &'static str {
        match self {
            BustReason::Cold => "cold",
            BustReason::SourceChanged => "source_changed",
            BustReason::TargetChanged => "target_changed",
            BustReason::AbiChanged => "abi_changed",
            BustReason::PgoTierUp => "pgo_tier_up",
        }
    }

    /// Parses a bust-reason identifier produced by [`BustReason::name`].
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "cold" | "Cold" => Some(BustReason::Cold),
            "source_changed" | "SourceChanged" => Some(BustReason::SourceChanged),
            "target_changed" | "TargetChanged" => Some(BustReason::TargetChanged),
            "abi_changed" | "AbiChanged" => Some(BustReason::AbiChanged),
            "pgo_tier_up" | "PgoTierUp" => Some(BustReason::PgoTierUp),
            _ => None,
        }
    }

    /// All bust reasons in canonical order.
    pub const ALL: [BustReason; 5] = [
        BustReason::Cold,
        BustReason::SourceChanged,
        BustReason::TargetChanged,
        BustReason::AbiChanged,
        BustReason::PgoTierUp,
    ];
}

/// Per-function telemetry record captured during a JIT run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JitFnRecord {
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
    pub tier: JitTier,
    pub compile_ns: u64,
    pub exec_ns: u64,
    pub call_count: u64,
    pub frame_bytes: u32,
    pub code_record_hit: bool,
    pub bust_reason: BustReason,
}

impl JitFnRecord {
    /// Empty sentinel record for fixed-array initialization.
    pub const EMPTY: Self = Self {
        symbol: InlineText::EMPTY,
        tier: JitTier::Interp,
        compile_ns: 0,
        exec_ns: 0,
        call_count: 0,
        frame_bytes: 0,
        code_record_hit: false,
        bust_reason: BustReason::Cold,
    };

    /// Constructs a telemetry record from a symbol string slice.
    pub fn new(
        symbol: &str,
        tier: JitTier,
        compile_ns: u64,
        exec_ns: u64,
        call_count: u64,
        frame_bytes: u32,
        code_record_hit: bool,
        bust_reason: BustReason,
    ) -> Self {
        Self {
            symbol: InlineText::from_str(symbol),
            tier,
            compile_ns,
            exec_ns,
            call_count,
            frame_bytes,
            code_record_hit,
            bust_reason,
        }
    }

    /// Returns true when JIT compile time for this function represents cold-compile waste:
    /// `compile_ns > 10 * exec_ns` OR (`call_count == 1 && compile_ns > 1_000_000`).
    pub const fn is_cold_compile_waste(&self) -> bool {
        if self.compile_ns == 0 {
            return false;
        }
        self.compile_ns > self.exec_ns.saturating_mul(10)
            || (self.call_count == 1 && self.compile_ns > ONE_SHOT_WASTE_NS)
    }
}

/// Pure `#![no_std]` bounded sans-IO log of per-function JIT telemetry records.
pub struct JitTelemetryLog<const N: usize = DEFAULT_TELEMETRY_CAP> {
    records: [JitFnRecord; N],
    len: usize,
    dropped: u64,
}

impl<const N: usize> JitTelemetryLog<N> {
    /// Creates an empty bounded telemetry log.
    pub const fn new() -> Self {
        Self {
            records: [JitFnRecord::EMPTY; N],
            len: 0,
            dropped: 0,
        }
    }

    /// Appends `rec` into the log; returns `false` and increments `dropped` if full.
    pub fn record(&mut self, rec: JitFnRecord) -> bool {
        if self.len >= N {
            self.dropped = self.dropped.saturating_add(1);
            return false;
        }
        self.records[self.len] = rec;
        self.len += 1;
        true
    }

    /// Slice of recorded entries.
    pub fn records(&self) -> &[JitFnRecord] {
        &self.records[..self.len]
    }

    /// Number of recorded entries.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns true when no records have been logged.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of records dropped because capacity `N` was exceeded.
    pub const fn dropped(&self) -> u64 {
        self.dropped
    }

    /// Resets the log to empty.
    pub fn clear(&mut self) {
        self.len = 0;
        self.dropped = 0;
    }

    /// Encodes all records into a compact deterministic tab-separated stream that can be
    /// persisted to `$HOME/.blaze/profiles/jit-latest.tab` and parsed back by `blaze prof --jit`.
    pub fn encode_tab_lines(&self, out: &mut impl Write) -> fmt::Result {
        writeln!(
            out,
            "@jit_trace\tsymbol\ttier\tcompile_ns\texec_ns\tcall_count\tframe_bytes\thit\tbust_reason"
        )?;
        for rec in self.records() {
            out.write_str("fn\t")?;
            write_sanitized_tab_field(rec.symbol.as_str(), out)?;
            writeln!(
                out,
                "\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                rec.tier.name(),
                rec.compile_ns,
                rec.exec_ns,
                rec.call_count,
                rec.frame_bytes,
                if rec.code_record_hit { 1 } else { 0 },
                rec.bust_reason.name(),
            )?;
        }
        Ok(())
    }

    /// Decodes a persisted tab-separated trace produced by [`JitTelemetryLog::encode_tab_lines`].
    /// Malformed or comment lines are skipped without failing healthy sibling records.
    pub fn decode_tab_lines(text: &str) -> Self {
        let mut log = Self::new();
        for raw_line in text.lines() {
            if let Some(rec) = parse_tab_record_line(raw_line) {
                let _ = log.record(rec);
            }
        }
        log
    }
}

impl<const N: usize> Default for JitTelemetryLog<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// Aggregated statistics for one [`JitTier`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct TierSummary {
    pub fn_count: u64,
    pub call_count: u64,
    pub compile_ns: u64,
    pub exec_ns: u64,
}

/// Grouped `CodeRecord` cache-miss counts by [`BustReason`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct BustBreakdown {
    pub cold: u64,
    pub source_changed: u64,
    pub target_changed: u64,
    pub abi_changed: u64,
    pub pgo_tier_up: u64,
}

impl BustBreakdown {
    /// Increments the counter for `reason`.
    pub fn increment(&mut self, reason: BustReason) {
        match reason {
            BustReason::Cold => self.cold = self.cold.saturating_add(1),
            BustReason::SourceChanged => {
                self.source_changed = self.source_changed.saturating_add(1);
            }
            BustReason::TargetChanged => {
                self.target_changed = self.target_changed.saturating_add(1);
            }
            BustReason::AbiChanged => self.abi_changed = self.abi_changed.saturating_add(1),
            BustReason::PgoTierUp => self.pgo_tier_up = self.pgo_tier_up.saturating_add(1),
        }
    }

    /// Count for a specific [`BustReason`].
    pub const fn count(&self, reason: BustReason) -> u64 {
        match reason {
            BustReason::Cold => self.cold,
            BustReason::SourceChanged => self.source_changed,
            BustReason::TargetChanged => self.target_changed,
            BustReason::AbiChanged => self.abi_changed,
            BustReason::PgoTierUp => self.pgo_tier_up,
        }
    }

    /// Total cache misses across all bust reasons.
    pub const fn total(&self) -> u64 {
        self.cold
            .saturating_add(self.source_changed)
            .saturating_add(self.target_changed)
            .saturating_add(self.abi_changed)
            .saturating_add(self.pgo_tier_up)
    }
}

/// One ranked cold-compile waste offender.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ColdWasteItem {
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
    pub tier: JitTier,
    pub call_count: u64,
    pub compile_ns: u64,
    pub exec_ns: u64,
}

impl ColdWasteItem {
    const EMPTY: Self = Self {
        symbol: InlineText::EMPTY,
        tier: JitTier::Tier1,
        call_count: 0,
        compile_ns: 0,
        exec_ns: 0,
    };
}

/// One ranked entry in the top-10 largest stack frames table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StackFrameRank {
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
    pub tier: JitTier,
    pub frame_bytes: u32,
    pub overflow_risk: bool,
}

impl StackFrameRank {
    const EMPTY: Self = Self {
        symbol: InlineText::EMPTY,
        tier: JitTier::Tier1,
        frame_bytes: 0,
        overflow_risk: false,
    };
}

/// Complete analytical summary produced by [`JitTelemetryReport::analyze`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JitTelemetryReport {
    pub total_functions: u64,
    pub dropped_records: u64,
    pub tiers: [TierSummary; 3],
    pub total_compile_ns: u64,
    pub total_exec_ns: u64,
    pub cold_waste_count: u64,
    pub cold_waste_compile_ns: u64,
    pub cold_waste_pct: u8,
    /// Cold-compile waste share in basis points (`0..=10_000`, e.g. `8035` means `80.35%`).
    pub cold_waste_bps: u32,
    pub cold_waste_alert: bool,
    pub top_cold_waste: [ColdWasteItem; TOP_COLD_WASTE_CAP],
    pub top_cold_waste_len: usize,
    pub cache_hits: u64,
    pub cache_misses: u64,
    /// Cache hit rate in basis points (`0..=10_000`, where `7500` means `75.00%`).
    pub cache_hit_rate_bps: u32,
    pub bust_breakdown: BustBreakdown,
    pub top_frames: [StackFrameRank; TOP_FRAMES_CAP],
    pub top_frames_len: usize,
    pub risky_frame_count: u64,
}

/// Incremental sans-IO streaming accumulator for [`JitTelemetryReport`] (`O(1)` stack footprint,
/// handles arbitrarily many records without fixed log capacity limits).
pub struct JitTelemetryAccumulator {
    total_functions: u64,
    dropped_records: u64,
    tiers: [TierSummary; 3],
    total_compile_ns: u64,
    total_exec_ns: u64,
    cold_waste_count: u64,
    cold_waste_compile_ns: u64,
    top_cold_waste: [ColdWasteItem; TOP_COLD_WASTE_CAP],
    top_cold_waste_len: usize,
    cache_hits: u64,
    cache_misses: u64,
    bust_breakdown: BustBreakdown,
    top_frames: [StackFrameRank; TOP_FRAMES_CAP],
    top_frames_len: usize,
    risky_frame_count: u64,
}

impl JitTelemetryAccumulator {
    /// Creates an empty streaming accumulator.
    pub const fn new(dropped_records: u64) -> Self {
        Self {
            total_functions: 0,
            dropped_records,
            tiers: [
                TierSummary { fn_count: 0, call_count: 0, compile_ns: 0, exec_ns: 0 },
                TierSummary { fn_count: 0, call_count: 0, compile_ns: 0, exec_ns: 0 },
                TierSummary { fn_count: 0, call_count: 0, compile_ns: 0, exec_ns: 0 },
            ],
            total_compile_ns: 0,
            total_exec_ns: 0,
            cold_waste_count: 0,
            cold_waste_compile_ns: 0,
            top_cold_waste: [ColdWasteItem::EMPTY; TOP_COLD_WASTE_CAP],
            top_cold_waste_len: 0,
            cache_hits: 0,
            cache_misses: 0,
            bust_breakdown: BustBreakdown {
                cold: 0,
                source_changed: 0,
                target_changed: 0,
                abi_changed: 0,
                pgo_tier_up: 0,
            },
            top_frames: [StackFrameRank::EMPTY; TOP_FRAMES_CAP],
            top_frames_len: 0,
            risky_frame_count: 0,
        }
    }

    /// Incorporates one [`JitFnRecord`] into the running summary.
    pub fn push(&mut self, rec: &JitFnRecord) {
        self.total_functions = self.total_functions.saturating_add(1);
        let t = &mut self.tiers[rec.tier.index()];
        t.fn_count = t.fn_count.saturating_add(1);
        t.call_count = t.call_count.saturating_add(rec.call_count);
        t.compile_ns = t.compile_ns.saturating_add(rec.compile_ns);
        t.exec_ns = t.exec_ns.saturating_add(rec.exec_ns);

        self.total_compile_ns = self.total_compile_ns.saturating_add(rec.compile_ns);
        self.total_exec_ns = self.total_exec_ns.saturating_add(rec.exec_ns);

        if rec.code_record_hit {
            self.cache_hits = self.cache_hits.saturating_add(1);
        } else {
            self.cache_misses = self.cache_misses.saturating_add(1);
            self.bust_breakdown.increment(rec.bust_reason);
        }

        if rec.is_cold_compile_waste() {
            self.cold_waste_count = self.cold_waste_count.saturating_add(1);
            self.cold_waste_compile_ns = self.cold_waste_compile_ns.saturating_add(rec.compile_ns);
            insert_top_cold_waste(
                &mut self.top_cold_waste,
                &mut self.top_cold_waste_len,
                ColdWasteItem {
                    symbol: rec.symbol,
                    tier: rec.tier,
                    call_count: rec.call_count,
                    compile_ns: rec.compile_ns,
                    exec_ns: rec.exec_ns,
                },
            );
        }

        let overflow_risk = rec.frame_bytes >= STACK_RISK_THRESHOLD_BYTES;
        if overflow_risk {
            self.risky_frame_count = self.risky_frame_count.saturating_add(1);
        }
        if rec.frame_bytes > 0 {
            insert_top_frame(
                &mut self.top_frames,
                &mut self.top_frames_len,
                StackFrameRank {
                    symbol: rec.symbol,
                    tier: rec.tier,
                    frame_bytes: rec.frame_bytes,
                    overflow_risk,
                },
            );
        }
    }

    /// Finalizes the accumulated statistics into a [`JitTelemetryReport`].
    pub fn finish(self) -> JitTelemetryReport {
        let (cold_waste_pct, cold_waste_bps, cold_waste_alert) = if self.total_compile_ns == 0 {
            (0u8, 0u32, false)
        } else {
            let pct_raw =
                (u128::from(self.cold_waste_compile_ns) * 100) / u128::from(self.total_compile_ns);
            let pct = u8::try_from(pct_raw).unwrap_or(100);
            let bps_raw =
                (u128::from(self.cold_waste_compile_ns) * 10_000) / u128::from(self.total_compile_ns);
            let alert =
                u128::from(self.cold_waste_compile_ns) * 2 > u128::from(self.total_compile_ns);
            let mut bps = u32::try_from(bps_raw).unwrap_or(10_000);
            if alert && bps <= 5_000 {
                bps = 5_001;
            }
            (pct, bps, alert)
        };

        let total_lookups = self.cache_hits.saturating_add(self.cache_misses);
        let cache_hit_rate_bps = if total_lookups == 0 {
            0u32
        } else {
            let bps_raw = (u128::from(self.cache_hits) * 10_000) / u128::from(total_lookups);
            u32::try_from(bps_raw).unwrap_or(10_000)
        };

        JitTelemetryReport {
            total_functions: self.total_functions,
            dropped_records: self.dropped_records,
            tiers: self.tiers,
            total_compile_ns: self.total_compile_ns,
            total_exec_ns: self.total_exec_ns,
            cold_waste_count: self.cold_waste_count,
            cold_waste_compile_ns: self.cold_waste_compile_ns,
            cold_waste_pct,
            cold_waste_bps,
            cold_waste_alert,
            top_cold_waste: self.top_cold_waste,
            top_cold_waste_len: self.top_cold_waste_len,
            cache_hits: self.cache_hits,
            cache_misses: self.cache_misses,
            cache_hit_rate_bps,
            bust_breakdown: self.bust_breakdown,
            top_frames: self.top_frames,
            top_frames_len: self.top_frames_len,
            risky_frame_count: self.risky_frame_count,
        }
    }
}

/// Parses one persisted tab-separated trace line into a [`JitFnRecord`].
/// Accepts prefixed `fn\t...` lines (lossless for symbols starting with `@` or `#`) and rejects
/// lines with extra trailing columns.
fn parse_tab_record_line(raw_line: &str) -> Option<JitFnRecord> {
    let line = raw_line.trim_end_matches('\r');
    if line.is_empty() || line.starts_with('@') || line.starts_with('#') {
        return None;
    }
    let mut cols = line.split('\t');
    let first = cols.next()?;
    let symbol = if first == "fn" { cols.next()? } else { first };
    let tier_str = cols.next()?;
    let compile_str = cols.next()?;
    let exec_str = cols.next()?;
    let calls_str = cols.next()?;
    let frame_str = cols.next()?;
    let hit_str = cols.next()?;
    let bust_str = cols.next()?;
    if cols.next().is_some() {
        return None;
    }

    let tier = JitTier::from_name(tier_str)?;
    let compile_ns = compile_str.parse::<u64>().ok()?;
    let exec_ns = exec_str.parse::<u64>().ok()?;
    let call_count = calls_str.parse::<u64>().ok()?;
    let frame_bytes = frame_str.parse::<u32>().ok()?;
    let code_record_hit = match hit_str {
        "1" | "true" => true,
        "0" | "false" => false,
        _ => return None,
    };
    let bust_reason = BustReason::from_name(bust_str)?;
    Some(JitFnRecord::new(
        symbol,
        tier,
        compile_ns,
        exec_ns,
        call_count,
        frame_bytes,
        code_record_hit,
        bust_reason,
    ))
}

impl JitTelemetryReport {
    /// Analyzes a [`JitTelemetryLog`] into a deterministic [`JitTelemetryReport`].
    pub fn analyze<const N: usize>(log: &JitTelemetryLog<N>) -> Self {
        Self::analyze_slice(log.records(), log.dropped())
    }

    /// Analyzes a raw slice of [`JitFnRecord`]s into a deterministic [`JitTelemetryReport`].
    pub fn analyze_slice(records: &[JitFnRecord], dropped_records: u64) -> Self {
        let mut acc = JitTelemetryAccumulator::new(dropped_records);
        for rec in records {
            acc.push(rec);
        }
        acc.finish()
    }

    /// Streams and analyzes a persisted tab-separated JIT trace directly without materializing a
    /// fixed-capacity log on the stack.
    pub fn analyze_tab_lines(text: &str) -> Self {
        let mut acc = JitTelemetryAccumulator::new(0);
        for raw_line in text.lines() {
            if let Some(rec) = parse_tab_record_line(raw_line) {
                acc.push(&rec);
            }
        }
        acc.finish()
    }

    /// Returns tier summary for `tier`.
    pub const fn tier(&self, tier: JitTier) -> &TierSummary {
        &self.tiers[tier.index()]
    }

    /// Active slice of ranked cold-compile waste offenders.
    pub fn cold_waste_items(&self) -> &[ColdWasteItem] {
        &self.top_cold_waste[..self.top_cold_waste_len]
    }

    /// Active slice of top-10 largest stack frames.
    pub fn top_stack_frames(&self) -> &[StackFrameRank] {
        &self.top_frames[..self.top_frames_len]
    }

    /// Renders a compact, deterministic `blaze-tab` report into `out`.
    pub fn render_blaze_tab(&self, out: &mut impl Write) -> fmt::Result {
        if self.cold_waste_alert {
            write!(out, "\u{1f6a8} COLD_COMPILE_WASTE: ")?;
            write_ns_as_ms(self.cold_waste_compile_ns, out)?;
            write!(out, " ms (")?;
            write_bps_as_pct(self.cold_waste_bps, out)?;
            write!(out, "% of ")?;
            write_ns_as_ms(self.total_compile_ns, out)?;
            writeln!(
                out,
                " ms total JIT compile time) spent compiling {} cold/1-shot functions",
                self.cold_waste_count
            )?;
        }

        writeln!(
            out,
            "@summary\tfns\tdropped\tcompile_ms\texec_ms\tcache_hits\tcache_misses\thit_rate_pct\tcold_waste_fns\tcold_waste_ms\tcold_waste_pct\tcold_waste_alert\trisky_frames"
        )?;
        write!(out, "{}\t{}\t", self.total_functions, self.dropped_records)?;
        write_ns_as_ms(self.total_compile_ns, out)?;
        out.write_str("\t")?;
        write_ns_as_ms(self.total_exec_ns, out)?;
        write!(out, "\t{}\t{}\t", self.cache_hits, self.cache_misses)?;
        write_bps_as_pct(self.cache_hit_rate_bps, out)?;
        write!(out, "\t{}\t", self.cold_waste_count)?;
        write_ns_as_ms(self.cold_waste_compile_ns, out)?;
        writeln!(
            out,
            "\t{}\t{}\t{}",
            self.cold_waste_pct,
            if self.cold_waste_alert { "true" } else { "false" },
            self.risky_frame_count,
        )?;

        writeln!(out, "@tiers\ttier\tfns\tcalls\tcompile_ms\texec_ms")?;
        for tier in JitTier::ALL {
            let s = self.tier(tier);
            write!(out, "{}\t{}\t{}\t", tier.name(), s.fn_count, s.call_count)?;
            write_ns_as_ms(s.compile_ns, out)?;
            out.write_str("\t")?;
            write_ns_as_ms(s.exec_ns, out)?;
            out.write_str("\n")?;
        }

        writeln!(out, "@cache_busts\treason\tcount")?;
        for reason in BustReason::ALL {
            writeln!(out, "{}\t{}", reason.name(), self.bust_breakdown.count(reason))?;
        }

        writeln!(out, "@cold_waste\tsymbol\ttier\tcalls\tcompile_ms\texec_ms")?;
        for item in self.cold_waste_items() {
            write_sanitized_tab_field(item.symbol.as_str(), out)?;
            write!(out, "\t{}\t{}\t", item.tier.name(), item.call_count)?;
            write_ns_as_ms(item.compile_ns, out)?;
            out.write_str("\t")?;
            write_ns_as_ms(item.exec_ns, out)?;
            out.write_str("\n")?;
        }

        writeln!(out, "@top_frames\trank\tsymbol\ttier\tframe_bytes\tframe_kib\trisk")?;
        for (idx, frame) in self.top_stack_frames().iter().enumerate() {
            write!(out, "{}\t", idx + 1)?;
            write_sanitized_tab_field(frame.symbol.as_str(), out)?;
            write!(out, "\t{}\t{}\t", frame.tier.name(), frame.frame_bytes)?;
            write_bytes_as_kib(u64::from(frame.frame_bytes), out)?;
            writeln!(
                out,
                "\t{}",
                if frame.overflow_risk { "overflow_risk" } else { "ok" }
            )?;
        }

        Ok(())
    }

    /// Renders a deterministic, strictly escaped JSON representation into `out`.
    pub fn render_json(&self, out: &mut impl Write) -> fmt::Result {
        out.write_str("{\"summary\":{")?;
        write!(
            out,
            "\"total_functions\":{},\"dropped_records\":{},\"total_compile_ns\":{},\"total_exec_ns\":{},\"cold_waste_count\":{},\"cold_waste_compile_ns\":{},\"cold_waste_pct\":{},\"cold_waste_alert\":{},\"risky_frame_count\":{}",
            self.total_functions,
            self.dropped_records,
            self.total_compile_ns,
            self.total_exec_ns,
            self.cold_waste_count,
            self.cold_waste_compile_ns,
            self.cold_waste_pct,
            if self.cold_waste_alert { "true" } else { "false" },
            self.risky_frame_count,
        )?;
        out.write_str("},\"alert\":")?;
        if self.cold_waste_alert {
            out.write_str("\"\u{1f6a8} >50% of JIT compile time (")?;
            write_bps_as_pct(self.cold_waste_bps, out)?;
            write!(
                out,
                "%) spent compiling {} cold/1-shot functions\"",
                self.cold_waste_count
            )?;
        } else {
            out.write_str("null")?;
        }

        out.write_str(",\"tiers\":[")?;
        for (i, tier) in JitTier::ALL.iter().enumerate() {
            if i > 0 {
                out.write_str(",")?;
            }
            let s = self.tier(*tier);
            write!(
                out,
                "{{\"tier\":\"{}\",\"fn_count\":{},\"call_count\":{},\"compile_ns\":{},\"exec_ns\":{}}}",
                tier.name(),
                s.fn_count,
                s.call_count,
                s.compile_ns,
                s.exec_ns,
            )?;
        }

        out.write_str("],\"cache\":{")?;
        write!(
            out,
            "\"hits\":{},\"misses\":{},\"hit_rate_bps\":{},\"bust_reasons\":{{",
            self.cache_hits, self.cache_misses, self.cache_hit_rate_bps,
        )?;
        for (i, reason) in BustReason::ALL.iter().enumerate() {
            if i > 0 {
                out.write_str(",")?;
            }
            write!(
                out,
                "\"{}\":{}",
                reason.name(),
                self.bust_breakdown.count(*reason)
            )?;
        }

        out.write_str("}},\"cold_waste\":[")?;
        for (i, item) in self.cold_waste_items().iter().enumerate() {
            if i > 0 {
                out.write_str(",")?;
            }
            out.write_str("{\"symbol\":")?;
            write_json_string(item.symbol.as_str(), out)?;
            write!(
                out,
                ",\"tier\":\"{}\",\"call_count\":{},\"compile_ns\":{},\"exec_ns\":{}}}",
                item.tier.name(),
                item.call_count,
                item.compile_ns,
                item.exec_ns,
            )?;
        }

        out.write_str("],\"top_frames\":[")?;
        for (i, frame) in self.top_stack_frames().iter().enumerate() {
            if i > 0 {
                out.write_str(",")?;
            }
            out.write_str("{\"symbol\":")?;
            write_json_string(frame.symbol.as_str(), out)?;
            write!(
                out,
                ",\"tier\":\"{}\",\"frame_bytes\":{},\"overflow_risk\":{}}}",
                frame.tier.name(),
                frame.frame_bytes,
                if frame.overflow_risk { "true" } else { "false" },
            )?;
        }
        out.write_str("]}\n")
    }
}

fn insert_top_cold_waste(
    top: &mut [ColdWasteItem; TOP_COLD_WASTE_CAP],
    len: &mut usize,
    item: ColdWasteItem,
) {
    let mut pos = *len;
    while pos > 0 {
        let prev = &top[pos - 1];
        let higher = item.compile_ns > prev.compile_ns
            || (item.compile_ns == prev.compile_ns
                && item.symbol.as_str() < prev.symbol.as_str());
        if !higher {
            break;
        }
        if pos < TOP_COLD_WASTE_CAP {
            top[pos] = top[pos - 1];
        }
        pos -= 1;
    }
    if pos < TOP_COLD_WASTE_CAP {
        top[pos] = item;
        if *len < TOP_COLD_WASTE_CAP {
            *len += 1;
        }
    }
}

fn insert_top_frame(
    top: &mut [StackFrameRank; TOP_FRAMES_CAP],
    len: &mut usize,
    item: StackFrameRank,
) {
    let mut pos = *len;
    while pos > 0 {
        let prev = &top[pos - 1];
        let higher = item.frame_bytes > prev.frame_bytes
            || (item.frame_bytes == prev.frame_bytes
                && item.symbol.as_str() < prev.symbol.as_str());
        if !higher {
            break;
        }
        if pos < TOP_FRAMES_CAP {
            top[pos] = top[pos - 1];
        }
        pos -= 1;
    }
    if pos < TOP_FRAMES_CAP {
        top[pos] = item;
        if *len < TOP_FRAMES_CAP {
            *len += 1;
        }
    }
}

fn write_ns_as_ms(ns: u64, out: &mut impl Write) -> fmt::Result {
    let whole = ns / 1_000_000;
    let hundredths = (ns % 1_000_000) / 10_000;
    write!(out, "{whole}.{hundredths:02}")
}

fn write_bps_as_pct(bps: u32, out: &mut impl Write) -> fmt::Result {
    write!(out, "{}.{:02}", bps / 100, bps % 100)
}

fn write_bytes_as_kib(bytes: u64, out: &mut impl Write) -> fmt::Result {
    let tenths = bytes.saturating_mul(10).saturating_add(512) / 1024;
    write!(out, "{}.{}", tenths / 10, tenths % 10)
}

fn write_sanitized_tab_field(text: &str, out: &mut impl Write) -> fmt::Result {
    if text.is_empty() {
        return out.write_str("<unnamed>");
    }
    for ch in text.chars() {
        match ch {
            '\t' | '\n' | '\r' | '\0' => out.write_char('_')?,
            other => out.write_char(other)?,
        }
    }
    Ok(())
}

fn write_json_string(text: &str, out: &mut impl Write) -> fmt::Result {
    out.write_char('"')?;
    for ch in text.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            c if u32::from(c) < 0x20 => {
                write!(out, "\\u{:04x}", u32::from(c))?;
            }
            other => out.write_char(other)?,
        }
    }
    out.write_char('"')
}

// ---------------------------------------------------------------------------
// Zero-cost-when-off process-wide trace collector (`BLAZE_JIT_TRACE=1`)
// ---------------------------------------------------------------------------

static TRACE_STATE: AtomicU8 = AtomicU8::new(0);
const TRACE_UNINIT: u8 = 0;
const TRACE_OFF: u8 = 1;
const TRACE_ON: u8 = 2;

static GLOBAL_LOG_PTR: AtomicPtr<JitTelemetryLog<DEFAULT_TELEMETRY_CAP>> =
    AtomicPtr::new(core::ptr::null_mut());
static GLOBAL_LOG_LOCK: AtomicBool = AtomicBool::new(false);

#[cfg(not(unix))]
struct InlineLogCell(core::cell::UnsafeCell<JitTelemetryLog<DEFAULT_TELEMETRY_CAP>>);

// SAFETY: `INLINE_GLOBAL_LOG` is only accessed while holding `GLOBAL_LOG_LOCK`.
#[cfg(not(unix))]
unsafe impl Sync for InlineLogCell {}

#[cfg(not(unix))]
static INLINE_GLOBAL_LOG: InlineLogCell =
    InlineLogCell(core::cell::UnsafeCell::new(JitTelemetryLog::new()));

/// Returns true when JIT telemetry tracing is active (`BLAZE_JIT_TRACE=1` or [`enable_trace`]).
/// Fast path when off is one `Relaxed` atomic load.
pub fn is_trace_enabled() -> bool {
    let state = TRACE_STATE.load(Ordering::Relaxed);
    if state != TRACE_UNINIT {
        return state == TRACE_ON;
    }
    let detected = detect_trace_env();
    let next = if detected { TRACE_ON } else { TRACE_OFF };
    _ = TRACE_STATE.compare_exchange(
        TRACE_UNINIT,
        next,
        Ordering::Release,
        Ordering::Relaxed,
    );
    TRACE_STATE.load(Ordering::Acquire) == TRACE_ON
}

/// Programmatically enables live JIT tracing (`--jit-trace`).
pub fn enable_trace() {
    TRACE_STATE.store(TRACE_ON, Ordering::Release);
}

/// Programmatically disables live JIT tracing.
pub fn disable_trace() {
    TRACE_STATE.store(TRACE_OFF, Ordering::Release);
}

fn detect_trace_env() -> bool {
    #[cfg(unix)]
    {
        // SAFETY: static NUL-terminated env var name passed to POSIX `getenv`.
        let ptr = unsafe { blaze_sys::posix::proc::getenv(c"BLAZE_JIT_TRACE".as_ptr()) };
        if ptr.is_null() {
            return false;
        }
        // SAFETY: `ptr` is a non-null NUL-terminated C string returned by `getenv`.
        let value = unsafe { core::ffi::CStr::from_ptr(ptr) }.to_bytes();
        value == b"1" || value == b"true"
    }
    #[cfg(not(unix))]
    {
        false
    }
}

fn ensure_global_log() -> Option<*mut JitTelemetryLog<DEFAULT_TELEMETRY_CAP>> {
    let existing = GLOBAL_LOG_PTR.load(Ordering::Acquire);
    if !existing.is_null() {
        return Some(existing);
    }
    #[cfg(unix)]
    {
        use blaze_sys::posix::io;
        let bytes = core::mem::size_of::<JitTelemetryLog<DEFAULT_TELEMETRY_CAP>>();
        // SAFETY: anonymous private zero-initialized mapping; all-zero bytes are a valid
        // `JitTelemetryLog::new()` (`JitTier::Interp = 0`, `BustReason::Cold = 0`, `len = 0`).
        let mapped = unsafe {
            io::mmap(
                None,
                bytes,
                io::Prot::READ | io::Prot::WRITE,
                io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS,
                None,
                0,
            )
        }
        .ok()?;
        let ptr = mapped
            .as_ptr()
            .cast::<JitTelemetryLog<DEFAULT_TELEMETRY_CAP>>();
        match GLOBAL_LOG_PTR.compare_exchange(
            core::ptr::null_mut(),
            ptr,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => Some(ptr),
            Err(winner) => {
                // SAFETY: `mapped` was freshly allocated by this call and never published.
                _ = unsafe { io::munmap(mapped, bytes) };
                Some(winner)
            }
        }
    }
    #[cfg(not(unix))]
    {
        let ptr = INLINE_GLOBAL_LOG.0.get();
        _ = GLOBAL_LOG_PTR.compare_exchange(
            core::ptr::null_mut(),
            ptr,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
        Some(ptr)
    }
}

fn lock_global_log() -> bool {
    for _ in 0..100_000u32 {
        if GLOBAL_LOG_LOCK
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            return true;
        }
        core::hint::spin_loop();
    }
    false
}

/// Records `rec` into the process-wide JIT telemetry log ONLY when tracing is enabled.
/// Zero allocation, zero lock, zero work when disabled.
pub fn record_if_enabled(rec: JitFnRecord) {
    if !is_trace_enabled() {
        return;
    }
    let Some(ptr) = ensure_global_log() else {
        return;
    };
    if !lock_global_log() {
        return;
    }
    // SAFETY: `ptr` lives for the process lifetime and `GLOBAL_LOG_LOCK` serializes access.
    unsafe {
        let _ = (*ptr).record(rec);
    }
    GLOBAL_LOG_LOCK.store(false, Ordering::Release);
}

/// Tries to analyze the process-wide JIT telemetry log in place without copying the full log
/// array onto the caller's stack. Returns `None` if the lock was contended past the spin bound.
pub fn try_analyze_global() -> Option<JitTelemetryReport> {
    let ptr = GLOBAL_LOG_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return Some(JitTelemetryReport::analyze_slice(&[], 0));
    }
    if !lock_global_log() {
        return None;
    }
    // SAFETY: `ptr` lives for the process lifetime and `GLOBAL_LOG_LOCK` serializes access.
    let report = unsafe { JitTelemetryReport::analyze(&*ptr) };
    GLOBAL_LOG_LOCK.store(false, Ordering::Release);
    Some(report)
}

/// Analyzes the process-wide JIT telemetry log in place without copying the full log array onto
/// the caller's stack.
pub fn analyze_global() -> JitTelemetryReport {
    try_analyze_global().unwrap_or_else(|| JitTelemetryReport::analyze_slice(&[], 0))
}

/// Flushes the process-wide JIT telemetry log to `path_bytes` (e.g.
/// `$HOME/.blaze/profiles/jit-latest.tab`) using `blaze-sys` POSIX syscalls so a separate
/// `blaze prof --jit` invocation can inspect it after the JIT run completes.
#[cfg(unix)]
pub fn flush_global_to_path(path_bytes: &[u8]) -> Result<usize, i32> {
    use blaze_sys::posix::io::{self, OpenFlags};
    use blaze_sys::{Errno, Fd, Path};

    let ptr = GLOBAL_LOG_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return Ok(0);
    }
    let mut path_buf = [0u8; 512];
    let path = Path::in_buffer(path_bytes, &mut path_buf)
        .map_err(|e| i32::from(e.raw()))?;

    // Acquire the log lock BEFORE opening with `TRUNCATE` so lock contention (`EBUSY`)
    // never truncates an existing trace file to zero bytes.
    if !lock_global_log() {
        return Err(i32::from(Errno::Busy.raw()));
    }

    let flags = OpenFlags::WRITE
        | OpenFlags::CREATE
        | OpenFlags::TRUNCATE
        | OpenFlags::NO_FOLLOW
        | OpenFlags::CLOSE_ON_EXEC;
    let file = match io::open(path, flags, 0o644) {
        Ok(file) => file,
        Err(e) => {
            GLOBAL_LOG_LOCK.store(false, Ordering::Release);
            return Err(i32::from(e.raw()));
        }
    };

    struct BufferedFdWriter {
        fd: Fd,
        buf: [u8; 512],
        pos: usize,
        written: usize,
        err: Option<i32>,
    }

    impl BufferedFdWriter {
        fn flush(&mut self) -> fmt::Result {
            let mut rest = &self.buf[..self.pos];
            while !rest.is_empty() {
                match io::write(self.fd, rest) {
                    Ok(0) => {
                        self.err = Some(i32::from(Errno::Io.raw()));
                        return Err(fmt::Error);
                    }
                    Ok(n) => {
                        self.written += n;
                        rest = &rest[n..];
                    }
                    Err(Errno::Intr) => continue,
                    Err(e) => {
                        self.err = Some(i32::from(e.raw()));
                        return Err(fmt::Error);
                    }
                }
            }
            self.pos = 0;
            Ok(())
        }
    }

    impl Write for BufferedFdWriter {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            let mut rest = s.as_bytes();
            while !rest.is_empty() {
                let space = self.buf.len() - self.pos;
                if space == 0 {
                    self.flush()?;
                    continue;
                }
                let take = rest.len().min(space);
                self.buf[self.pos..self.pos + take].copy_from_slice(&rest[..take]);
                self.pos += take;
                rest = &rest[take..];
            }
            Ok(())
        }
    }

    let mut writer = BufferedFdWriter {
        fd: file.fd(),
        buf: [0u8; 512],
        pos: 0,
        written: 0,
        err: None,
    };
    // SAFETY: `ptr` lives for the process lifetime and `GLOBAL_LOG_LOCK` serializes access.
    let fmt_res = unsafe { (*ptr).encode_tab_lines(&mut writer) };
    let flush_res = if fmt_res.is_ok() { writer.flush() } else { Ok(()) };
    GLOBAL_LOG_LOCK.store(false, Ordering::Release);
    if let Some(errno) = writer.err {
        return Err(errno);
    }
    if fmt_res.is_err() || flush_res.is_err() {
        return Err(i32::from(Errno::Io.raw()));
    }
    io::close(file).map_err(|e| i32::from(e.raw()))?;
    Ok(writer.written)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Causal Rule-23 test: verifies cold-compile waste detection (`>50%` triggers `🚨` alert;
    /// `<=50%` control does not), `CodeRecord` hit-rate & `bust_reason` grouping, top-10 stack
    /// frame ranking with `>= 64 KiB` overflow risk flags, and deterministic `blaze-tab` + JSON
    /// formatting and round-trip trace serialization.
    #[test]
    fn telemetry_detects_cold_waste_alert_cache_busts_top10_frames_and_renders_deterministically() {
        let mut log = JitTelemetryLog::<32>::new();

        // 2 cold 1-shot waste functions totaling 9.0 ms compile vs 0.05 ms exec.
        assert!(log.record(JitFnRecord::new(
            "cold::one_shot_init",
            JitTier::Tier1,
            5_000_000,
            20_000,
            1,
            128 * 1024, // 128 KiB -> overflow risk
            false,
            BustReason::Cold,
        )));
        assert!(log.record(JitFnRecord::new(
            "cold::schema_parse",
            JitTier::Tier1,
            4_000_000,
            30_000,
            1,
            96 * 1024, // 96 KiB -> overflow risk
            false,
            BustReason::SourceChanged,
        )));

        // 1 hot Tier2 function that pays off (2.0 ms compile, 80.0 ms exec, 50_000 calls).
        assert!(log.record(JitFnRecord::new(
            "hot::inner_loop",
            JitTier::Tier2,
            2_000_000,
            80_000_000,
            50_000,
            64 * 1024, // exactly 64 KiB -> overflow risk boundary!
            false,
            BustReason::PgoTierUp,
        )));

        // 1 interpreted function (0 compile_ns, cache hit).
        assert!(log.record(JitFnRecord::new(
            "interp::cli_dispatch",
            JitTier::Interp,
            0,
            150_000,
            2,
            2048,
            true,
            BustReason::Cold,
        )));

        // Additional cache hits + distinct bust reasons + >10 frames to verify top-10 truncation.
        assert!(log.record(JitFnRecord::new(
            "cached::fast_a",
            JitTier::Tier1,
            0,
            500_000,
            40,
            32 * 1024,
            true,
            BustReason::Cold,
        )));
        assert!(log.record(JitFnRecord::new(
            "cached::fast_b",
            JitTier::Tier2,
            0,
            900_000,
            100,
            48 * 1024,
            true,
            BustReason::Cold,
        )));
        assert!(log.record(JitFnRecord::new(
            "rebuilt::target_shift",
            JitTier::Tier1,
            100_000,
            2_000_000,
            25,
            16 * 1024,
            false,
            BustReason::TargetChanged,
        )));
        assert!(log.record(JitFnRecord::new(
            "rebuilt::abi_shift",
            JitTier::Tier1,
            100_000,
            2_000_000,
            25,
            8 * 1024,
            false,
            BustReason::AbiChanged,
        )));
        // 5 more small frames so total functions with non-zero frames = 13 > TOP_FRAMES_CAP (10).
        for (name, bytes) in [
            ("small::f1", 4096u32),
            ("small::f2", 3072),
            ("small::f3", 1024),
            ("small::f4", 512),
            ("small::f5", 256),
        ] {
            assert!(log.record(JitFnRecord::new(
                name,
                JitTier::Tier1,
                0,
                100_000,
                5,
                bytes,
                true,
                BustReason::Cold,
            )));
        }

        let report = JitTelemetryReport::analyze(&log);
        assert_eq!(report.total_functions, 13);
        assert_eq!(report.tier(JitTier::Interp).fn_count, 1);
        assert_eq!(report.tier(JitTier::Tier1).fn_count, 10);
        assert_eq!(report.tier(JitTier::Tier2).fn_count, 2);

        // Cold-compile waste: 9.0 ms out of 11.2 ms total = 80% (>50% -> alert MUST fire!).
        assert_eq!(report.cold_waste_count, 2);
        assert_eq!(report.cold_waste_compile_ns, 9_000_000);
        assert_eq!(report.total_compile_ns, 11_200_000);
        assert!(report.cold_waste_alert, "expected >50% cold-compile waste alert");
        assert_eq!(report.cold_waste_pct, 80);
        assert_eq!(report.cold_waste_items()[0].symbol.as_str(), "cold::one_shot_init");
        assert_eq!(report.cold_waste_items()[1].symbol.as_str(), "cold::schema_parse");

        // Cache hit rate: 8 hits / 13 total = 6153 bps (61.53%), 5 misses across all 5 reasons.
        assert_eq!(report.cache_hits, 8);
        assert_eq!(report.cache_misses, 5);
        assert_eq!(report.cache_hit_rate_bps, 6153);
        assert_eq!(report.bust_breakdown.cold, 1);
        assert_eq!(report.bust_breakdown.source_changed, 1);
        assert_eq!(report.bust_breakdown.target_changed, 1);
        assert_eq!(report.bust_breakdown.abi_changed, 1);
        assert_eq!(report.bust_breakdown.pgo_tier_up, 1);
        assert_eq!(report.bust_breakdown.total(), report.cache_misses);

        // Top-10 stack frames strictly descending; >= 64 KiB flagged as overflow_risk.
        let top = report.top_stack_frames();
        assert_eq!(top.len(), TOP_FRAMES_CAP);
        assert_eq!(report.risky_frame_count, 3);
        assert_eq!(top[0].symbol.as_str(), "cold::one_shot_init");
        assert_eq!(top[0].frame_bytes, 128 * 1024);
        assert!(top[0].overflow_risk);
        assert_eq!(top[1].symbol.as_str(), "cold::schema_parse");
        assert!(top[1].overflow_risk);
        assert_eq!(top[2].symbol.as_str(), "hot::inner_loop");
        assert_eq!(top[2].frame_bytes, STACK_RISK_THRESHOLD_BYTES);
        assert!(top[2].overflow_risk);
        assert_eq!(top[3].symbol.as_str(), "cached::fast_b");
        assert!(!top[3].overflow_risk);
        for pair in top.windows(2) {
            assert!(pair[0].frame_bytes >= pair[1].frame_bytes);
        }

        // Deterministic blaze-tab output includes 🚨 alert, hit rate, bust reasons, and risk tags.
        let mut tab1 = std::string::String::new();
        let mut tab2 = std::string::String::new();
        report.render_blaze_tab(&mut tab1).expect("render tab 1");
        report.render_blaze_tab(&mut tab2).expect("render tab 2");
        assert_eq!(tab1, tab2, "blaze-tab rendering must be deterministic");
        assert!(tab1.contains("\u{1f6a8} COLD_COMPILE_WASTE:"), "\n{tab1}");
        assert!(tab1.contains("61.53"), "\n{tab1}");
        assert!(tab1.contains("pgo_tier_up\t1"), "\n{tab1}");
        assert!(tab1.contains("overflow_risk"), "\n{tab1}");

        // Deterministic JSON output contains alert, summary, cache, and top_frames.
        let mut json1 = std::string::String::new();
        let mut json2 = std::string::String::new();
        report.render_json(&mut json1).expect("render json 1");
        report.render_json(&mut json2).expect("render json 2");
        assert_eq!(json1, json2, "JSON rendering must be deterministic");
        assert!(json1.contains("\"cold_waste_alert\":true"), "\n{json1}");
        assert!(json1.contains("\u{1f6a8}"), "\n{json1}");
        assert!(json1.contains("\"hit_rate_bps\":6153"), "\n{json1}");
        assert!(json1.contains("\"overflow_risk\":true"), "\n{json1}");

        // Tab wire round-trip preserves exact analysis results, including `@` / `#` symbols
        // while rejecting malformed trailing-column lines.
        let mut wire = std::string::String::new();
        log.encode_tab_lines(&mut wire).expect("encode tab wire");
        let decoded = JitTelemetryLog::<32>::decode_tab_lines(&wire);
        assert_eq!(decoded.records(), log.records());
        assert_eq!(
            JitTelemetryReport::analyze_tab_lines(&wire).total_functions,
            report.total_functions
        );

        let mut special = JitTelemetryLog::<4>::new();
        assert!(special.record(JitFnRecord::new(
            "@attr::fn",
            JitTier::Tier1,
            5_001_000,
            10_000,
            1,
            1024,
            false,
            BustReason::Cold,
        )));
        assert!(special.record(JitFnRecord::new(
            "#hash::fn",
            JitTier::Tier2,
            4_999_000,
            90_000_000,
            1000,
            2048,
            true,
            BustReason::PgoTierUp,
        )));
        let mut special_wire = std::string::String::new();
        special
            .encode_tab_lines(&mut special_wire)
            .expect("encode special");
        special_wire.push_str("fn\tbad\ttier1\t1\t1\t1\t1\t0\tcold\textra_col\n");
        let special_decoded = JitTelemetryLog::<4>::decode_tab_lines(&special_wire);
        assert_eq!(special_decoded.records(), special.records());
        let edge_report = JitTelemetryReport::analyze(&special);
        assert!(edge_report.cold_waste_alert);
        assert_eq!(edge_report.cold_waste_bps, 5_001);
        let mut edge_json = std::string::String::new();
        edge_report
            .render_json(&mut edge_json)
            .expect("render edge json");
        assert!(edge_json.contains("50.01%"), "\n{edge_json}");

        // Control case: <=50% cold waste must NOT fire the 🚨 alert.
        let mut healthy = JitTelemetryLog::<4>::new();
        let _ = healthy.record(JitFnRecord::new(
            "hot::work",
            JitTier::Tier2,
            3_000_000,
            50_000_000,
            10_000,
            4096,
            false,
            BustReason::PgoTierUp,
        ));
        let _ = healthy.record(JitFnRecord::new(
            "cold::once",
            JitTier::Tier1,
            2_000_000,
            10_000,
            1,
            2048,
            false,
            BustReason::Cold,
        ));
        let healthy_report = JitTelemetryReport::analyze(&healthy);
        assert_eq!(healthy_report.cold_waste_pct, 40);
        assert!(!healthy_report.cold_waste_alert);
        let mut healthy_tab = std::string::String::new();
        healthy_report
            .render_blaze_tab(&mut healthy_tab)
            .expect("render healthy tab");
        assert!(!healthy_tab.contains("\u{1f6a8}"));
    }
}
