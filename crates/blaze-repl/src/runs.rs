//! Pure `#![no_std]` sans-IO telemetry & causal analytics core powering `runs.*` in `blaze-repl`:
//! - `.blaze/profile.txt` & `.blaze/start.txt` phase/span parsing (`runs.last()`, `runs.spans()`)
//! - Ranked Amdahl + metal-floor hill-climbing bottleneck analysis (`.bottlenecks()`)
//! - Layered `tools/orc/kpis.tab` + `~/.blaze/orc/kpis.tab` KPI ledger (`runs.kpis(...)`)
//! - Adams–MacKay (2007) NIG Student-t BOCPD changepoint detection + Pearl back-door confounder
//!   stratification (`.changepoints(...)`)
//! - Interleaved randomized A/B causal inference with Normal-Normal unit-information Bayes Factor
//!   `BF10`, Hodges–Lehmann median shift, and 95% credible interval (`runs.ab(...)`)
//!
//! Zero `unsafe`, zero `std`, zero stored allocators (`UnmanagedVec<'id, _>`, `UnmanagedString<'id>`,
//! `BrandedAlloc<'id, A>`, `DropWith`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::f64::consts::{LN_2, PI};

use blaze_data::Value;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, UnmanagedString, UnmanagedVec};

use crate::pipeline_data::{CellValue, TableValue, push_i64, sort_linear_by};

const BOCPD_MAX_RUN_LEN: usize = 128;
const BOCPD_HAZARD: f64 = 1.0 / 40.0;
const BOCPD_KAPPA0: f64 = 0.05;
const BOCPD_ALPHA0: f64 = 2.0;
const BOCPD_BETA0: f64 = 2.0;
/// Posterior changepoint probability threshold for raising a BOCPD alert.
pub const BOCPD_ALERT_THRESHOLD: f64 = 0.55;
/// Maximum allowed pairs for `runs.ab(...)` (Rule 18 bounded work).
pub const MAX_AB_PAIRS: usize = 64;
/// Default deterministic PRNG seed for balanced interleaved `A, B, B, A, ...` schedules.
pub const DEFAULT_AB_SEED: u64 = 0x517c_c1b7_2722_0a95;

// ---------------------------------------------------------------------------
// Host Seam Payload Types (Zero Stored Allocators)
// ---------------------------------------------------------------------------

/// Raw telemetry files read by [`crate::PipelineHost::load_run_telemetry`].
#[blaze::linear]
pub struct RunTelemetry<'id> {
    pub profile_txt: Option<UnmanagedString<'id>>,
    pub start_txt: Option<UnmanagedString<'id>>,
    pub logical_cores: u32,
}

impl<'id> RunTelemetry<'id> {
    pub const fn empty(logical_cores: u32) -> Self {
        Self { profile_txt: None, start_txt: None, logical_cores }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            profile_txt: self.profile_txt.as_ref().map(|s| s.clone_in(alloc)),
            start_txt: self.start_txt.as_ref().map(|s| s.clone_in(alloc)),
            logical_cores: self.logical_cores,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.profile_txt.drop_with(alloc);
        self.start_txt.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RunTelemetry<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Layered KPI ledger text read by [`crate::PipelineHost::load_kpi_ledger`]:
/// committed `tools/orc/kpis.tab` underneath local `~/.blaze/orc/kpis.tab`.
#[blaze::linear]
pub struct KpiLedger<'id> {
    pub repo_tab: Option<UnmanagedString<'id>>,
    pub local_tab: Option<UnmanagedString<'id>>,
}

impl<'id> KpiLedger<'id> {
    pub const fn empty() -> Self {
        Self { repo_tab: None, local_tab: None }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            repo_tab: self.repo_tab.as_ref().map(|s| s.clone_in(alloc)),
            local_tab: self.local_tab.as_ref().map(|s| s.clone_in(alloc)),
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.repo_tab.drop_with(alloc);
        self.local_tab.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for KpiLedger<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Validated request for `runs.ab(.{ a: "main", b: "HEAD", cmd: "...", pairs: 6 })`.
#[blaze::linear]
pub struct AbRequest<'id> {
    pub rev_a: UnmanagedString<'id>,
    pub rev_b: UnmanagedString<'id>,
    pub cmd: UnmanagedString<'id>,
    pub pairs: usize,
    pub seed: u64,
}

impl<'id> AbRequest<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            rev_a: self.rev_a.clone_in(alloc),
            rev_b: self.rev_b.clone_in(alloc),
            cmd: self.cmd.clone_in(alloc),
            pairs: self.pairs,
            seed: self.seed,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.rev_a.free(alloc);
        self.rev_b.free(alloc);
        self.cmd.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AbRequest<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One interleaved paired timing observation returned by [`crate::PipelineHost::run_ab`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AbPairObs {
    pub pair_index: usize,
    /// `true` => ran A then B (`AB`); `false` => ran B then A (`BA`).
    pub order_ab: bool,
    pub a_wall_ms: f64,
    pub b_wall_ms: f64,
}

/// Generate a balanced randomized interleaved schedule (`AB`/`BA` pairs cancelling linear host drift).
pub fn interleaved_schedule_in<'id, A: Allocator>(
    pairs: usize,
    seed: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, bool> {
    let mut state = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut schedule = UnmanagedVec::with_capacity_in(alloc, pairs);
    for i in 0..pairs {
        if i % 2 == 0 {
            state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(1);
            schedule.push(alloc, (state >> 63) == 0);
        } else {
            let prev = schedule[i - 1];
            schedule.push(alloc, !prev);
        }
    }
    schedule
}

// ---------------------------------------------------------------------------
// Profile & Span Parsing + Hill-Climbing Bottleneck Analysis
// ---------------------------------------------------------------------------

#[blaze::linear]
struct ParsedSpan<'id> {
    phase: UnmanagedString<'id>,
    group: UnmanagedString<'id>,
    wall_ms: f64,
    cpu_ms: f64,
    cold_fast_leak: bool,
}

impl<'id> ParsedSpan<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.phase.free(alloc);
        self.group.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ParsedSpan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Build the primary `runs.last()` table from `.blaze/profile.txt` and `.blaze/start.txt`.
///
/// Columns:
/// `phase`, `wall_ms`, `cpu_ms`, `avg_cores`, `effective_p_par`, `wasted_core_ms`,
/// `floor_ms`, `floor_ratio`, `cold_fast_leak`, `max_recoverable_ms`.
pub fn parse_run_last_table<'id, A: Allocator>(
    telemetry: &RunTelemetry<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let cores = f64::from(telemetry.logical_cores.max(1));
    let spans = parse_all_spans(telemetry, false, alloc);
    let mut tbl = build_bottleneck_table_from_spans(&spans, cores, false, false, alloc);
    spans.free_elements_with(alloc);
    tbl.push_plan_step("Scan(runs.last, cols=10)", alloc);
    tbl
}

/// Build the granular `runs.spans()` table covering top-level phases and detailed sub-phases
/// (`build phases`, `lto phases`, `link phases`, `run phases`, `start.txt`).
pub fn parse_run_spans_table<'id, A: Allocator>(
    telemetry: &RunTelemetry<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let cores = f64::from(telemetry.logical_cores.max(1));
    let spans = parse_all_spans(telemetry, true, alloc);
    let mut tbl = build_bottleneck_table_from_spans(&spans, cores, true, false, alloc);
    spans.free_elements_with(alloc);
    tbl.push_plan_step("Scan(runs.spans, cols=11)", alloc);
    tbl
}

/// Compute and rank exact hill-climbing bottleneck metrics sorted descending by
/// `max_recoverable_ms` so Lever #1 is always row 0.
pub fn rank_bottlenecks_table<'id, A: Allocator>(
    tb: &TableValue<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TableValue<'id>, UnmanagedString<'id>> {
    let Some(phase_idx) = tb.col_index("phase") else {
        return Err(UnmanagedString::from_str_in(
            alloc,
            "`.bottlenecks()` requires a table with a `phase` column (e.g. `runs.last()` or `runs.spans()`)",
        ));
    };
    let Some(wall_idx) = tb.col_index("wall_ms") else {
        return Err(UnmanagedString::from_str_in(
            alloc,
            "`.bottlenecks()` requires a table with a `wall_ms` column",
        ));
    };

    let cpu_idx = tb.col_index("cpu_ms");
    let avg_idx = tb.col_index("avg_cores");
    let ppar_idx = tb.col_index("effective_p_par");
    let waste_idx = tb.col_index("wasted_core_ms");
    let floor_idx = tb.col_index("floor_ms");
    let ratio_idx = tb.col_index("floor_ratio");
    let leak_idx = tb.col_index("cold_fast_leak");
    let rec_idx = tb.col_index("max_recoverable_ms");

    let cols = [
        "phase",
        "wall_ms",
        "cpu_ms",
        "avg_cores",
        "effective_p_par",
        "wasted_core_ms",
        "floor_ms",
        "floor_ratio",
        "cold_fast_leak",
        "max_recoverable_ms",
    ];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }

    let mut rows = UnmanagedVec::with_capacity_in(alloc, tb.rows.len());
    let default_cores = 16.0_f64;

    for r in tb.rows.iter() {
        let phase_name = match r.as_slice().get(phase_idx) {
            Some(CellValue::Text(s)) => s.as_str(),
            _ => "unknown",
        };
        let wall_ms = cell_as_f64(r.as_slice().get(wall_idx)).unwrap_or(0.0).max(0.0);
        let cpu_ms = cpu_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(wall_ms)
            .max(0.0);
        let leak = leak_idx
            .and_then(|i| match r.as_slice().get(i) {
                Some(CellValue::Bool(b)) => Some(*b),
                _ => None,
            })
            .unwrap_or(false);

        let metrics = compute_hill_climbing_metrics(phase_name, wall_ms, cpu_ms, default_cores);
        let avg_cores = avg_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.avg_cores);
        let effective_p_par = ppar_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.effective_p_par);
        let wasted_core_ms = waste_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.wasted_core_ms);
        let floor_ms = floor_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.floor_ms);
        let floor_ratio = ratio_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.floor_ratio);
        let max_recoverable_ms = rec_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(metrics.max_recoverable_ms);

        let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, phase_name)));
        row.push(alloc, CellValue::Float(round2(wall_ms)));
        row.push(alloc, CellValue::Float(round2(cpu_ms)));
        row.push(alloc, CellValue::Float(round2(avg_cores)));
        row.push(alloc, CellValue::Float(round3(effective_p_par)));
        row.push(alloc, CellValue::Float(round2(wasted_core_ms)));
        row.push(alloc, CellValue::Float(round2(floor_ms)));
        row.push(alloc, CellValue::Float(round2(floor_ratio)));
        row.push(alloc, CellValue::Bool(leak));
        row.push(alloc, CellValue::Float(round2(max_recoverable_ms)));
        rows.push(alloc, row);
    }

    // Sort descending by `max_recoverable_ms` (col 9), tie-break `wall_ms` (col 1) desc, `phase` (col 0) asc.
    sort_linear_by(rows.as_mut_slice(), |a, b| {
        let ra = cell_as_f64(a.as_slice().get(9)).unwrap_or(0.0);
        let rb = cell_as_f64(b.as_slice().get(9)).unwrap_or(0.0);
        match rb.total_cmp(&ra) {
            Ordering::Equal => {
                let wa = cell_as_f64(a.as_slice().get(1)).unwrap_or(0.0);
                let wb = cell_as_f64(b.as_slice().get(1)).unwrap_or(0.0);
                match wb.total_cmp(&wa) {
                    Ordering::Equal => {
                        let pa = a.as_slice().first();
                        let pb = b.as_slice().first();
                        match (pa, pb) {
                            (Some(x), Some(y)) => x.cmp_order(y),
                            _ => Ordering::Equal,
                        }
                    }
                    other => other,
                }
            }
            other => other,
        }
    });

    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb, alloc);
    out.push_plan_step("Bottlenecks(rank max_recoverable_ms DESC)", alloc);
    Ok(out)
}

#[derive(Clone, Copy)]
struct HillMetrics {
    avg_cores: f64,
    effective_p_par: f64,
    wasted_core_ms: f64,
    floor_ms: f64,
    floor_ratio: f64,
    max_recoverable_ms: f64,
}

fn compute_hill_climbing_metrics(
    phase: &str,
    wall_ms: f64,
    cpu_ms: f64,
    cores: f64,
) -> HillMetrics {
    let c = cores.max(1.0);
    let wall = wall_ms.max(0.0);
    let cpu = cpu_ms.max(0.0);
    let avg_cores = if wall > 1e-6 { (cpu / wall).clamp(0.0, c) } else { 0.0 };
    // Exact Amdahl's Law inversion: S = 1 / ((1 - p) + p / C) => p = (C / (C - 1)) * (1 - 1 / S).
    let effective_p_par = if c <= 1.0 || avg_cores <= 1.0 {
        0.0
    } else {
        ((c / (c - 1.0)) * (1.0 - 1.0 / avg_cores)).clamp(0.0, 1.0)
    };
    let wasted_core_ms = ((c - avg_cores).max(0.0)) * wall;
    let floor_ms = estimate_metal_floor_ms(phase, wall, cpu, c);
    let floor_ratio = if floor_ms > 1e-6 { wall / floor_ms } else { 1.0 };
    let max_recoverable_ms = (wall - floor_ms).max(0.0);
    HillMetrics {
        avg_cores,
        effective_p_par,
        wasted_core_ms,
        floor_ms,
        floor_ratio,
        max_recoverable_ms,
    }
}

/// Silicon/hardware-floor estimate per compiler/build phase category (always `> 0.0` when `wall > 0`).
fn estimate_metal_floor_ms(phase: &str, wall_ms: f64, cpu_ms: f64, cores: f64) -> f64 {
    if wall_ms <= 0.0 {
        return 0.0;
    }
    let is_io_or_meta = contains_any(
        phase,
        &["io", "write", "sign", "uuid", "open", "store", "fsync", "stat", "start", "prep", "pgo", "bfs"],
    );
    let is_link = contains_any(
        phase,
        &["link", "reloc", "fold", "fixup", "eh", "order", "assemble"],
    );
    let is_compile = contains_any(
        phase,
        &["lto", "emit", "inline", "front", "walk", "check", "verify", "bodies", "jit"],
    );
    let raw_floor = if is_io_or_meta {
        0.5
    } else if is_link {
        2.0_f64.max(cpu_ms / (cores * 2.0))
    } else if is_compile {
        1.0_f64.max(cpu_ms / (cores * 2.0))
    } else {
        0.5_f64.max(cpu_ms / cores)
    };
    raw_floor.min(wall_ms).max(0.1_f64.min(wall_ms))
}

fn contains_any(haystack: &str, needles: &[&str]) -> bool {
    for &n in needles {
        if haystack.contains(n) {
            return true;
        }
    }
    false
}

fn build_bottleneck_table_from_spans<'id, A: Allocator>(
    spans: &UnmanagedVec<'id, ParsedSpan<'id>>,
    cores: f64,
    include_group: bool,
    sort_desc: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let mut columns = UnmanagedVec::with_capacity_in(alloc, if include_group { 11 } else { 10 });
    columns.push(alloc, UnmanagedString::from_str_in(alloc, "phase"));
    if include_group {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, "group"));
    }
    for c in [
        "wall_ms",
        "cpu_ms",
        "avg_cores",
        "effective_p_par",
        "wasted_core_ms",
        "floor_ms",
        "floor_ratio",
        "cold_fast_leak",
        "max_recoverable_ms",
    ] {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }

    let mut rows = UnmanagedVec::with_capacity_in(alloc, spans.len());
    for sp in spans.iter() {
        let m = compute_hill_climbing_metrics(sp.phase.as_str(), sp.wall_ms, sp.cpu_ms, cores);
        let mut row = UnmanagedVec::with_capacity_in(alloc, columns.len());
        row.push(alloc, CellValue::Text(sp.phase.clone_in(alloc)));
        if include_group {
            row.push(alloc, CellValue::Text(sp.group.clone_in(alloc)));
        }
        row.push(alloc, CellValue::Float(round2(sp.wall_ms)));
        row.push(alloc, CellValue::Float(round2(sp.cpu_ms)));
        row.push(alloc, CellValue::Float(round2(m.avg_cores)));
        row.push(alloc, CellValue::Float(round3(m.effective_p_par)));
        row.push(alloc, CellValue::Float(round2(m.wasted_core_ms)));
        row.push(alloc, CellValue::Float(round2(m.floor_ms)));
        row.push(alloc, CellValue::Float(round2(m.floor_ratio)));
        row.push(alloc, CellValue::Bool(sp.cold_fast_leak));
        row.push(alloc, CellValue::Float(round2(m.max_recoverable_ms)));
        rows.push(alloc, row);
    }

    if sort_desc {
        let rec_col = columns.len().saturating_sub(1);
        sort_linear_by(rows.as_mut_slice(), |a, b| {
            let ra = cell_as_f64(a.as_slice().get(rec_col)).unwrap_or(0.0);
            let rb = cell_as_f64(b.as_slice().get(rec_col)).unwrap_or(0.0);
            rb.total_cmp(&ra)
        });
    }

    TableValue::new(columns, rows)
}

#[blaze::linear]
struct PhaseCpuEntry<'id> {
    name: UnmanagedString<'id>,
    cpu_ms: f64,
}

impl<'id> PhaseCpuEntry<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PhaseCpuEntry<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

fn parse_all_spans<'id, A: Allocator>(
    telemetry: &RunTelemetry<'id>,
    include_subphases: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, ParsedSpan<'id>> {
    let mut spans: UnmanagedVec<'id, ParsedSpan<'id>> = UnmanagedVec::new();
    let mut lto_cold_fast_leak = false;
    let mut jit_cold_fast_leak = false;

    if let Some(prof) = telemetry.profile_txt.as_ref() {
        // First pass: detect cold_fast / JIT opt leaks and collect metered CPU times.
        let mut phase_cpu: UnmanagedVec<'id, PhaseCpuEntry<'id>> = UnmanagedVec::new();
        let mut beside_cpu_total = 0.0_f64;

        for raw_line in prof.as_str().lines() {
            let line = raw_line.trim();
            if line.is_empty() {
                continue;
            }
            if let Some(rest) = line.strip_prefix("lto phases") {
                let hot_opt = parse_kv_u64(rest, "hot_opt").unwrap_or(0);
                let cold_fast = parse_kv_u64(rest, "cold_fast").unwrap_or(0);
                if cold_fast > 0 && (hot_opt == 0 || cold_fast > hot_opt.saturating_mul(4)) {
                    lto_cold_fast_leak = true;
                }
            } else if let Some(rest) = line.strip_prefix("run jit") {
                let made = parse_kv_u64(rest, "made").unwrap_or(0);
                let opt_hits = parse_kv_u64(rest, "opt_hits").unwrap_or(0);
                let opt_promoted = parse_kv_u64(rest, "opt_promoted").unwrap_or(0);
                if made > 0 && opt_hits == 0 && opt_promoted == 0 {
                    jit_cold_fast_leak = true;
                }
            } else if let Some(rest) = line.strip_prefix("phase used") {
                let trimmed = rest.trim_start();
                if let Some((pname, metrics)) = trimmed.split_once(':') {
                    let cpu_ms = parse_meter_cpu_ms(metrics);
                    if cpu_ms > 0.0 {
                        phase_cpu.push(
                            alloc,
                            PhaseCpuEntry {
                                name: UnmanagedString::from_str_in(alloc, pname.trim()),
                                cpu_ms,
                            },
                        );
                    }
                }
            } else if let Some(rest) = line.strip_prefix("beside") {
                if let Some((_, metrics)) = rest.split_once(':') {
                    beside_cpu_total += parse_meter_cpu_ms(metrics);
                }
            }
        }

        // Second pass: extract phase timings from `phases ...`, `build phases`, `lto phases`,
        // `link phases`, `run phases`, and `run jit`.
        let mut has_build_phases = false;
        for raw_line in prof.as_str().lines() {
            let line = raw_line.trim();
            if let Some(rest) = line.strip_prefix("build phases") {
                has_build_phases = true;
                for key in ["front", "walk", "verify", "lto", "assemble", "link", "io", "launcher"] {
                    if let Some(ms) = parse_kv_ms(rest, key)
                        && ms > 0.0
                    {
                        let cpu = lookup_cpu_or_default(&phase_cpu, key, ms, beside_cpu_total);
                        let leak = lto_cold_fast_leak && key == "lto";
                        push_or_update_span(&mut spans, key, "build", ms, cpu, leak, alloc);
                    }
                }
            } else if let Some(rest) = line.strip_prefix("lto phases") {
                for key in ["bfs", "pgo", "inline", "prep", "emit"] {
                    if let Some(ms) = parse_kv_ms(rest, key)
                        && ms > 0.0
                    {
                        if include_subphases || !has_build_phases {
                            let mut name = UnmanagedString::from_str_in(alloc, "lto.");
                            name.push_str(alloc, key);
                            let leak = lto_cold_fast_leak && key == "emit";
                            let cpu = lookup_cpu_or_default(&phase_cpu, key, ms, 0.0);
                            push_or_update_span(&mut spans, name.as_str(), "lto", ms, cpu, leak, alloc);
                            name.free(alloc);
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("link phases") {
                if include_subphases {
                    for key in [
                        "assemble", "eh_room", "order", "fold", "reloc", "fixups", "eh", "write",
                        "uuid", "sign", "io",
                    ] {
                        if let Some(ms) = parse_kv_ms(rest, key)
                            && ms > 0.0
                        {
                            let mut name = UnmanagedString::from_str_in(alloc, "link.");
                            name.push_str(alloc, key);
                            push_or_update_span(&mut spans, name.as_str(), "link", ms, ms, false, alloc);
                            name.free(alloc);
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("run phases") {
                for (key, label) in [
                    ("pre_front_ms", "run.pre_front"),
                    ("jit_loop_ms", "run.jit_loop"),
                    ("post_boot_image_ms", "run.post_boot_image"),
                ] {
                    if let Some(ms) = parse_kv_u64(rest, key).map(|v| v as f64)
                        && ms > 0.0
                    {
                        let leak = jit_cold_fast_leak && key == "jit_loop_ms";
                        push_or_update_span(&mut spans, label, "run", ms, ms, leak, alloc);
                    }
                }
            } else if let Some(rest) = line.strip_prefix("run jit") {
                if include_subphases {
                    for (key, label) in [
                        ("make_ms", "jit.make"),
                        ("verify_ms", "jit.verify"),
                        ("serve_ms", "jit.serve"),
                    ] {
                        if let Some(ms) = parse_kv_u64(rest, key).map(|v| v as f64)
                            && ms > 0.0
                        {
                            let leak = jit_cold_fast_leak && key == "make_ms";
                            push_or_update_span(&mut spans, label, "jit", ms, ms, leak, alloc);
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("phases ") {
                parse_main_phases_line(
                    rest,
                    &phase_cpu,
                    beside_cpu_total,
                    lto_cold_fast_leak,
                    &mut spans,
                    alloc,
                );
            }
        }

        phase_cpu.free_elements_with(alloc);
    }

    if let Some(start) = telemetry.start_txt.as_ref() {
        for raw_line in start.as_str().lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some((k, v)) = line.split_once('=')
                && let Some(ms) = parse_duration_ms(v.trim())
                && ms > 0.0
            {
                let mut name = UnmanagedString::from_str_in(alloc, "start.");
                name.push_str(alloc, k.trim());
                push_or_update_span(&mut spans, name.as_str(), "start", ms, ms, false, alloc);
                name.free(alloc);
            }
        }
    }

    spans
}

fn parse_main_phases_line<'id, A: Allocator>(
    rest: &str,
    phase_cpu: &UnmanagedVec<'id, PhaseCpuEntry<'id>>,
    beside_cpu_total: f64,
    lto_cold_fast_leak: bool,
    spans: &mut UnmanagedVec<'id, ParsedSpan<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) {
    // Strip trailing `(ns; ...)` note.
    let body = rest.split('(').next().unwrap_or(rest);
    for seg in body.split('·') {
        let s = seg.trim();
        if s.is_empty() || s.starts_with("in main ") || s.contains("unknown") {
            continue;
        }
        // Last whitespace-separated token is nanoseconds.
        let Some((name_part, num_part)) = s.rsplit_once(' ') else { continue };
        let name = name_part.trim();
        let Some(ns) = parse_u64_strict(num_part.trim()) else { continue };
        if ns == 0 || name.is_empty() {
            continue;
        }
        let wall_ms = (ns as f64) / 1_000_000.0;
        let cpu_ms = lookup_cpu_or_default(phase_cpu, name, wall_ms, beside_cpu_total);
        let leak = lto_cold_fast_leak && (name.contains("lto") || name.contains("emit"));
        push_or_update_span(spans, name, "phase", wall_ms, cpu_ms, leak, alloc);
    }
}

fn push_or_update_span<'id, A: Allocator>(
    spans: &mut UnmanagedVec<'id, ParsedSpan<'id>>,
    phase: &str,
    group: &str,
    wall_ms: f64,
    cpu_ms: f64,
    cold_fast_leak: bool,
    alloc: &BrandedAlloc<'id, A>,
) {
    for sp in spans.as_mut_slice() {
        if sp.phase.as_str() == phase {
            sp.wall_ms = sp.wall_ms.max(wall_ms);
            sp.cpu_ms = sp.cpu_ms.max(cpu_ms);
            sp.cold_fast_leak |= cold_fast_leak;
            return;
        }
    }
    spans.push(
        alloc,
        ParsedSpan {
            phase: UnmanagedString::from_str_in(alloc, phase),
            group: UnmanagedString::from_str_in(alloc, group),
            wall_ms,
            cpu_ms,
            cold_fast_leak,
        },
    );
}

fn lookup_cpu_or_default(
    phase_cpu: &UnmanagedVec<'_, PhaseCpuEntry<'_>>,
    phase: &str,
    wall_ms: f64,
    beside_cpu_total: f64,
) -> f64 {
    for entry in phase_cpu.iter() {
        if entry.name.as_str() == phase {
            return entry.cpu_ms;
        }
    }
    if beside_cpu_total > 0.0
        && contains_any(phase, &["check", "bodies", "build", "lto", "emit", "walk"])
    {
        return wall_ms + beside_cpu_total;
    }
    wall_ms
}

fn parse_meter_cpu_ms(metrics: &str) -> f64 {
    let mut total = 0.0_f64;
    let mut prev: Option<&str> = None;
    for tok in metrics.split_whitespace() {
        let clean = tok.trim_matches(|c: char| matches!(c, ',' | ';' | '(' | ')' | '·'));
        if matches!(prev, Some("user" | "sys"))
            && let Some(ms) = parse_duration_ms(clean)
        {
            total += ms;
        }
        prev = Some(clean);
    }
    total
}

fn parse_duration_ms(tok: &str) -> Option<f64> {
    if let Some(s) = tok.strip_suffix("ns") {
        parse_f64_plain(s).map(|v| v / 1_000_000.0)
    } else if let Some(s) = tok.strip_suffix("us").or_else(|| tok.strip_suffix("µs")) {
        parse_f64_plain(s).map(|v| v / 1_000.0)
    } else if let Some(s) = tok.strip_suffix("ms") {
        parse_f64_plain(s)
    } else if let Some(s) = tok.strip_suffix('s') {
        parse_f64_plain(s).map(|v| v * 1_000.0)
    } else {
        None
    }
}

fn parse_kv_ms(line: &str, key: &str) -> Option<f64> {
    let raw = find_kv_value(line, key)?;
    let num = raw.strip_suffix("ms").unwrap_or(raw);
    parse_f64_plain(num)
}

fn parse_kv_u64(line: &str, key: &str) -> Option<u64> {
    let raw = find_kv_value(line, key)?;
    let num = raw.split('/').next().unwrap_or(raw);
    parse_u64_strict(num)
}

fn find_kv_value<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    for tok in line.split_whitespace() {
        let clean = tok.trim_matches(|c: char| matches!(c, '(' | ')' | ',' | ';'));
        if let Some((k, v)) = clean.split_once('=')
            && k == key
        {
            return Some(v);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// KPI Ledger (`runs.kpis(...)`) & BOCPD Changepoints + Pearl Stratification
// ---------------------------------------------------------------------------

/// Parse layered `tools/orc/kpis.tab` + `~/.blaze/orc/kpis.tab` into a typed [`TableValue`],
/// optionally filtering by `crate_filter` (`-`/`_` normalized so `"blaze-cli"` matches `blaze_cli`).
pub fn parse_kpis_table<'id, A: Allocator + Clone>(
    ledger: &KpiLedger<'id>,
    crate_filter: Option<&str>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TableValue<'id>, UnmanagedString<'id>> {
    let cols = [
        "revision_id",
        "crate",
        "cold_ms",
        "warm_ms",
        "inc_ms",
        "rss_mb",
        "binary_bytes",
        "fsyncs",
        "inlines",
        "parallelism",
        "brier_score",
        "cores",
        "cpu_load_milli",
        "warm_vs_cold",
        "thermal",
        "stratum",
        "ts_epoch_s",
    ];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }
    let mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>> = UnmanagedVec::new();

    for source in [ledger.repo_tab.as_ref(), ledger.local_tab.as_ref()].into_iter().flatten() {
        let trimmed = source.as_str().trim();
        if trimmed.is_empty() {
            continue;
        }
        let raw_alloc = alloc.alloc().clone();
        let erased = Erased::new(&raw_alloc);
        let tab_alloc: Alloc<'_> = erased.handle();
        let parsed = match blaze_tab::read(trimmed.as_bytes(), blaze_tab::Limits::SHIPPED, tab_alloc) {
            Ok(v) => v,
            Err(_) => {
                columns.free_elements_with(alloc);
                free_rows(rows, alloc);
                return Err(UnmanagedString::from_str_in(
                    alloc,
                    "failed to parse KPI ledger `kpis.tab` as valid blaze-tab",
                ));
            }
        };
        let Value::List(entries) = &parsed else {
            columns.free_elements_with(alloc);
            free_rows(rows, alloc);
            return Err(UnmanagedString::from_str_in(
                alloc,
                "KPI ledger `kpis.tab` must decode to a list of row maps",
            ));
        };
        for item in entries.iter() {
            let Value::Map(map) = item else { continue };
            let crate_name = map_str(map, "crate").unwrap_or("");
            if let Some(want) = crate_filter
                && !ident_eq_norm(crate_name, want)
            {
                continue;
            }
            let rev = map_str(map, "revision_id").unwrap_or("");
            let cold_ms = map_f64(map, "cold_ms").unwrap_or(0.0);
            let warm_ms = map_f64(map, "warm_ms").unwrap_or(0.0);
            let inc_ms = map_f64(map, "inc_ms").unwrap_or(0.0);
            let rss_mb = map_f64(map, "rss_mb").unwrap_or(0.0);
            let binary_bytes = map_i64(map, "binary_bytes").unwrap_or(0);
            let fsyncs = map_i64(map, "fsyncs").unwrap_or(0);
            let inlines = map_i64(map, "inlines").unwrap_or(0);
            let parallelism = map_f64(map, "parallelism").unwrap_or(0.0);
            let brier_score = map_f64(map, "brier_score").unwrap_or(0.0);
            let cores = map_i64(map, "cores").unwrap_or(16);
            let cpu_load_milli = map_i64(map, "cpu_load_milli").unwrap_or(0);
            let warm_vs_cold = map_str(map, "warm_vs_cold").unwrap_or("unknown");
            let thermal = map_str(map, "thermal").unwrap_or("nominal");
            let ts_epoch_s = map_i64(map, "ts_epoch_s").unwrap_or(0);

            let stratum = format_stratum_in(warm_vs_cold, cores, cpu_load_milli, alloc);

            let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
            row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, rev)));
            row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, crate_name)));
            row.push(alloc, CellValue::Float(round2(cold_ms)));
            row.push(alloc, CellValue::Float(round2(warm_ms)));
            row.push(alloc, CellValue::Float(round2(inc_ms)));
            row.push(alloc, CellValue::Float(round2(rss_mb)));
            row.push(alloc, CellValue::Int(binary_bytes));
            row.push(alloc, CellValue::Int(fsyncs));
            row.push(alloc, CellValue::Int(inlines));
            row.push(alloc, CellValue::Float(round2(parallelism)));
            row.push(alloc, CellValue::Float(round3(brier_score)));
            row.push(alloc, CellValue::Int(cores));
            row.push(alloc, CellValue::Int(cpu_load_milli));
            row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, warm_vs_cold)));
            row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, thermal)));
            row.push(alloc, CellValue::Text(stratum));
            row.push(alloc, CellValue::Int(ts_epoch_s));
            rows.push(alloc, row);
        }
    }

    let mut tbl = TableValue::new(columns, rows);
    tbl.push_plan_step("Scan(runs.kpis, cols=17)", alloc);
    Ok(tbl)
}

#[derive(Clone, Copy)]
struct NigParams {
    mu: f64,
    kappa: f64,
    alpha: f64,
    beta: f64,
}

impl NigParams {
    const PRIOR: Self = Self {
        mu: 0.0,
        kappa: BOCPD_KAPPA0,
        alpha: BOCPD_ALPHA0,
        beta: BOCPD_BETA0,
    };

    fn predictive_log_pdf(self, x: f64) -> f64 {
        let nu = 2.0 * self.alpha;
        let var = (self.beta * (self.kappa + 1.0)) / (self.alpha * self.kappa).max(1e-12);
        let scale = no_std_sqrt(var.max(1e-12));
        student_t_log_pdf(x, nu, self.mu, scale)
    }

    fn update(self, x: f64) -> Self {
        let kappa_n = self.kappa + 1.0;
        let mu_n = (self.kappa * self.mu + x) / kappa_n;
        let alpha_n = self.alpha + 0.5;
        let diff = x - self.mu;
        let beta_n = self.beta + (self.kappa * diff * diff) / (2.0 * kappa_n);
        Self { mu: mu_n, kappa: kappa_n, alpha: alpha_n, beta: beta_n }
    }
}

/// Run Adams–MacKay (2007) NIG Student-t BOCPD changepoint detection + Pearl back-door confounder
/// stratification on a KPI [`TableValue`].
pub fn detect_changepoints_table<'id, A: Allocator>(
    tb: &TableValue<'id>,
    metric_opt: Option<&str>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TableValue<'id>, UnmanagedString<'id>> {
    let metric = metric_opt.unwrap_or("cold_ms");
    let Some(val_idx) = tb.col_index(metric) else {
        let mut msg = UnmanagedString::from_str_in(alloc, "`.changepoints`: unknown metric column `");
        msg.push_str(alloc, metric);
        msg.push(alloc, '`');
        return Err(msg);
    };
    let rev_idx = tb.col_index("revision_id");
    let crate_idx = tb.col_index("crate");
    let stratum_idx = tb.col_index("stratum");

    let n = tb.rows.len();
    let mut values = UnmanagedVec::with_capacity_in(alloc, n);
    for r in tb.rows.iter() {
        values.push(alloc, finite_or(cell_as_f64(r.as_slice().get(val_idx)).unwrap_or(0.0), 0.0));
    }

    let (mu_init, sigma_init) = baseline_scale(values.as_slice());

    let mut run_probs = UnmanagedVec::with_capacity_in(alloc, 1);
    run_probs.push(alloc, 1.0_f64);
    let mut params = UnmanagedVec::with_capacity_in(alloc, 1);
    params.push(alloc, NigParams::PRIOR);

    let mut run_posteriors: UnmanagedVec<'id, UnmanagedVec<'id, f64>> =
        UnmanagedVec::with_capacity_in(alloc, n);
    let mut map_lengths = UnmanagedVec::with_capacity_in(alloc, n);

    for &raw_x in values.iter() {
        let z = (raw_x - mu_init) / sigma_init;
        let mut log_preds = UnmanagedVec::with_capacity_in(alloc, params.len());
        let mut max_lp = f64::NEG_INFINITY;
        for p in params.iter() {
            let lp = p.predictive_log_pdf(z);
            if lp > max_lp {
                max_lp = lp;
            }
            log_preds.push(alloc, lp);
        }

        let mut growth = UnmanagedVec::with_capacity_in(alloc, run_probs.len() + 1);
        growth.push(alloc, 0.0_f64);
        let mut cp_mass = 0.0_f64;
        for (r, (&prob, &lp)) in run_probs.iter().zip(log_preds.iter()).enumerate() {
            let pred = no_std_exp(lp - max_lp);
            let joint = prob * pred;
            cp_mass += joint * BOCPD_HAZARD;
            if r + 1 < BOCPD_MAX_RUN_LEN {
                growth.push(alloc, joint * (1.0 - BOCPD_HAZARD));
            }
        }
        log_preds.free(alloc);
        growth.as_mut_slice()[0] = cp_mass;

        let mut norm = 0.0_f64;
        for &g in growth.iter() {
            norm += g;
        }
        if norm > 0.0 && norm.is_finite() {
            for g in growth.as_mut_slice() {
                *g /= norm;
            }
        } else {
            for g in growth.as_mut_slice() {
                *g = 0.0;
            }
            growth.as_mut_slice()[0] = 1.0;
        }

        let mut map_rl = 0usize;
        let mut best_p = -1.0_f64;
        for (idx, &p) in growth.iter().enumerate() {
            if p.total_cmp(&best_p) == Ordering::Greater {
                best_p = p;
                map_rl = idx;
            }
        }
        map_lengths.push(alloc, map_rl);

        let mut post_copy = UnmanagedVec::with_capacity_in(alloc, growth.len());
        for &g in growth.iter() {
            post_copy.push(alloc, g);
        }
        run_posteriors.push(alloc, post_copy);

        let mut next_params = UnmanagedVec::with_capacity_in(alloc, growth.len());
        next_params.push(alloc, NigParams::PRIOR);
        let keep_p = params.len().min(BOCPD_MAX_RUN_LEN - 1);
        for p in &params.as_slice()[..keep_p] {
            next_params.push(alloc, p.update(z));
        }
        run_probs.free(alloc);
        params.free(alloc);
        run_probs = growth;
        params = next_params;
    }
    run_probs.free(alloc);
    params.free(alloc);

    // 0..=3 step lookahead confirmation + local peak suppression.
    let mut p_cps = UnmanagedVec::with_capacity_in(alloc, n);
    let mut raw_alerts = UnmanagedVec::new();
    for c in 0..n {
        let mut p_cp = 0.0_f64;
        if c > 0 {
            for k in 0..=3 {
                if let Some(post) = run_posteriors.as_slice().get(c + k)
                    && let Some(&mass) = post.as_slice().get(k)
                    && mass > p_cp
                {
                    p_cp = mass;
                }
            }
        }
        let clamped = finite_or(p_cp.clamp(0.0, 1.0), 0.0);
        p_cps.push(alloc, clamped);
        if c > 0 && clamped >= BOCPD_ALERT_THRESHOLD {
            raw_alerts.push(alloc, c);
        }
    }

    let mut peaks = UnmanagedVec::new();
    for &idx in raw_alerts.iter() {
        let is_peak = !raw_alerts.iter().any(|&other| {
            other != idx && other.abs_diff(idx) <= 2 && p_cps[other] > p_cps[idx]
        });
        if is_peak {
            peaks.push(alloc, idx);
        }
    }
    raw_alerts.free(alloc);

    // Build output table with Pearl back-door confounder stratification per row.
    let cols = [
        "index",
        "revision_id",
        "crate",
        "metric",
        "value",
        "map_run_length",
        "p_changepoint",
        "alert",
        "stratum",
        "raw_delta",
        "adjusted_delta",
        "confounded",
    ];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }

    let mut rows = UnmanagedVec::with_capacity_in(alloc, n);
    for i in 0..n {
        let rev = rev_idx
            .and_then(|ci| match tb.rows[i].as_slice().get(ci) {
                Some(CellValue::Text(s)) => Some(s.as_str()),
                _ => None,
            })
            .unwrap_or("");
        let krate = crate_idx
            .and_then(|ci| match tb.rows[i].as_slice().get(ci) {
                Some(CellValue::Text(s)) => Some(s.as_str()),
                _ => None,
            })
            .unwrap_or("");
        let stratum = stratum_idx
            .and_then(|ci| match tb.rows[i].as_slice().get(ci) {
                Some(CellValue::Text(s)) => Some(s.as_str()),
                _ => None,
            })
            .unwrap_or("default");

        let is_alert = peaks.iter().any(|&p| p == i);
        let (raw_delta, adjusted_delta, confounded) = if i > 0 {
            pearl_backdoor_split(tb, values.as_slice(), stratum_idx, i, alloc)
        } else {
            (0.0, 0.0, false)
        };

        let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
        row.push(alloc, CellValue::Int(i as i64));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, rev)));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, krate)));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, metric)));
        row.push(alloc, CellValue::Float(round2(values[i])));
        row.push(alloc, CellValue::Int(map_lengths[i] as i64));
        row.push(alloc, CellValue::Float(round3(p_cps[i])));
        row.push(alloc, CellValue::Bool(is_alert));
        row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, stratum)));
        row.push(alloc, CellValue::Float(round2(raw_delta)));
        row.push(alloc, CellValue::Float(round2(adjusted_delta)));
        row.push(alloc, CellValue::Bool(confounded));
        rows.push(alloc, row);
    }

    peaks.free(alloc);
    p_cps.free(alloc);
    map_lengths.free(alloc);
    while let Some(post) = run_posteriors.pop() {
        post.free(alloc);
    }
    run_posteriors.free(alloc);
    values.free(alloc);

    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb, alloc);
    out.push_plan_step("BocpdChangepoints(NIG+PearlBackdoor)", alloc);
    Ok(out)
}

/// Pearl back-door adjustment comparing pre-split `[0..split]` vs post-split `[split..n]`
/// stratified by `(warm_vs_cold, cores, cpu_load_bucket)`.
fn pearl_backdoor_split<'id, A: Allocator>(
    tb: &TableValue<'id>,
    values: &[f64],
    stratum_idx: Option<usize>,
    split: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> (f64, f64, bool) {
    let n = values.len();
    if split == 0 || split >= n {
        return (0.0, 0.0, false);
    }
    let mean_a = mean_slice(&values[..split]);
    let mean_b = mean_slice(&values[split..]);
    let raw_diff = mean_b - mean_a;

    // Collect distinct strata strings (borrowed from `tb`).
    let mut strata: UnmanagedVec<'id, &str> = UnmanagedVec::new();
    for i in 0..n {
        let s = stratum_idx
            .and_then(|ci| match tb.rows[i].as_slice().get(ci) {
                Some(CellValue::Text(t)) => Some(t.as_str()),
                _ => None,
            })
            .unwrap_or("default");
        if !strata.iter().any(|&e| e == s) {
            strata.push(alloc, s);
        }
    }

    let mut total_shared = 0usize;
    let mut weighted_sum = 0.0_f64;
    let mut shared_count = 0usize;
    for &st in strata.iter() {
        let (mut sa, mut ca) = (0.0_f64, 0usize);
        let (mut sb, mut cb) = (0.0_f64, 0usize);
        for i in 0..n {
            let s = stratum_idx
                .and_then(|ci| match tb.rows[i].as_slice().get(ci) {
                    Some(CellValue::Text(t)) => Some(t.as_str()),
                    _ => None,
                })
                .unwrap_or("default");
            if s != st {
                continue;
            }
            if i < split {
                sa += values[i];
                ca += 1;
            } else {
                sb += values[i];
                cb += 1;
            }
        }
        if ca > 0 && cb > 0 {
            let ma = sa / (ca as f64);
            let mb = sb / (cb as f64);
            let cnt = ca + cb;
            weighted_sum += (cnt as f64) * (mb - ma);
            total_shared += cnt;
            shared_count += 1;
        }
    }
    strata.free(alloc);

    let adjusted_diff = if total_shared > 0 {
        weighted_sum / (total_shared as f64)
    } else {
        0.0
    };
    let scale = mean_a.abs().max(1.0);
    let gap = (raw_diff - adjusted_diff).abs();
    let confounded = if shared_count == 0 {
        true
    } else {
        gap > 0.08 * scale
            && (raw_diff.abs() > 2.0 * adjusted_diff.abs() || raw_diff * adjusted_diff < 0.0)
    };
    (finite_or(raw_diff, 0.0), finite_or(adjusted_diff, 0.0), confounded)
}

fn baseline_scale(values: &[f64]) -> (f64, f64) {
    let prefix_len = values.len().min(10).max(1);
    let prefix = &values[..prefix_len];
    let mean = mean_slice(prefix);
    let mut sum_sq = 0.0_f64;
    for &v in prefix {
        let d = v - mean;
        sum_sq += d * d;
    }
    let var = if prefix_len > 1 { sum_sq / ((prefix_len - 1) as f64) } else { 0.0 };
    let std = no_std_sqrt(var.max(0.0));
    let floor = (mean.abs() * 0.02).max(1e-3);
    (mean, std.max(floor))
}

// ---------------------------------------------------------------------------
// Interleaved A/B Causal Analysis (`runs.ab(...)`)
// ---------------------------------------------------------------------------

/// Evaluate paired interleaved A/B timing observations using exact Normal-Normal unit-information
/// Bayes Factor `BF10`, Hodges–Lehmann median shift, 95% credible interval, and verdict.
pub fn analyze_ab_table<'id, A: Allocator>(
    req: &AbRequest<'id>,
    samples: &[AbPairObs],
    alloc: &BrandedAlloc<'id, A>,
) -> TableValue<'id> {
    let cols = [
        "rev_a",
        "rev_b",
        "cmd",
        "pairs",
        "schedule",
        "mean_a_ms",
        "mean_b_ms",
        "mean_shift_ms",
        "hodges_lehmann_ms",
        "ci95_low_ms",
        "ci95_high_ms",
        "bayes_factor_10",
        "verdict",
    ];
    let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
    for c in cols {
        columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
    }

    let n = samples.len();
    let mut schedule = UnmanagedString::new();
    let mut a_vals = UnmanagedVec::with_capacity_in(alloc, n);
    let mut b_vals = UnmanagedVec::with_capacity_in(alloc, n);
    let mut diffs = UnmanagedVec::with_capacity_in(alloc, n);
    for (i, s) in samples.iter().enumerate() {
        if i > 0 {
            schedule.push(alloc, ',');
        }
        push_i64(&mut schedule, alloc, s.pair_index as i64);
        schedule.push_str(alloc, if s.order_ab { ":AB" } else { ":BA" });
        let a = finite_or(s.a_wall_ms, 0.0);
        let b = finite_or(s.b_wall_ms, 0.0);
        a_vals.push(alloc, a);
        b_vals.push(alloc, b);
        diffs.push(alloc, b - a);
    }

    let mean_a = mean_slice(a_vals.as_slice());
    let mean_b = mean_slice(b_vals.as_slice());
    let mean_shift = mean_slice(diffs.as_slice());
    let hl = hodges_lehmann_in(diffs.as_slice(), alloc);

    let (bf10, ci_lo, ci_hi) = if n == 0 {
        (1.0, 0.0, 0.0)
    } else {
        let nf = n as f64;
        let mut sq = 0.0_f64;
        for &d in diffs.iter() {
            let delta = d - mean_shift;
            sq += delta * delta;
        }
        let variance = if n > 1 { sq / (nf - 1.0) } else { 0.0 };
        let sd = no_std_sqrt(variance.max(0.0));
        if sd <= 1e-9 && mean_shift.abs() <= 1e-9 {
            (1.0 / no_std_sqrt(1.0 + nf), 0.0, 0.0)
        } else {
            let eff_sd = sd.max(0.5);
            let se = eff_sd / no_std_sqrt(nf);
            let se2 = se * se;
            let tau2 = eff_sd * eff_sd;
            let weight = tau2 / (se2 + tau2);
            let t2 = (mean_shift / se) * (mean_shift / se);
            let log_bf10 = 0.5 * no_std_ln(se2 / (se2 + tau2)) + 0.5 * t2 * weight;
            let bf = no_std_exp(log_bf10.clamp(-40.0, 40.0));
            let post_mean = weight * mean_shift;
            let post_sd = no_std_sqrt(weight) * se;
            (bf, post_mean - 1.96 * post_sd, post_mean + 1.96 * post_sd)
        }
    };

    let verdict = if bf10 >= 10.0 && hl > 0.0 {
        "CausalRegression"
    } else if bf10 >= 10.0 && hl < 0.0 {
        "CausalSpeedup"
    } else {
        "Inconclusive"
    };

    a_vals.free(alloc);
    b_vals.free(alloc);
    diffs.free(alloc);

    let mut rows = UnmanagedVec::with_capacity_in(alloc, 1);
    let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
    row.push(alloc, CellValue::Text(req.rev_a.clone_in(alloc)));
    row.push(alloc, CellValue::Text(req.rev_b.clone_in(alloc)));
    row.push(alloc, CellValue::Text(req.cmd.clone_in(alloc)));
    row.push(alloc, CellValue::Int(n as i64));
    row.push(alloc, CellValue::Text(schedule));
    row.push(alloc, CellValue::Float(round2(mean_a)));
    row.push(alloc, CellValue::Float(round2(mean_b)));
    row.push(alloc, CellValue::Float(round2(mean_shift)));
    row.push(alloc, CellValue::Float(round2(hl)));
    row.push(alloc, CellValue::Float(round2(ci_lo)));
    row.push(alloc, CellValue::Float(round2(ci_hi)));
    row.push(alloc, CellValue::Float(round2(bf10)));
    row.push(alloc, CellValue::Text(UnmanagedString::from_str_in(alloc, verdict)));
    rows.push(alloc, row);

    let mut tbl = TableValue::new(columns, rows);
    tbl.push_plan_step("InterleavedAB(BF10+HodgesLehmann)", alloc);
    tbl
}

fn hodges_lehmann_in<'id, A: Allocator>(diffs: &[f64], alloc: &BrandedAlloc<'id, A>) -> f64 {
    if diffs.is_empty() {
        return 0.0;
    }
    let mut walsh = UnmanagedVec::with_capacity_in(alloc, diffs.len() * (diffs.len() + 1) / 2);
    for (i, &di) in diffs.iter().enumerate() {
        for &dj in &diffs[i..] {
            walsh.push(alloc, 0.5 * (di + dj));
        }
    }
    walsh.as_mut_slice().sort_unstable_by(f64::total_cmp);
    let mid = walsh.len() / 2;
    let out = if walsh.len() % 2 == 1 {
        walsh[mid]
    } else {
        0.5 * (walsh[mid - 1] + walsh[mid])
    };
    walsh.free(alloc);
    out
}

// ---------------------------------------------------------------------------
// Pure `#![no_std]` Deterministic IEEE-754 Math Helpers (0 unsafe, 0 std)
// ---------------------------------------------------------------------------

#[inline]
fn finite_or(v: f64, fallback: f64) -> f64 {
    if v.is_finite() { v } else { fallback }
}

fn mean_slice(xs: &[f64]) -> f64 {
    if xs.is_empty() {
        return 0.0;
    }
    let mut sum = 0.0_f64;
    for &x in xs {
        sum += x;
    }
    sum / (xs.len() as f64)
}

#[inline]
fn round2(v: f64) -> f64 {
    if !v.is_finite() {
        return 0.0;
    }
    let scaled = v * 100.0;
    if scaled.abs() > 1e15 {
        return v;
    }
    let rounded = if scaled >= 0.0 {
        (scaled + 0.5) as i64 as f64
    } else {
        (scaled - 0.5) as i64 as f64
    };
    rounded / 100.0
}

#[inline]
fn round3(v: f64) -> f64 {
    if !v.is_finite() {
        return 0.0;
    }
    let scaled = v * 1000.0;
    if scaled.abs() > 1e15 {
        return v;
    }
    let rounded = if scaled >= 0.0 {
        (scaled + 0.5) as i64 as f64
    } else {
        (scaled - 0.5) as i64 as f64
    };
    rounded / 1000.0
}

/// Pure `#![no_std]` IEEE-754 square root via bit-level initial guess + 6 Newton-Raphson steps.
fn no_std_sqrt(x: f64) -> f64 {
    if x <= 0.0 || !x.is_finite() {
        return if x == 0.0 { 0.0 } else { f64::NAN };
    }
    let mut y = f64::from_bits((x.to_bits() >> 1) + (0x3ff0_0000_0000_0000 >> 1));
    for _ in 0..6 {
        y = 0.5 * (y + x / y);
    }
    y
}

/// Pure `#![no_std]` natural logarithm via exponent extraction + rapid-converging atanh series.
fn no_std_ln(x: f64) -> f64 {
    if x <= 0.0 || !x.is_finite() {
        return f64::NEG_INFINITY;
    }
    let bits = x.to_bits();
    let mut e = ((bits >> 52) & 0x7ff) as i32 - 1023;
    let mut m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    if m > core::f64::consts::SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    let mut term = t;
    let mut sum = t;
    let mut k = 3.0_f64;
    while k <= 21.0 {
        term *= t2;
        sum += term / k;
        k += 2.0;
    }
    2.0 * sum + (e as f64) * LN_2
}

/// Pure `#![no_std]` exponential via range reduction `x = k*ln(2) + r` + degree-14 Taylor series.
fn no_std_exp(x: f64) -> f64 {
    if !x.is_finite() {
        return if x > 0.0 { f64::INFINITY } else { 0.0 };
    }
    let xc = x.clamp(-700.0, 700.0);
    let kf = xc / LN_2;
    let k = if kf >= 0.0 { (kf + 0.5) as i32 } else { (kf - 0.5) as i32 };
    let r = xc - (k as f64) * LN_2;
    let mut term = 1.0_f64;
    let mut sum = 1.0_f64;
    for i in 1..=14 {
        term *= r / (i as f64);
        sum += term;
    }
    let pow2 = f64::from_bits(((k + 1023) as u64) << 52);
    sum * pow2
}

/// Lanczos approximation for `ln(Gamma(z))` (`z > 0`), ~1e-14 precision, 0 `unsafe`.
fn ln_gamma(z: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    let z = z.max(1e-9);
    let zm1 = z - 1.0;
    let mut x = COEFFS[0];
    for (i, &c) in COEFFS.iter().enumerate().skip(1) {
        x += c / (zm1 + i as f64);
    }
    let t = zm1 + 7.5;
    0.5 * no_std_ln(2.0 * PI) + (zm1 + 0.5) * no_std_ln(t) - t + no_std_ln(x)
}

fn student_t_log_pdf(x: f64, nu: f64, mu: f64, scale: f64) -> f64 {
    let z = (x - mu) / scale;
    ln_gamma(0.5 * (nu + 1.0))
        - ln_gamma(0.5 * nu)
        - 0.5 * no_std_ln(nu * PI)
        - no_std_ln(scale)
        - 0.5 * (nu + 1.0) * no_std_ln(1.0 + (z * z) / nu)
}

// ---------------------------------------------------------------------------
// Parsing & Cell Helpers
// ---------------------------------------------------------------------------

fn cell_as_f64(cell: Option<&CellValue<'_>>) -> Option<f64> {
    match cell? {
        CellValue::Int(n) => Some(*n as f64),
        CellValue::Float(f) => Some(*f),
        _ => None,
    }
}

fn ident_eq_norm(a: &str, b: &str) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.bytes().zip(b.bytes()).all(|(x, y)| {
        let nx = if x == b'-' { b'_' } else { x };
        let ny = if y == b'-' { b'_' } else { y };
        nx == ny
    })
}

fn format_stratum_in<'id, A: Allocator>(
    warm_vs_cold: &str,
    cores: i64,
    cpu_load_milli: i64,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let bucket = if cpu_load_milli < 250 {
        "idle"
    } else if cpu_load_milli < 750 {
        "moderate"
    } else {
        "heavy"
    };
    let mut s = UnmanagedString::from_str_in(alloc, warm_vs_cold);
    s.push_str(alloc, ":c");
    push_i64(&mut s, alloc, cores);
    s.push(alloc, ':');
    s.push_str(alloc, bucket);
    s
}

fn map_str<'a, A: Allocator>(map: &'a blaze_data::Map<A>, key: &str) -> Option<&'a str> {
    match map.get(key)? {
        Value::Text(s) => Some(s.as_str()),
        _ => None,
    }
}

fn map_f64<A: Allocator>(map: &blaze_data::Map<A>, key: &str) -> Option<f64> {
    match map.get(key)? {
        Value::Float(f) => Some(*f),
        Value::Int(n) => n.as_i64().map(|v| v as f64),
        _ => None,
    }
}

fn map_i64<A: Allocator>(map: &blaze_data::Map<A>, key: &str) -> Option<i64> {
    match map.get(key)? {
        Value::Int(n) => n.as_i64(),
        Value::Float(f) => Some(*f as i64),
        _ => None,
    }
}

fn parse_u64_strict(s: &str) -> Option<u64> {
    if s.is_empty() {
        return None;
    }
    let mut acc = 0u64;
    let mut any = false;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        any = true;
        acc = acc.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    any.then_some(acc)
}

fn parse_f64_plain(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    let (neg, body) = if let Some(r) = trimmed.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = trimmed.strip_prefix('+') {
        (false, r)
    } else {
        (false, trimmed)
    };
    let mut int_part = 0.0_f64;
    let mut frac_part = 0.0_f64;
    let mut frac_div = 1.0_f64;
    let mut in_frac = false;
    let mut any = false;
    for b in body.bytes() {
        if b == b'_' {
            continue;
        }
        if b == b'.' && !in_frac {
            in_frac = true;
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        any = true;
        let d = f64::from(b - b'0');
        if in_frac {
            frac_div *= 10.0;
            frac_part += d / frac_div;
        } else {
            int_part = int_part * 10.0 + d;
        }
    }
    if !any {
        return None;
    }
    let val = int_part + frac_part;
    Some(if neg { -val } else { val })
}

fn free_rows<'id, A: Allocator>(
    mut rows: UnmanagedVec<'id, UnmanagedVec<'id, CellValue<'id>>>,
    alloc: &BrandedAlloc<'id, A>,
) {
    while let Some(r) = rows.pop() {
        r.free_elements_with(alloc);
    }
    rows.free(alloc);
}
