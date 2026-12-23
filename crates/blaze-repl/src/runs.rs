//! Pure `#![no_std]` sans-IO telemetry & causal analytics core powering `runs.*` in `blaze-repl`:
//! - `.blaze/profile.txt` & `.blaze/start.txt` phase/span parsing (`runs.last()`, `runs.spans()`)
//! - Ranked Amdahl + metal-floor hill-climbing bottleneck analysis (`.bottlenecks()`)
//! - Layered `tools/orc/kpis.tab` + local `orc/kpis.tab` KPI ledger (`runs.kpis(...)`)
//! - Adams–MacKay (2007) NIG Student-t BOCPD changepoint detection + Pearl back-door confounder
//!   stratification (`.changepoints(...)`)
//! - Interleaved randomized A/B causal inference with Normal-Normal unit-information Bayes Factor
//!   `BF10`, Hodges–Lehmann median shift, and 95% credible interval (`runs.ab(...)`)
//!
//! Compact buffers use the caller's allocation capability for growth and teardown.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::f64::consts::{LN_2, PI};

use blaze_data::{Int, Value};
use blaze_own::cap::{BTreeMap, CompactString, CompactVec};
use blaze_own::{Alloc, DropWith};

use crate::pipeline_data::{CellValue, TableValue, push_i64, sort_linear_by, trunc_i64};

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
pub struct RunTelemetry {
    pub profile_txt: Option<CompactString>,
    pub start_txt: Option<CompactString>,
    pub logical_cores: u32,
}

impl RunTelemetry {
    pub const fn empty(logical_cores: u32) -> Self {
        Self { profile_txt: None, start_txt: None, logical_cores }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            profile_txt: self.profile_txt.as_ref().map(|s| CompactString::from_str(s.as_str())),
            start_txt: self.start_txt.as_ref().map(|s| CompactString::from_str(s.as_str())),
            logical_cores: self.logical_cores,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.profile_txt.drop_with(alloc);
        self.start_txt.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for RunTelemetry {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free(); }
    }
}

/// Layered KPI ledger text read by [`crate::PipelineHost::load_kpi_ledger`]:
/// committed `tools/orc/kpis.tab` underneath local `orc/kpis.tab`.
#[blaze::linear]
pub struct KpiLedger {
    pub repo_tab: Option<CompactString>,
    pub local_tab: Option<CompactString>,
}

impl KpiLedger {
    pub const fn empty() -> Self {
        Self { repo_tab: None, local_tab: None }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            repo_tab: self.repo_tab.as_ref().map(|s| CompactString::from_str(s.as_str())),
            local_tab: self.local_tab.as_ref().map(|s| CompactString::from_str(s.as_str())),
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.repo_tab.drop_with(alloc);
        self.local_tab.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for KpiLedger {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free(); }
    }
}

/// Validated request for `runs.ab(.{ a: "main", b: "HEAD", cmd: "...", pairs: 6 })`.
#[blaze::linear]
pub struct AbRequest {
    pub rev_a: CompactString,
    pub rev_b: CompactString,
    pub cmd: CompactString,
    pub pairs: usize,
    pub seed: u64,
}

impl AbRequest {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            rev_a: CompactString::from_str(self.rev_a.as_str()),
            rev_b: CompactString::from_str(self.rev_b.as_str()),
            cmd: CompactString::from_str(self.cmd.as_str()),
            pairs: self.pairs,
            seed: self.seed,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.rev_a.free();
        self.rev_b.free();
        self.cmd.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for AbRequest {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free(); }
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
/// The `runs.ab` parser limits requests to [`MAX_AB_PAIRS`]. Direct callers get one entry per pair.
pub fn interleaved_schedule_in(
    pairs: usize,
    seed: u64,
) -> CompactVec<bool> using alloc: Alloc<'_> {
    let mut state = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut schedule = CompactVec::with_capacity(pairs.min(MAX_AB_PAIRS));
    for _ in (0..pairs).step_by(2) {
        state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(1);
        let first = (state >> 63) == 0;
        schedule.push(first);
        if schedule.len() < pairs {
            schedule.push(!first);
        }
    }
    schedule
}

// ---------------------------------------------------------------------------
// Profile & Span Parsing + Hill-Climbing Bottleneck Analysis
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum SpanGroup {
    Build,
    Lto,
    Link,
    Run,
    Jit,
    Start,
    Phase,
}

impl SpanGroup {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Build => "build",
            Self::Lto => "lto",
            Self::Link => "link",
            Self::Run => "run",
            Self::Jit => "jit",
            Self::Start => "start",
            Self::Phase => "phase",
        }
    }
}

#[blaze::linear]
struct ParsedSpan {
    phase: CompactString,
    wall_ms: f64,
    cpu_ms: f64,
    order: u32,
    group: SpanGroup,
    cold_fast_leak: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ParsedSpan>() == 40);

impl ParsedSpan {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.phase.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ParsedSpan {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free(); }
    }
}

/// Build the primary `runs.last()` table from `.blaze/profile.txt` and `.blaze/start.txt`.
///
/// Columns:
/// `phase`, `wall_ms`, `cpu_ms`, `avg_cores`, `effective_p_par`, `wasted_core_ms`,
/// `floor_ms`, `floor_ratio`, `cold_fast_leak`, `max_recoverable_ms`.
pub fn parse_run_last_table(
    telemetry: &RunTelemetry,
) -> TableValue using alloc: Alloc<'_> {
    let cores = f64::from(telemetry.logical_cores.max(1));
    let spans = parse_all_spans(telemetry, false);
    let mut tbl = build_bottleneck_table_from_spans(&spans, cores, false);
    spans.drop_with_alloc_elems(alloc);
    tbl.push_plan_step("Scan(runs.last, cols=10)");
    tbl
}

/// Build the granular `runs.spans()` table covering top-level phases and detailed sub-phases
/// (`build phases`, `lto phases`, `link phases`, `run phases`, `start.txt`).
pub fn parse_run_spans_table(
    telemetry: &RunTelemetry,
) -> TableValue using alloc: Alloc<'_> {
    let cores = f64::from(telemetry.logical_cores.max(1));
    let spans = parse_all_spans(telemetry, true);
    let mut tbl = build_bottleneck_table_from_spans(&spans, cores, true);
    spans.drop_with_alloc_elems(alloc);
    tbl.push_plan_step("Scan(runs.spans, cols=11)");
    tbl
}

/// Compute and rank exact hill-climbing bottleneck metrics sorted descending by
/// `max_recoverable_ms` so Lever #1 is always row 0.
pub fn rank_bottlenecks_table(
    tb: &TableValue,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let Some(phase_idx) = tb.col_index("phase") else {
        return Err(CompactString::from_str(
            "`.bottlenecks()` requires a table with a `phase` column (e.g. `runs.last()` or `runs.spans()`)",
        ));
    };
    let Some(wall_idx) = tb.col_index("wall_ms") else {
        return Err(CompactString::from_str(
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

    for row in tb.rows.iter() {
        let cells = row.as_slice();
        let numeric = [Some(wall_idx), cpu_idx, avg_idx, ppar_idx, waste_idx, floor_idx, ratio_idx, rec_idx];
        if cell_text(cells.get(phase_idx)).is_none()
            || numeric.into_iter().flatten().any(|i| {
                !cell_as_f64(cells.get(i)).is_some_and(|v| v >= 0.0 && (Some(i) != ppar_idx || v <= 1.0))
            })
            || leak_idx.is_some_and(|i| !matches!(cells.get(i), Some(CellValue::Bool(_))))
        {
            return Err(CompactString::from_str("invalid phase, numeric metric or leak flag in bottleneck row"));
        }
    }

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
    let mut columns = CompactVec::with_capacity(cols.len());
    for c in cols {
        columns.push(CompactString::from_str(c));
    }

    let mut rows = CompactVec::with_capacity(tb.rows.len().min(crate::MAX_PREALLOC));
    let default_cores = 16.0_f64;

    for r in tb.rows.iter() {
        let phase_name = cell_text(r.as_slice().get(phase_idx)).unwrap_or("unknown");
        let wall_ms = cell_as_f64(r.as_slice().get(wall_idx)).unwrap_or(0.0);
        let cpu_ms = cpu_idx
            .and_then(|i| cell_as_f64(r.as_slice().get(i)))
            .unwrap_or(wall_ms);
        let leak = matches!(
            leak_idx.and_then(|i| r.as_slice().get(i)),
            Some(CellValue::Bool(true))
        );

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
        if !wasted_core_ms.is_finite() || !floor_ratio.is_finite() {
            TableValue::new(columns, rows).free();
            return Err(CompactString::from_str("bottleneck metric overflow"));
        }

        let mut row = CompactVec::with_capacity(cols.len());
        row.push(CellValue::Text(CompactString::from_str(phase_name)));
        row.push(CellValue::Float(round2(wall_ms)));
        row.push(CellValue::Float(round2(cpu_ms)));
        row.push(CellValue::Float(round2(avg_cores)));
        row.push(CellValue::Float(round3(effective_p_par)));
        row.push(CellValue::Float(round2(wasted_core_ms)));
        row.push(CellValue::Float(round2(floor_ms)));
        row.push(CellValue::Float(round2(floor_ratio)));
        row.push(CellValue::Bool(leak));
        row.push(CellValue::Float(round2(max_recoverable_ms)));
        rows.push(row);
    }

    // Rank by recoverable time and wall time descending, then phase and remaining
    // metrics ascending. Joined tables can contain several rows for one phase.
    sort_linear_by(rows.as_mut_slice(), |a, b| {
        b.as_slice().get(9).cmp(&a.as_slice().get(9))
            .then_with(|| b.as_slice().get(1).cmp(&a.as_slice().get(1)))
            .then_with(|| a.as_slice().cmp(b.as_slice()))
    });

    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb);
    out.push_plan_step("Bottlenecks(rank max_recoverable_ms DESC)");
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

fn build_bottleneck_table_from_spans(
    spans: &CompactVec<ParsedSpan>,
    cores: f64,
    include_group: bool,
) -> TableValue using alloc: Alloc<'_> {
    let mut columns = CompactVec::with_capacity(if include_group { 11 } else { 10 });
    columns.push(CompactString::from_str("phase"));
    if include_group {
        columns.push(CompactString::from_str("group"));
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
        columns.push(CompactString::from_str(c));
    }

    let mut rows = CompactVec::with_capacity(spans.len().min(crate::MAX_PREALLOC));
    for sp in spans.iter() {
        let m = compute_hill_climbing_metrics(sp.phase.as_str(), sp.wall_ms, sp.cpu_ms, cores);
        let mut row = CompactVec::with_capacity(columns.len().min(11));
        row.push(CellValue::Text(CompactString::from_str(sp.phase.as_str())));
        if include_group {
            row.push(CellValue::Text(CompactString::from_str(sp.group.as_str())));
        }
        row.push(CellValue::Float(round2(sp.wall_ms)));
        row.push(CellValue::Float(round2(sp.cpu_ms)));
        row.push(CellValue::Float(round2(m.avg_cores)));
        row.push(CellValue::Float(round3(m.effective_p_par)));
        row.push(CellValue::Float(round2(m.wasted_core_ms)));
        row.push(CellValue::Float(round2(m.floor_ms)));
        row.push(CellValue::Float(round2(m.floor_ratio)));
        row.push(CellValue::Bool(sp.cold_fast_leak));
        row.push(CellValue::Float(round2(m.max_recoverable_ms)));
        rows.push(row);
    }

    TableValue::new(columns, rows)
}

fn parse_all_spans(
    telemetry: &RunTelemetry,
    include_subphases: bool,
) -> CompactVec<ParsedSpan> using alloc: Alloc<'_> {
    let mut spans: CompactVec<ParsedSpan> = CompactVec::new();
    // The CLI writes Phases to both files. Meter readings and JIT/LTO
    // counters describe only the command that wrote that file.
    for prof in [telemetry.profile_txt.as_ref(), telemetry.start_txt.as_ref()].into_iter().flatten() {
        let mut lto_cold_fast_leak = false;
        let mut jit_cold_fast_leak = false;
        // First pass: detect cold_fast / JIT opt leaks and collect metered CPU times.
        let mut phase_cpu = BTreeMap::new();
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
                    let phase = pname.trim();
                    if cpu_ms > 0.0 && !phase_cpu.contains_key(phase) {
                        let _ = phase_cpu.insert(phase, cpu_ms);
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
                    if let Some(ms) = parse_kv_ms(rest, key).filter(|ms| *ms > 0.0) {
                        let cpu = lookup_cpu_or_default(&phase_cpu, key, ms, beside_cpu_total);
                        let leak = lto_cold_fast_leak && key == "lto";
                        push_span(&mut spans, key, SpanGroup::Build, ms, cpu, leak);
                    }
                }
            } else if let Some(rest) = line.strip_prefix("lto phases") {
                for key in ["bfs", "pgo", "inline", "prep", "emit"] {
                    if let Some(ms) = parse_kv_ms(rest, key).filter(|ms| *ms > 0.0) {
                        if include_subphases || !has_build_phases {
                            let mut name = CompactString::from_str("lto.");
                            name.push_str(key);
                            let leak = lto_cold_fast_leak && key == "emit";
                            let cpu = lookup_cpu_or_default(&phase_cpu, key, ms, 0.0);
                            push_span(&mut spans, name.as_str(), SpanGroup::Lto, ms, cpu, leak);
                            name.free();
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("link phases") {
                if include_subphases {
                    for key in [
                        "assemble", "eh_room", "order", "fold", "reloc", "fixups", "eh", "write",
                        "uuid", "sign", "io",
                    ] {
                        if let Some(ms) = parse_kv_ms(rest, key).filter(|ms| *ms > 0.0) {
                            let mut name = CompactString::from_str("link.");
                            name.push_str(key);
                            push_span(&mut spans, name.as_str(), SpanGroup::Link, ms, ms, false);
                            name.free();
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("run phases") {
                for (key, label) in [
                    ("pre_front_ms", "run.pre_front"),
                    ("jit_loop_ms", "run.jit_loop"),
                    ("post_boot_image_ms", "run.post_boot_image"),
                ] {
                    if let Some(ms) = parse_kv_u64(rest, key).filter(|&v| v > 0).map(count_f64) {
                        let leak = jit_cold_fast_leak && key == "jit_loop_ms";
                        push_span(&mut spans, label, SpanGroup::Run, ms, ms, leak);
                    }
                }
            } else if let Some(rest) = line.strip_prefix("run jit") {
                if include_subphases {
                    for (key, label) in [
                        ("make_ms", "jit.make"),
                        ("verify_ms", "jit.verify"),
                        ("serve_ms", "jit.serve"),
                    ] {
                        if let Some(ms) = parse_kv_u64(rest, key).filter(|&v| v > 0).map(count_f64) {
                            let leak = jit_cold_fast_leak && key == "make_ms";
                            push_span(&mut spans, label, SpanGroup::Jit, ms, ms, leak);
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
                );
            }
        }

        phase_cpu.free();
    }

    if let Some(start) = telemetry.start_txt.as_ref() {
        for raw_line in start.as_str().lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((k, v)) = line.split_once('=') else { continue };
            // Older start files also had standalone key=duration records.
            if k.trim().is_empty() || k.trim().contains(char::is_whitespace) {
                continue;
            }
            if let Some(ms) = parse_duration_ms(v.trim()).filter(|ms| *ms > 0.0) {
                let mut name = CompactString::from_str("start.");
                name.push_str(k.trim());
                push_span(&mut spans, name.as_str(), SpanGroup::Start, ms, ms, false);
                name.free();
            }
        }
    }

    // Keep the longest observation intact, breaking ties by input order.
    // The first occurrence still determines the phase's position in runs.last().
    sort_linear_by(spans.as_mut_slice(), |a, b| {
        b.phase.as_str().cmp(a.phase.as_str()).then_with(|| b.order.cmp(&a.order))
    });
    let mut unique: CompactVec<ParsedSpan> = CompactVec::new();
    while let Some(span) = spans.pop() {
        if let Some(prev) = unique.as_mut_slice().last_mut()
            .filter(|prev| prev.phase.as_str() == span.phase.as_str())
        {
            if span.wall_ms > prev.wall_ms {
                prev.group = span.group;
                prev.wall_ms = span.wall_ms;
                prev.cpu_ms = span.cpu_ms;
                prev.cold_fast_leak = span.cold_fast_leak;
            }
            span.free();
        } else {
            unique.push(span);
        }
    }
    spans.free();
    sort_linear_by(unique.as_mut_slice(), |a, b| a.order.cmp(&b.order));
    unique
}

fn parse_main_phases_line(
    rest: &str,
    phase_cpu: &BTreeMap<&str, f64>,
    beside_cpu_total: f64,
    lto_cold_fast_leak: bool,
    spans: &mut CompactVec<ParsedSpan>,
) using alloc: Alloc<'_> {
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
        if let Some(ns) = parse_u64_strict(num_part.trim())
            .filter(|&ns| ns > 0 && !name.is_empty())
        {
            let wall_ms = count_f64(ns) / 1_000_000.0;
            let cpu_ms = lookup_cpu_or_default(phase_cpu, name, wall_ms, beside_cpu_total);
            let leak = lto_cold_fast_leak && (name.contains("lto") || name.contains("emit"));
            push_span(spans, name, SpanGroup::Phase, wall_ms, cpu_ms, leak);
        }
    }
}

fn push_span(
    spans: &mut CompactVec<ParsedSpan>,
    phase: &str,
    group: SpanGroup,
    wall_ms: f64,
    cpu_ms: f64,
    cold_fast_leak: bool,
) using alloc: Alloc<'_> {
    // Until sorting, spans are append-only. CompactVec has a u32 length, so
    // the last stored index is at most u32::MAX - 1 and its successor fits.
    let order = spans.as_slice().last().map_or(0, |prev| prev.order.strict_add(1));
    spans.push(ParsedSpan {
        phase: CompactString::from_str(phase),
        wall_ms,
        cpu_ms,
        order,
        group,
        cold_fast_leak,
    });
}

fn lookup_cpu_or_default(
    phase_cpu: &BTreeMap<&str, f64>,
    phase: &str,
    wall_ms: f64,
    beside_cpu_total: f64,
) -> f64 {
    if let Some(&cpu_ms) = phase_cpu.get(phase) {
        return cpu_ms;
    }
    if beside_cpu_total > 0.0
        && contains_any(phase, &["check", "bodies", "build", "lto", "emit", "walk"])
    {
        return wall_ms + beside_cpu_total;
    }
    wall_ms
}

fn parse_meter_cpu_ms(metrics: &str) -> f64 {
    // blaze_meter::Used writes comma-separated "<value> <unit> user/sys"
    // counters. Other durations on the same line are e.g. filesystem calls.
    if let Some(used) = metrics.trim_start().strip_prefix("used:") {
        let mut total = 0.0;
        for field in used.split(',') {
            let mut words = field.split_whitespace();
            if let (Some(value), Some(unit), Some("user" | "sys"), None) =
                (words.next(), words.next(), words.next(), words.next())
            {
                if let Some(ms) = duration_parts_ms(value, unit) {
                    total += ms;
                }
            }
        }
        return total;
    }
    // Older profiles put the label first and joined the value and unit.
    let mut total = 0.0_f64;
    let mut prev: Option<&str> = None;
    for tok in metrics.split_whitespace() {
        let clean = tok.trim_matches(|c: char| matches!(c, ',' | ';' | '(' | ')' | '·'));
        if matches!(prev, Some("user" | "sys")) {
            if let Some(ms) = parse_duration_ms(clean) {
                total += ms;
            }
        }
        prev = Some(clean);
    }
    total
}

fn parse_duration_ms(tok: &str) -> Option<f64> {
    let (value, unit) = tok.split_at(tok.find(char::is_alphabetic)?);
    duration_parts_ms(value, unit)
}

fn duration_parts_ms(value: &str, unit: &str) -> Option<f64> {
    let n = parse_f64_plain(value)?;
    match unit {
        "ns" => Some(n / 1_000_000.0),
        "us" | "µs" => Some(n / 1_000.0),
        "ms" => Some(n),
        "s" => Some(n * 1_000.0),
        _ => None,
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
        if let Some((k, v)) = clean.split_once('=') {
            if k == key {
                return Some(v);
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// KPI Ledger (`runs.kpis(...)`) & BOCPD Changepoints + Pearl Stratification
// ---------------------------------------------------------------------------

/// Parse layered `tools/orc/kpis.tab` + local `orc/kpis.tab` into a typed [`TableValue`],
/// optionally filtering by `crate_filter` (`-`/`_` normalized so `"blaze-cli"` matches `blaze_cli`).
pub fn parse_kpis_table(
    ledger: &KpiLedger,
    crate_filter: Option<&str>,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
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
    let mut columns = CompactVec::with_capacity(cols.len());
    for c in cols {
        columns.push(CompactString::from_str(c));
    }
    let mut rows: CompactVec<CompactVec<CellValue>> = CompactVec::new();

    for (path, source) in [
        ("tools/orc/kpis.tab", ledger.repo_tab.as_ref()),
        ("local orc/kpis.tab", ledger.local_tab.as_ref()),
    ] {
        let Some(source) = source else { continue };
        if source.as_str().trim().is_empty() {
            continue;
        }
        // The table reader budgets repeated column keys against most_bytes.
        // Use the actual bounded input and retain whitespace for error offsets.
        let limits = blaze_tab::Limits {
            most_bytes: source.len().min(blaze_tab::Limits::SHIPPED.most_bytes),
            most_depth: 2,
            ..blaze_tab::Limits::SHIPPED
        };
        let parsed = match blaze_tab::read(source.as_bytes(), limits, alloc) {
            Ok(v) => v,
            Err(err) => {
                TableValue::new(columns, rows).free();
                let detail = blaze_own::text::format(
                    alloc,
                    core::format_args!("failed to parse KPI ledger `{path}`: {err}"),
                );
                return Err(CompactString::from_str(detail.as_str()));
            }
        };
        let Value::List(entries) = &parsed else {
            TableValue::new(columns, rows).free();
            return Err(CompactString::from_str(
                "KPI ledger `kpis.tab` must decode to a list of row maps",
            ));
        };
        for item in entries.iter() {
            let Value::Map(map) = item else {
                TableValue::new(columns, rows).free();
                return Err(CompactString::from_str("KPI ledger row must be a map"));
            };
            let crate_name = match map_str(map, "crate") {
                Some(name) => name,
                None if map.get("crate").is_none() => "",
                None => {
                    TableValue::new(columns, rows).free();
                    return Err(CompactString::from_str("invalid text KPI field crate"));
                }
            };
            if crate_filter.is_some_and(|want| !ident_eq_norm(crate_name, want)) {
                continue;
            }
            // Missing fields retain the defaults for older ledgers. Invalid fields never do.
            for key in ["revision_id", "warm_vs_cold", "thermal"] {
                if map.get(key).is_some() && map_str(map, key).is_none() {
                    TableValue::new(columns, rows).free();
                    let mut msg = CompactString::from_str("invalid text KPI field ");
                    msg.push_str(key);
                    return Err(msg);
                }
            }
            for key in ["binary_bytes", "fsyncs", "inlines", "cores", "cpu_load_milli", "ts_epoch_s"] {
                if map.get(key).is_some() && map_i64(map, key).is_none() {
                    TableValue::new(columns, rows).free();
                    let mut msg = CompactString::from_str("invalid integer KPI field ");
                    msg.push_str(key);
                    return Err(msg);
                }
            }
            for key in ["cold_ms", "warm_ms", "inc_ms", "rss_mb", "parallelism", "brier_score"] {
                if map.get(key).is_some() && map_f64(map, key).is_none() {
                    TableValue::new(columns, rows).free();
                    let mut msg = CompactString::from_str("invalid numeric KPI field ");
                    msg.push_str(key);
                    return Err(msg);
                }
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

            let stratum = format_stratum_in(warm_vs_cold, cores, cpu_load_milli);

            let mut row = CompactVec::with_capacity(cols.len());
            row.push(CellValue::Text(CompactString::from_str(rev)));
            row.push(CellValue::Text(CompactString::from_str(crate_name)));
            // These samples feed changepoint detection, including sub-millisecond changes.
            row.push(CellValue::Float(cold_ms));
            row.push(CellValue::Float(warm_ms));
            row.push(CellValue::Float(inc_ms));
            row.push(CellValue::Float(rss_mb));
            row.push(CellValue::Int(binary_bytes));
            row.push(CellValue::Int(fsyncs));
            row.push(CellValue::Int(inlines));
            row.push(CellValue::Float(parallelism));
            row.push(CellValue::Float(brier_score));
            row.push(CellValue::Int(cores));
            row.push(CellValue::Int(cpu_load_milli));
            row.push(CellValue::Text(CompactString::from_str(warm_vs_cold)));
            row.push(CellValue::Text(CompactString::from_str(thermal)));
            row.push(CellValue::Text(stratum));
            row.push(CellValue::Int(ts_epoch_s));
            rows.push(row);
        }
    }

    let mut tbl = TableValue::new(columns, rows);
    tbl.push_plan_step("Scan(runs.kpis, cols=17)");
    Ok(tbl)
}

#[cfg(test)]
#[test]
fn cli_start_profile_reports_metered_cpu_and_jit_spans() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::Erased;

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let telemetry = RunTelemetry {
            logical_cores: 4,
            profile_txt: Some(CompactString::from_str(
                "phases       check 12000000 · in main 12000000 (ns)\n\
                 phase used   check: used: 310 us user, 90 us sys, 0 waits\n",
            )),
            start_txt: Some(CompactString::from_str(
                "phases       program_run 2000000000 · in main 2000000000 (ns)\n\
                 phase used   program_run: used: 1.2 G instr, 1.1 s user, 20 ms sys, 17 stat 4 ms, 0 waits\n\
                 run jit      need_rpcs=2 placed=1 found=0 made=1 make_ms=7 verify_ms=0 serve_ms=0 opt_hits=0 opt_promoted=0\n\
                 run phases   pre_front_ms=0 jit_loop_ms=10 post_boot_image_ms=0\n",
            )),
        };
        for granular in [false, true] {
            let table = if granular {
                parse_run_spans_table(&telemetry)
            } else {
                parse_run_last_table(&telemetry)
            };
            let Some(cpu) = table.col_index("cpu_ms") else { panic!("missing cpu_ms column") };
            let Some(leak) = table.col_index("cold_fast_leak") else {
                panic!("missing cold_fast_leak column");
            };
            for (phase, expected) in [("check", 0.4), ("program_run", 1120.0), ("run.jit_loop", 10.0)] {
                let Some(row) = table.rows.iter()
                    .find(|row| cell_text(row.as_slice().first()) == Some(phase))
                else {
                    panic!("missing CLI phase {phase}");
                };
                assert_eq!(cell_as_f64(row.as_slice().get(cpu)), Some(expected));
                assert!(matches!(&row[leak], CellValue::Bool(v) if *v == (phase == "run.jit_loop")));
            }
            let has_make = table.rows.iter()
                .any(|row| cell_text(row.as_slice().first()) == Some("jit.make"));
            assert_eq!(has_make, granular);
            table.free();
        }
        telemetry.free();
    }
    counting.assert_empty();
}

#[cfg(test)]
#[test]
fn duplicate_phases_keep_cpu_and_leak_from_the_longest_span() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::Erased;

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let telemetry = RunTelemetry {
            logical_cores: 4,
            profile_txt: Some(CompactString::from_str(
                "phases lto 10000000 · emit 20000000 (ns)\n\
                 phase used lto: used: 30 ms user, 0 ms sys\n\
                 lto phases hot_opt=0 cold_fast=1\n",
            )),
            start_txt: Some(CompactString::from_str(
                "phases lto 20000000 · emit 10000000 (ns)\n\
                 phase used lto: used: 5 ms user, 0 ms sys\n",
            )),
        };
        let spans = parse_all_spans(&telemetry, false);
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0].phase.as_str(), "lto");
        assert_eq!((spans[0].wall_ms, spans[0].cpu_ms), (20.0, 5.0));
        assert!(!spans[0].cold_fast_leak);
        assert_eq!(spans[1].phase.as_str(), "emit");
        assert_eq!(spans[1].wall_ms, 20.0);
        assert!(spans[1].cold_fast_leak);
        spans.drop_with_alloc_elems(alloc);
        telemetry.free();
    }
    counting.assert_empty();
}

#[cfg(test)]
#[test]
fn kpi_ledger_preserves_tab_errors_and_bounds_expanded_keys() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::Erased;

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut repeated = CompactString::from_str("[[");
        for _ in 0..1024 {
            repeated.push('x');
        }
        repeated.push_str("];");
        for _ in 0..70 {
            repeated.push_str(" [1]");
        }
        repeated.push(']');
        for (text, cause) in [
            ("\n[[crate crate]; [a b]]", "duplicate column name"),
            (repeated.as_str(), "expanded keys"),
        ] {
            let ledger = KpiLedger {
                repo_tab: Some(CompactString::from_str("[[crate]; [app]]")),
                local_tab: Some(CompactString::from_str(text)),
            };
            let Err(error) = parse_kpis_table(&ledger, None).map(|table| table.free()) else {
                panic!("accepted invalid local KPI ledger: {text}");
            };
            assert!(error.as_str().contains("local orc/kpis.tab"));
            assert!(error.as_str().contains(cause));
            assert!(error.as_str().contains("at byte"));
            if text.starts_with('\n') {
                assert!(error.as_str().contains("(2:"));
            }
            error.free();
            ledger.free();
        }
        repeated.free();
    }
    counting.assert_empty();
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
pub fn detect_changepoints_table(
    tb: &TableValue,
    metric_opt: Option<&str>,
) -> Result<TableValue, CompactString> using alloc: Alloc<'_> {
    let metric = metric_opt.unwrap_or("cold_ms");
    let Some(val_idx) = tb.col_index(metric) else {
        let mut msg = CompactString::from_str("`.changepoints`: unknown metric column `");
        msg.push_str(metric);
        msg.push('`');
        return Err(msg);
    };
    let rev_idx = tb.col_index("revision_id");
    let crate_idx = tb.col_index("crate");
    let stratum_idx = tb.col_index("stratum");

    let n = tb.rows.len();
    let mut values = CompactVec::with_capacity(n.min(crate::MAX_PREALLOC));
    for r in tb.rows.iter() {
        let Some(value) = cell_as_f64(r.as_slice().get(val_idx)) else {
            values.free();
            return Err(CompactString::from_str(
                "`.changepoints` requires finite numeric values exactly representable as f64",
            ));
        };
        values.push(value);
    }

    let (mu_init, sigma_init) = baseline_scale(values.as_slice());

    let mut run_probs = CompactVec::with_capacity(1);
    run_probs.push(1.0_f64);
    let mut params = CompactVec::with_capacity(1);
    params.push(NigParams::PRIOR);

    // Each posterior contributes only to the four most recent candidate positions.
    let mut p_cps = CompactVec::new();
    let mut map_lengths = CompactVec::with_capacity(n.min(crate::MAX_PREALLOC));

    for (i, &raw_x) in values.iter().enumerate() {
        let z = (raw_x - mu_init) / sigma_init;
        let mut log_preds = CompactVec::with_capacity(params.len().min(BOCPD_MAX_RUN_LEN));
        let mut max_lp = f64::NEG_INFINITY;
        for p in params.iter() {
            let lp = p.predictive_log_pdf(z);
            if lp > max_lp {
                max_lp = lp;
            }
            log_preds.push(lp);
        }

        let mut growth = CompactVec::with_capacity(
            run_probs.len().saturating_add(1).min(BOCPD_MAX_RUN_LEN),
        );
        growth.push(0.0_f64);
        let mut cp_mass = 0.0_f64;
        for (r, (&prob, &lp)) in run_probs.iter().zip(log_preds.iter()).enumerate() {
            let pred = no_std_exp(lp - max_lp);
            let joint = prob * pred;
            cp_mass += joint * BOCPD_HAZARD;
            if r < BOCPD_MAX_RUN_LEN - 1 {
                growth.push(joint * (1.0 - BOCPD_HAZARD));
            }
        }
        log_preds.free();
        if let Some(first) = growth.as_mut_slice().first_mut() {
            *first = cp_mass;
        }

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
            if let Some(first) = growth.as_mut_slice().first_mut() {
                *first = 1.0;
            }
        }

        let mut map_rl = 0usize;
        let mut best_p = -1.0_f64;
        for (idx, &p) in growth.iter().enumerate() {
            if p.total_cmp(&best_p) == Ordering::Greater {
                best_p = p;
                map_rl = idx;
            }
        }
        map_lengths.push(map_rl);

        p_cps.push(0.0_f64);
        for (peak, &mass) in p_cps.as_mut_slice().iter_mut().rev().zip(growth.iter()).take(i.min(4)) {
            *peak = (*peak).max(mass);
        }

        let mut next_params = CompactVec::with_capacity(growth.len().min(BOCPD_MAX_RUN_LEN));
        next_params.push(NigParams::PRIOR);
        let keep_p = params.len().min(BOCPD_MAX_RUN_LEN - 1);
        for p in params.iter().take(keep_p) {
            next_params.push(p.update(z));
        }
        run_probs.free();
        params.free();
        run_probs = growth;
        params = next_params;
    }
    run_probs.free();
    params.free();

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
    let mut columns = CompactVec::with_capacity(cols.len());
    for c in cols {
        columns.push(CompactString::from_str(c));
    }

    // Move one observation across the split at a time. Only its own stratum
    // changes contribution to the weighted average.
    let mut strata = BTreeMap::<&str, Split>::new();
    let mut overall = Split::default();
    // Save right-hand sums before each observation enters a suffix. Subtracting a
    // large prefix from a running total can erase the remaining small samples.
    let mut suffixes = CompactVec::with_capacity(n.min(crate::MAX_PREALLOC));
    for (i, &value) in values.iter().enumerate().rev() {
        let key = stratum_at(tb, stratum_idx, i);
        if let Some(group) = strata.get_mut(key) {
            suffixes.push((group.right_sum, overall.right_sum));
            group.add_right(value);
        } else {
            let mut group = Split::default();
            suffixes.push((group.right_sum, overall.right_sum));
            group.add_right(value);
            let _ = strata.insert(key, group);
        }
        overall.add_right(value);
    }
    let mut total_shared = 0usize;
    let mut weighted_sum = 0.0_f64;
    let mut rows = CompactVec::with_capacity(n.min(crate::MAX_PREALLOC));
    let mut previous: Option<(&str, f64)> = None;
    for (i, (((source, &value), &run_length), &probability)) in tb.rows.iter()
        .zip(values.iter()).zip(map_lengths.iter()).zip(p_cps.iter()).enumerate()
    {
        let rev = rev_idx.and_then(|ci| cell_text(source.as_slice().get(ci))).unwrap_or("");
        let krate = crate_idx.and_then(|ci| cell_text(source.as_slice().get(ci))).unwrap_or("");
        let stratum = stratum_at(tb, stratum_idx, i);

        let is_alert = probability >= BOCPD_ALERT_THRESHOLD
            && p_cps.as_slice().get(i.saturating_sub(2)..i.saturating_add(3).min(n))
                .is_some_and(|window| window.iter().all(|&other| other <= probability));
        let (raw_delta, adjusted_delta, confounded) = if let Some((key, last)) = previous {
            let (Some(group), Some((group_suffix, overall_suffix))) =
                (strata.get_mut(key), suffixes.pop())
            else {
                TableValue::new(columns, rows).free();
                suffixes.free();
                strata.free();
                p_cps.free();
                map_lengths.free();
                values.free();
                return Err(CompactString::from_str("`.changepoints`: missing counted stratum"));
            };
            if group.shared() {
                total_shared = total_shared.strict_sub(group.len());
                weighted_sum -= count_f64(group.len()) * group.delta();
                if total_shared == 0 {
                    weighted_sum = 0.0;
                }
            }
            group.advance(last, group_suffix);
            overall.advance(last, overall_suffix);
            if group.shared() {
                total_shared = total_shared.strict_add(group.len());
                weighted_sum += count_f64(group.len()) * group.delta();
            }
            pearl_backdoor_split(&overall, total_shared, weighted_sum)
        } else {
            (0.0, 0.0, false)
        };

        let mut row = CompactVec::with_capacity(cols.len());
        previous = Some((stratum, value));
        row.push(CellValue::Int(i64::try_from(i).unwrap_or(i64::MAX)));
        row.push(CellValue::Text(CompactString::from_str(rev)));
        row.push(CellValue::Text(CompactString::from_str(krate)));
        row.push(CellValue::Text(CompactString::from_str(metric)));
        row.push(CellValue::Float(value));
        row.push(CellValue::Int(i64::try_from(run_length).unwrap_or(i64::MAX)));
        row.push(CellValue::Float(round3(probability)));
        row.push(CellValue::Bool(is_alert));
        row.push(CellValue::Text(CompactString::from_str(stratum)));
        row.push(CellValue::Float(round2(raw_delta)));
        row.push(CellValue::Float(round2(adjusted_delta)));
        row.push(CellValue::Bool(confounded));
        rows.push(row);
    }

    suffixes.free();
    strata.free();
    p_cps.free();
    map_lengths.free();
    values.free();

    let mut out = TableValue::new(columns, rows);
    out.copy_plan_from(tb);
    out.push_plan_step("BocpdChangepoints(NIG+PearlBackdoor)");
    Ok(out)
}

fn stratum_at(tb: &TableValue, column: Option<usize>, index: usize) -> &str {
    tb.rows.as_slice().get(index)
        .and_then(|row| cell_text(row.as_slice().get(column?))).unwrap_or("default")
}

fn cell_text(cell: Option<&CellValue>) -> Option<&str> {
    match cell? {
        CellValue::Text(s) => Some(s.as_str()),
        CellValue::Null | CellValue::Bool(_) | CellValue::Int(_) | CellValue::Float(_)
        | CellValue::List(_) => None,
    }
}

// Each row starts on the right and advances exactly once. A split and
// the union of all shared strata each contain at most the input row count.
#[derive(Default)]
struct Split {
    left_sum: f64,
    right_sum: f64,
    left: usize,
    right: usize,
}

impl Split {
    fn add_right(&mut self, value: f64) {
        self.right_sum += value;
        self.right = self.right.strict_add(1);
    }

    fn advance(&mut self, value: f64, suffix: f64) {
        self.left_sum += value;
        self.right_sum = suffix;
        self.left = self.left.strict_add(1);
        self.right = self.right.strict_sub(1);
    }

    fn shared(&self) -> bool {
        self.left > 0 && self.right > 0
    }

    fn len(&self) -> usize {
        self.left.strict_add(self.right)
    }

    fn delta(&self) -> f64 {
        self.right_sum / count_f64(self.right) - self.left_sum / count_f64(self.left)
    }
}

/// Compare pre-split and post-split means, weighting only strata observed on both sides.
fn pearl_backdoor_split(
    overall: &Split,
    total_shared: usize,
    weighted_sum: f64,
) -> (f64, f64, bool) {
    let mean_a = overall.left_sum / count_f64(overall.left);
    let raw_diff = overall.delta();
    let adjusted_diff = if total_shared > 0 {
        weighted_sum / count_f64(total_shared)
    } else {
        0.0
    };
    let scale = mean_a.abs().max(1.0);
    let gap = (raw_diff - adjusted_diff).abs();
    let confounded = if total_shared == 0 {
        true
    } else {
        gap > 0.08 * scale
            && (raw_diff.abs() > 2.0 * adjusted_diff.abs() || raw_diff * adjusted_diff < 0.0)
    };
    (finite_or(raw_diff, 0.0), finite_or(adjusted_diff, 0.0), confounded)
}

#[cfg(test)]
#[test]
fn changepoints_weight_only_shared_strata() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Erased, LinearGuard};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str("cold_ms"));
        columns.push(CompactString::from_str("stratum"));
        let mut rows = CompactVec::new();
        for (value, key) in [(0, "a"), (10, "b"), (2, "a"), (14, "b")] {
            let mut row = CompactVec::new();
            row.push(CellValue::Int(value));
            row.push(CellValue::Text(CompactString::from_str(key)));
            rows.push(row);
        }
        let input = LinearGuard::new(TableValue::new(columns, rows), |t| t.drop_with(alloc));
        let result = match detect_changepoints_table(&input, None) {
            Ok(t) => LinearGuard::new(t, |t| t.drop_with(alloc)),
            Err(msg) => {
                msg.free();
                panic!("expected changepoint table");
            }
        };
        let Some(raw) = result.col_index("raw_delta") else { panic!("missing raw_delta column") };
        let Some(adjusted) = result.col_index("adjusted_delta") else {
            panic!("missing adjusted_delta column");
        };
        let expected = [(0.0, 0.0), (8.67, 2.0), (3.0, 3.0), (10.0, 4.0)];
        assert_eq!(result.rows.len(), expected.len());
        for (row, (before, after)) in result.rows.iter().zip(expected) {
            assert_eq!(cell_as_f64(row.as_slice().get(raw)), Some(before));
            assert_eq!(cell_as_f64(row.as_slice().get(adjusted)), Some(after));
        }
    }
    counting.assert_empty();
}

fn baseline_scale(values: &[f64]) -> (f64, f64) {
    let prefix_len = values.len().min(10);
    let prefix = values.get(..prefix_len).unwrap_or(values);
    let mean = mean_slice(prefix);
    let mut sum_sq = 0.0_f64;
    for &v in prefix {
        let d = v - mean;
        sum_sq += d * d;
    }
    let var = if prefix_len > 1 { sum_sq / count_f64(prefix_len - 1) } else { 0.0 };
    let std = no_std_sqrt(var.max(0.0));
    let floor = (mean.abs() * 0.02).max(1e-3);
    (mean, std.max(floor))
}

// ---------------------------------------------------------------------------
// Interleaved A/B Causal Analysis (`runs.ab(...)`)
// ---------------------------------------------------------------------------

/// Evaluate paired interleaved A/B timing observations using exact Normal-Normal unit-information
/// Bayes Factor `BF10`, Hodges–Lehmann median shift, 95% credible interval, and verdict.
pub fn analyze_ab_table(
    req: &AbRequest,
    samples: &[AbPairObs],
) -> TableValue using alloc: Alloc<'_> {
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
    let mut columns = CompactVec::with_capacity(cols.len());
    for c in cols {
        columns.push(CompactString::from_str(c));
    }

    let n = samples.len();
    let mut schedule = CompactString::new();
    let mut a_vals = CompactVec::with_capacity(n.min(MAX_AB_PAIRS));
    let mut b_vals = CompactVec::with_capacity(n.min(MAX_AB_PAIRS));
    let mut diffs = CompactVec::with_capacity(n.min(MAX_AB_PAIRS));
    for (i, s) in samples.iter().enumerate() {
        if i > 0 {
            schedule.push(',');
        }
        crate::session::push_u64(
            &mut schedule,
            u64::try_from(s.pair_index).unwrap_or(u64::MAX),
        );
        schedule.push_str(if s.order_ab { ":AB" } else { ":BA" });
        let a = finite_or(s.a_wall_ms, 0.0);
        let b = finite_or(s.b_wall_ms, 0.0);
        a_vals.push(a);
        b_vals.push(b);
        diffs.push(b - a);
    }

    let mean_a = mean_slice(a_vals.as_slice());
    let mean_b = mean_slice(b_vals.as_slice());
    let mean_shift = mean_slice(diffs.as_slice());

    let (bf10, ci_lo, ci_hi) = if n == 0 {
        (1.0, 0.0, 0.0)
    } else {
        let nf = count_f64(n);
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

    let hl = hodges_lehmann(diffs.as_mut_slice());
    let verdict = if bf10 >= 10.0 && hl > 0.0 {
        "CausalRegression"
    } else if bf10 >= 10.0 && hl < 0.0 {
        "CausalSpeedup"
    } else {
        "Inconclusive"
    };

    a_vals.free();
    b_vals.free();
    diffs.free();

    let mut rows = CompactVec::with_capacity(1);
    let mut row = CompactVec::with_capacity(cols.len());
    row.push(CellValue::Text(CompactString::from_str(req.rev_a.as_str())));
    row.push(CellValue::Text(CompactString::from_str(req.rev_b.as_str())));
    row.push(CellValue::Text(CompactString::from_str(req.cmd.as_str())));
    row.push(CellValue::Int(i64::try_from(n).unwrap_or(i64::MAX)));
    row.push(CellValue::Text(schedule));
    row.push(CellValue::Float(round2(mean_a)));
    row.push(CellValue::Float(round2(mean_b)));
    row.push(CellValue::Float(round2(mean_shift)));
    row.push(CellValue::Float(round2(hl)));
    row.push(CellValue::Float(round2(ci_lo)));
    row.push(CellValue::Float(round2(ci_hi)));
    row.push(CellValue::Float(round2(bf10)));
    row.push(CellValue::Text(CompactString::from_str(verdict)));
    rows.push(row);

    let mut tbl = TableValue::new(columns, rows);
    tbl.push_plan_step("InterleavedAB(BF10+HodgesLehmann)");
    tbl
}

fn usize_to_u128(n: usize) -> u128 {
    u128::try_from(n).unwrap_or(u128::MAX)
}

fn hodges_lehmann(diffs: &mut [f64]) -> f64 {
    if diffs.is_empty() {
        return 0.0;
    }
    diffs.sort_unstable_by(f64::total_cmp);
    let n = usize_to_u128(diffs.len());
    // A slice of f64 has fewer than 2^61 elements on all supported targets.
    // The full triangle and twice its size fit u128.
    let count = n.strict_mul(n.strict_add(1)) / 2;
    let upper = walsh_at(diffs, count / 2);
    if count % 2 == 1 {
        upper
    } else {
        0.5 * (walsh_at(diffs, (count / 2).strict_sub(1)) + upper)
    }
}

/// Select a zero-based rank without allocating the triangular matrix of Walsh averages.
/// Ordered bit keys reproduce total_cmp, including the distinction between signed zeros.
fn walsh_at(sorted: &[f64], rank: u128) -> f64 {
    const SIGN: u64 = 1 << 63;
    let decode = |key: u64| f64::from_bits(if key < SIGN { !key } else { key ^ SIGN });

    // Subtracting two finite samples can overflow. Isolate opposite infinities,
    // whose NaN average would break monotonicity in the negative-infinity rows.
    let first_non_neg_inf = sorted.partition_point(|&x| x == f64::NEG_INFINITY);
    let neg = usize_to_u128(first_non_neg_inf);
    let pos = usize_to_u128(sorted.len().strict_sub(sorted.partition_point(|&x| x < f64::INFINITY)));
    let neg_rows = neg.strict_mul(usize_to_u128(sorted.len()).strict_mul(2).strict_add(1).strict_sub(neg)) / 2;
    let opposite = neg.strict_mul(pos);
    let mut lo = 0_u64;
    let mut hi = u64::MAX;
    while lo < hi {
        let mid = lo.midpoint(hi);
        let pivot = decode(mid);
        let mut count = 0_u128;
        if f64::NEG_INFINITY.total_cmp(&pivot) != Ordering::Greater {
            count = neg_rows.strict_sub(opposite);
        }
        if neg > 0 && pos > 0 {
            let (Some(&first), Some(&last)) = (sorted.first(), sorted.last()) else {
                return f64::NAN;
            };
            let nan = 0.5 * (first + last);
            if nan.total_cmp(&pivot) != Ordering::Greater {
                count = count.strict_add(opposite);
            }
        }

        // As the row increases, the last qualifying column can only move left.
        // Each probe visits at most n rows and decrements end at most n times.
        let mut end = sorted.len();
        for (i, &left) in sorted.iter().enumerate().skip(first_non_neg_inf) {
            while end > i && sorted.get(end.strict_sub(1))
                .is_some_and(|&right| (0.5 * (left + right)).total_cmp(&pivot).is_gt())
            {
                end = end.strict_sub(1);
            }
            if end <= i {
                break;
            }
            count = count.strict_add(usize_to_u128(end.strict_sub(i)));
        }
        if count > rank {
            hi = mid;
        } else {
            lo = mid.strict_add(1);
        }
    }
    decode(lo)
}

#[cfg(test)]
#[test]
fn walsh_ranks_match_sorted_pair_averages() {
    let expected = [1.0, 1.5, 2.0, 5.5, 6.0, 10.0];
    for (rank, &average) in expected.iter().enumerate() {
        assert_eq!(walsh_at(&[1.0, 2.0, 10.0], usize_to_u128(rank)), average);
    }
    assert_eq!(hodges_lehmann(&mut []), 0.0);
    assert_eq!(hodges_lehmann(&mut [10.0, 1.0, 2.0]), 3.75);
    assert_eq!(hodges_lehmann(&mut [8.0, 0.0, 8.0, 0.0]), 4.0);
    assert_eq!(hodges_lehmann(&mut [-5.0, 1.0]), -2.0);
    assert_eq!(hodges_lehmann(&mut [-0.0]).to_bits(), (-0.0_f64).to_bits());
}

// ---------------------------------------------------------------------------
// Pure `#![no_std]` Deterministic IEEE-754 Math Helpers (0 unsafe, 0 std)
// ---------------------------------------------------------------------------

#[inline]
fn finite_or(v: f64, fallback: f64) -> f64 {
    if v.is_finite() { v } else { fallback }
}

fn count_f64(n: impl TryInto<u64>) -> f64 {
    // Each half is exact. Round only the final sum, preserving large profile spans.
    let [a, b, c, d, e, f, g, h] = n.try_into().unwrap_or(u64::MAX).to_le_bytes();
    f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
        + f64::from(u32::from_le_bytes([a, b, c, d]))
}

fn mean_slice(xs: &[f64]) -> f64 {
    if xs.is_empty() {
        return 0.0;
    }
    let mut sum = 0.0_f64;
    for &x in xs {
        sum += x;
    }
    sum / count_f64(xs.len())
}

#[inline]
fn round2(v: f64) -> f64 {
    round_scaled(v, 100.0)
}

#[inline]
fn round3(v: f64) -> f64 {
    round_scaled(v, 1000.0)
}

fn round_scaled(v: f64, scale: f64) -> f64 {
    let scaled = v * scale;
    if !scaled.is_finite() || scaled.abs() > 1e15 {
        return v;
    }
    trunc_i64(if scaled >= 0.0 { scaled + 0.5 } else { scaled - 0.5 })
        .and_then(|n| Int::from_i64(n).as_f64_exact())
        .map_or(v, |rounded| rounded / scale)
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
    let mut e = i32::try_from((bits >> 52) & 0x7ff).unwrap_or(0x7ff).strict_sub(1023);
    let mut m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    if m > core::f64::consts::SQRT_2 {
        m *= 0.5;
        e = e.strict_add(1);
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
    2.0 * sum + f64::from(e) * LN_2
}

/// Pure `#![no_std]` exponential via range reduction `x = k*ln(2) + r` + degree-14 Taylor series.
fn no_std_exp(x: f64) -> f64 {
    if !x.is_finite() {
        return if x > 0.0 { f64::INFINITY } else { 0.0 };
    }
    let xc = x.clamp(-700.0, 700.0);
    let kf = xc / LN_2;
    let rounded = trunc_i64(if kf >= 0.0 { kf + 0.5 } else { kf - 0.5 }).unwrap_or(0);
    let k = i32::try_from(rounded.clamp(-1022, 1023)).unwrap_or(0);
    let r = xc - f64::from(k) * LN_2;
    let mut term = 1.0_f64;
    let mut sum = 1.0_f64;
    for i in 1..=14 {
        term *= r / f64::from(i);
        sum += term;
    }
    let pow2 = f64::from_bits(u64::try_from(k.strict_add(1023)).unwrap_or(1023) << 52);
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
    let [mut x, rest @ ..] = COEFFS;
    for (i, c) in (1..).zip(rest) {
        x += c / (zm1 + f64::from(i));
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

fn cell_as_f64(cell: Option<&CellValue>) -> Option<f64> {
    match cell? {
        CellValue::Int(n) => Int::from_i64(*n).as_f64_exact(),
        CellValue::Float(f) => f.is_finite().then_some(*f),
        CellValue::Null | CellValue::Bool(_) | CellValue::Text(_) | CellValue::List(_) => None,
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

fn format_stratum_in(
    warm_vs_cold: &str,
    cores: i64,
    cpu_load_milli: i64,
) -> CompactString using alloc: Alloc<'_> {
    let bucket = if cpu_load_milli < 250 {
        "idle"
    } else if cpu_load_milli < 750 {
        "moderate"
    } else {
        "heavy"
    };
    let mut s = CompactString::from_str(warm_vs_cold);
    s.push_str(":c");
    push_i64(&mut s, cores);
    s.push(':');
    s.push_str(bucket);
    s
}

fn map_str<'a, A: Allocator>(map: &'a blaze_data::Map<A>, key: &str) -> Option<&'a str> {
    map.get(key)?.as_str()
}

fn map_f64<A: Allocator>(map: &blaze_data::Map<A>, key: &str) -> Option<f64> {
    map.get(key)?.as_f64().filter(|v| v.is_finite())
}

fn map_i64<A: Allocator>(map: &blaze_data::Map<A>, key: &str) -> Option<i64> {
    match map.get(key)? {
        Value::Int(n) => n.as_i64(),
        Value::Float(f) => {
            let n = trunc_i64(*f)?;
            (Int::from_i64(n).as_f64_exact() == Some(*f)).then_some(n)
        }
        Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_)
        | Value::List(_) | Value::Map(_) => None,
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
        acc = acc.checked_mul(10)?.checked_add(u64::from(b.checked_sub(b'0')?))?;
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
        let d = f64::from(b.checked_sub(b'0')?);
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
