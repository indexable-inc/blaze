//! Blaze profile and start log parser, `tools/orc/kpis.tab` ledger writer, and `blaze-tab` formatters.
//!
//! Only [`record_kpis_to_file`] performs atomic file I/O.

use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::Read as _,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

use blaze_own::Int;
use blaze_script::json::{self, Value};

use super::check_format;
use super::stats::{
    AbReport, AmdahlReport, ScalingReport, SelftestCase, estimate_amdahl_serial_fraction,
    finite_or, u64_to_f64,
};

pub(super) const DEFAULT_KPIS_REL: &str = "tools/orc/kpis.tab";

#[derive(Clone, Debug, PartialEq)]
pub(super) struct PhaseShare {
    pub(super) name: String,
    pub(super) wall_ms: f64,
    pub(super) self_cpu_ns: u64,
    pub(super) share_pct: f64,
}

impl PhaseShare {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("name", json::text(&self.name)),
            ("wall_ms", json::of(&finite_or(self.wall_ms, 0.0))),
            ("self_cpu_ns", json::of(&self.self_cpu_ns)),
            ("share_pct", json::of(&finite_or(self.share_pct, 0.0))),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ProfileSummary {
    pub(super) wall_ns: u64,
    pub(super) wall_ms: f64,
    pub(super) cpu_ms: f64,
    pub(super) cpu_measured: bool,
    pub(super) avg_cores: f64,
    pub(super) rss_mb: f64,
    pub(super) rss_measured: bool,
    pub(super) bodies_max_single_ms: f64,
    pub(super) bodies_lpt_tail_ratio: f64,
    pub(super) longest_qualifying_lpt_tail: Option<(f64, f64)>,
    pub(super) fsyncs: u64,
    pub(super) inlines: u64,
    pub(super) phase_shares: Vec<PhaseShare>,
    pub(super) top_phases_wall: Vec<PhaseShare>,
    pub(super) top_phases_cpu: Vec<PhaseShare>,
    pub(super) planned_tasks: u64,
    pub(super) entered_tasks: u64,
    pub(super) wasted_entries: u64,
    pub(super) has_waste_telemetry: bool,
    pub(super) has_recognized_telemetry: bool,
    pub(super) has_build_telemetry: bool,
    pub(super) effective_cores: u32,
    /// Present only when every package reported the same positive grant.
    pub(super) observed_workers: Option<u32>,
    pub(super) amdahl_serial_fraction: Option<f64>,
    pub(super) speedup_opportunities: Vec<String>,
    pub(super) alerts: Vec<String>,
}

impl Default for ProfileSummary {
    fn default() -> Self {
        Self {
            wall_ns: 0,
            wall_ms: 0.0,
            cpu_ms: 0.0,
            cpu_measured: false,
            avg_cores: 0.0,
            rss_mb: 0.0,
            rss_measured: false,
            bodies_max_single_ms: 0.0,
            bodies_lpt_tail_ratio: 0.0,
            longest_qualifying_lpt_tail: None,
            fsyncs: 0,
            inlines: 0,
            phase_shares: Vec::new(),
            top_phases_wall: Vec::new(),
            top_phases_cpu: Vec::new(),
            planned_tasks: 0,
            entered_tasks: 0,
            wasted_entries: 0,
            has_waste_telemetry: false,
            has_recognized_telemetry: false,
            has_build_telemetry: false,
            effective_cores: 0,
            observed_workers: None,
            amdahl_serial_fraction: None,
            speedup_opportunities: Vec::new(),
            alerts: Vec::new(),
        }
    }
}

impl ProfileSummary {
    /// Merge sequential builds before ranking. A phase below fifth in every
    /// package can still be the most expensive phase across the entire rung.
    pub(super) fn merge(&mut self, other: &Self) {
        let core_ms = self.avg_cores * self.wall_ms + other.avg_cores * other.wall_ms;
        self.wall_ns = if self.wall_ns == 0 || other.wall_ns == 0 {
            0
        } else {
            self.wall_ns.checked_add(other.wall_ns).unwrap_or(0)
        };
        self.wall_ms = if self.wall_ns > 0 {
            u64_to_f64(self.wall_ns) / 1_000_000.0
        } else {
            // Phase-derived durations have no exact nanosecond measurement.
            self.wall_ms + other.wall_ms
        };
        self.cpu_ms += other.cpu_ms;
        // Partial CPU totals cannot establish parallelism over the combined wall time.
        self.cpu_measured &= other.cpu_measured;
        self.rss_measured &= other.rss_measured;
        if self.observed_workers != other.observed_workers {
            self.observed_workers = None;
        }
        self.effective_cores = self.effective_cores.max(other.effective_cores);
        self.avg_cores =
            if self.cpu_measured && self.wall_ms > 0.0 { core_ms / self.wall_ms } else { 0.0 };
        self.rss_mb = self.rss_mb.max(other.rss_mb);
        let tail = (other.bodies_lpt_tail_ratio, other.bodies_max_single_ms);
        if tail > (self.bodies_lpt_tail_ratio, self.bodies_max_single_ms) {
            (self.bodies_lpt_tail_ratio, self.bodies_max_single_ms) = tail;
        }
        if other.longest_qualifying_lpt_tail > self.longest_qualifying_lpt_tail {
            self.longest_qualifying_lpt_tail = other.longest_qualifying_lpt_tail;
        }
        self.fsyncs = self.fsyncs.saturating_add(other.fsyncs);
        self.inlines = self.inlines.saturating_add(other.inlines);
        self.planned_tasks = self.planned_tasks.saturating_add(other.planned_tasks);
        self.entered_tasks = self.entered_tasks.saturating_add(other.entered_tasks);
        self.wasted_entries = self.wasted_entries.saturating_add(other.wasted_entries);
        self.has_waste_telemetry &= other.has_waste_telemetry;
        self.has_recognized_telemetry |= other.has_recognized_telemetry;
        self.has_build_telemetry |= other.has_build_telemetry;
        let mut phases: BTreeMap<String, PhaseTotals> = BTreeMap::new();
        for phase in self.phase_shares.iter().chain(&other.phase_shares) {
            let total = phases.entry(phase.name.clone()).or_default();
            total.wall_ms += phase.wall_ms;
            total.cpu_ns = total.cpu_ns.saturating_add(phase.self_cpu_ns);
        }
        self.attribute(phases);
    }

    fn attribute(&mut self, phases: BTreeMap<String, PhaseTotals>) {
        let denom = self.wall_ms.max(1e-6);
        self.phase_shares = phases
            .into_iter()
            .map(|(name, phase)| PhaseShare {
                name,
                wall_ms: phase.wall_ms,
                self_cpu_ns: phase.cpu_ns,
                share_pct: (phase.wall_ms.min(denom) / denom) * 100.0,
            })
            .collect();
        self.phase_shares
            .sort_by(|a, b| b.wall_ms.total_cmp(&a.wall_ms).then_with(|| a.name.cmp(&b.name)));
        self.top_phases_wall =
            self.phase_shares.iter().filter(|p| p.wall_ms > 0.0).take(5).cloned().collect();
        self.top_phases_cpu =
            self.phase_shares.iter().filter(|p| p.self_cpu_ns > 0).cloned().collect();
        self.top_phases_cpu
            .sort_by(|a, b| b.self_cpu_ns.cmp(&a.self_cpu_ns).then_with(|| a.name.cmp(&b.name)));
        self.top_phases_cpu.truncate(5);
        self.amdahl_serial_fraction = self
            .observed_workers
            .and_then(|workers| estimate_amdahl_serial_fraction(self.avg_cores, workers));
        self.alerts.clear();
        self.speedup_opportunities.clear();
        if self.wall_ms > 0.0 {
            for p in self.top_phases_wall.iter().filter(|p| p.share_pct > 50.0) {
                if self.wall_ms >= 5.0 {
                    self.alerts.push(format!("🚨 >50% PHASE: {} ({:.1}%)", p.name, p.share_pct));
                }
                self.speedup_opportunities.push(format!(
                    "🚨 >50% speedup: phase {} is {:.1}% of wall",
                    p.name, p.share_pct
                ));
            }
        }
        if self.bodies_lpt_tail_ratio > 0.50 {
            let tail = format!(
                "{:.1}ms (ratio {:.2})",
                self.bodies_max_single_ms, self.bodies_lpt_tail_ratio
            );
            self.alerts.push(format!("🚨 >50% LPT TAIL: {tail}"));
        }
        if let Some((ms, ratio)) = self.longest_qualifying_lpt_tail
            && self.wall_ms > 0.0
            && ms > 0.50 * self.wall_ms
        {
            self.speedup_opportunities
                .push(format!("🚨 >50% speedup: LPT tail {ms:.1}ms (ratio {ratio:.2})"));
        }
        if self.wall_ms > 0.0
            && let Some(s) = self.amdahl_serial_fraction.filter(|&s| s > 0.50)
        {
            self.speedup_opportunities
                .push(format!("🚨 >50% speedup: Amdahl serial fraction s={s:.2}"));
        }
        if self.cpu_measured
            && self.wall_ms >= 200.0
            && let Some(workers) = self.observed_workers.filter(|&n| n >= 4)
            && self.avg_cores > 0.0
            && self.avg_cores < 1.5
        {
            self.alerts
                .push(format!("🚨 LOW PARALLELISM: avg_cores={:.2}/{workers}", self.avg_cores));
        }
    }

    pub(super) fn top_phase_label(&self) -> String {
        match self.top_phases_wall.first() {
            Some(top) => format!("{}({:.0}%)", top.name, top.share_pct),
            None => "-".to_owned(),
        }
    }

    pub(super) fn alert_summary(&self) -> String {
        if self.alerts.is_empty() { "ok".to_owned() } else { self.alerts.join(" | ") }
    }

    fn amdahl_tab(&self) -> String {
        self.amdahl_serial_fraction.map_or_else(|| "null".to_owned(), |s| fmt_tab_f64(s, 4))
    }

    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("wall_ms", json::of(&finite_or(self.wall_ms, 0.0))),
            ("cpu_ms", json::of(&finite_or(self.cpu_ms, 0.0))),
            ("cpu_measured", json::of(&self.cpu_measured)),
            ("avg_cores", json::of(&finite_or(self.avg_cores, 0.0))),
            ("rss_mb", json::of(&finite_or(self.rss_mb, 0.0))),
            ("rss_measured", json::of(&self.rss_measured)),
            ("bodies_max_single_ms", json::of(&finite_or(self.bodies_max_single_ms, 0.0))),
            ("bodies_lpt_tail_ratio", json::of(&finite_or(self.bodies_lpt_tail_ratio, 0.0))),
            ("fsyncs", json::of(&self.fsyncs)),
            ("inlines", json::of(&self.inlines)),
            ("phase_shares", json::list(self.phase_shares.iter().map(PhaseShare::snapshot))),
            ("top_phases_wall", json::list(self.top_phases_wall.iter().map(PhaseShare::snapshot))),
            ("top_phases_cpu", json::list(self.top_phases_cpu.iter().map(PhaseShare::snapshot))),
            ("planned_tasks", json::of(&self.planned_tasks)),
            ("entered_tasks", json::of(&self.entered_tasks)),
            ("wasted_entries", json::of(&self.wasted_entries)),
            ("has_waste_telemetry", json::of(&self.has_waste_telemetry)),
            ("effective_cores", json::of(&self.effective_cores)),
            (
                "amdahl_serial_fraction",
                self.amdahl_serial_fraction.map_or(Value::Null, |s| json::of(&s)),
            ),
            (
                "speedup_opportunities",
                json::list(self.speedup_opportunities.iter().map(|a| json::text(a))),
            ),
            ("alerts", json::list(self.alerts.iter().map(|a| json::text(a)))),
        ])
    }
}

#[derive(Default)]
struct PhaseTotals {
    wall_ms: f64,

    cpu_ns: u64,
}

#[derive(PartialEq)]
enum EngineSection {
    None,
    Phases,
    Stages { seen: u8 },
    Done,
}

const STAGES: [&str; 7] = ["Units", "Scripts", "Outlines", "Names", "Heads", "Bodies", "Lints"];
const CERTIFICATE_STOOD: &str = "certificate stood: nothing the stored answer read moved; no task entered, no page read (the lines record alone), nothing written but the roots renewed (and the journal's checkpoint when due)";

fn parse_ascii_counter<T: std::str::FromStr>(s: &str) -> Option<T> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let Ok(value) = s.parse() else { return None };
    Some(value)
}

fn parse_ascii_u16(s: &str) -> Option<u16> {
    parse_ascii_counter(s)
}

fn parse_ascii_u32(s: &str) -> Option<u32> {
    parse_ascii_counter(s)
}

fn parse_ascii_u64(s: &str) -> Option<u64> {
    parse_ascii_counter(s)
}

fn valid_engine_finish(line: &str) -> bool {
    let Some(fields) = line.strip_suffix(" ms") else { return false };
    let mut fields = fields.split(", ");
    let mut number = |label: &str| fields.next()?.strip_prefix(label);
    number("finish: owed cells ").and_then(parse_ascii_u32).is_some()
        && number("settled ").and_then(parse_ascii_u32).is_some()
        && number("saw calls ").and_then(parse_ascii_u64).is_some()
        && number("reads compared ").and_then(parse_ascii_u64).is_some()
        && number("").and_then(parse_ascii_u64).is_some()
        && fields.next().is_none()
}

fn engine_phase_counts(line: &str) -> Option<(usize, u64, u64)> {
    let (name, planned, entered) = engine_counts(line)?;
    let mut fields = name.split_whitespace();
    let name = fields.next()?;
    let index = STAGES.iter().position(|&stage| stage == name)?;
    parse_ascii_u16(fields.next()?)?;
    fields.next().is_none().then_some((index, planned, entered))
}

fn engine_counts(line: &str) -> Option<(&str, u64, u64)> {
    let (name, counts) = line.split_once(':')?;
    if name.trim().is_empty() {
        return None;
    }
    let mut cols = counts.split_whitespace();
    let first = parse_ascii_u32(cols.next()?)?;
    let second = parse_ascii_u32(cols.next()?)?;
    cols.next().is_none().then_some((name, u64::from(first), u64::from(second)))
}

fn duration_ns(raw: &str) -> Option<u64> {
    let (value, unit) = raw.split_at(raw.find(|c: char| c.is_ascii_alphabetic())?);
    duration_parts_ns(value, unit)
}

fn duration_parts_ns(value: &str, unit: &str) -> Option<u64> {
    let factor = match unit {
        "ns" => 1e-9,
        "us" => 1e-6,
        "ms" => 1e-3,
        "s" => 1.0,
        _ => return None,
    };
    let Ok(amount) = value.trim().parse::<f64>() else { return None };
    let Ok(duration) = std::time::Duration::try_from_secs_f64(amount * factor) else { return None };
    let Ok(ns) = u64::try_from(duration.as_nanos()) else { return None };
    Some(ns)
}

/// The meter writes either "user 180ms sys 20ms" or comma-separated
/// counters with a trailing label. Ignore instructions, waits and I/O.
fn phase_cpu_ns(metrics: &str) -> u64 {
    if let Some(ns) = parse_kv_u64(metrics, "self_cpu_ns") {
        return ns;
    }
    let mut total = 0_u64;
    for counter in metrics.split(',').map(str::trim) {
        if let Some(value) = counter.strip_suffix(" user").or_else(|| counter.strip_suffix(" sys"))
        {
            if let Some(ns) = duration_ns(value) {
                total = total.saturating_add(ns);
            }
        } else {
            let mut tokens = counter.split_whitespace();
            while let Some(label) = tokens.next() {
                if !matches!(label, "user" | "sys") {
                    continue;
                }
                if let Some(ns) = tokens.next().and_then(duration_ns) {
                    total = total.saturating_add(ns);
                }
            }
        }
    }
    total
}

fn phase_name(name: &str) -> String {
    let normalized = name.split_whitespace().collect::<Vec<_>>().join("_");
    canonical_phase(&normalized).to_owned()
}

fn canonical_phase(name: &str) -> &str {
    match name {
        "build_jit_launcher" => "launcher",
        "export_lto" => "lto",
        "export_link" => "link",
        "export_assemble" => "assemble",
        "export_walk" => "walk",
        "export_verify" => "verify",
        "export_io" => "io",
        other => other,
    }
}

fn phase_used(rest: &str) -> Option<(&str, &str)> {
    if let Some((name, metrics)) = rest.rsplit_once(": used:") {
        if metrics.contains(": not metered:") {
            return None;
        }
        // A trailing "waited:" belongs to the metrics. Require a counter before
        // any further colon so "scan: used: units: user 3ms" stays compact.
        let counters = metrics.split_once(':').map_or(metrics, |(head, _)| head);
        if phase_cpu_ns(counters) > 0 || meter_fsyncs(counters) > 0 {
            return Some((name, metrics));
        }
    }
    // Compact rows have no marker. Either marker can occur inside the phase name.
    let (prefix, tail) = rest.rsplit_once(':')?;
    if !prefix.ends_with(": not metered")
        && matches!(tail.split_whitespace().next(), Some("user" | "sys"))
        && phase_cpu_ns(tail) > 0
    {
        return Some((prefix, tail));
    }
    (!rest.contains(": not metered:") && !rest.contains(": used:")).then_some((prefix, tail))
}

fn worker_count(line: &str, key: &str) -> Option<u32> {
    let Ok(n) = u32::try_from(parse_kv_u64(line, key)?) else { return None };
    (n > 0).then_some(n)
}

/// The meter groups thousands with commas, so keep count tokens intact.
fn meter_fsyncs(metrics: &str) -> u64 {
    let mut previous = "";
    for token in metrics.split_whitespace() {
        if token.trim_end_matches([',', ';', ')']) == "fsync"
            && let Ok(count) = previous.replace(',', "").parse::<u64>()
        {
            return count;
        }
        previous = token;
    }
    0
}

/// Reconciliation prints "user <accounted> of <process>" and similarly for sys.
/// Compact profiles give only the process duration, with the unit attached.
fn meter_cpu_ns(metrics: &str) -> Option<u64> {
    fn duration<'a>(tokens: &mut impl Iterator<Item = &'a str>) -> Option<u64> {
        let value = tokens.next()?.trim_end_matches([',', ';']);
        if value.ends_with('s') {
            return duration_ns(value);
        }
        let unit = tokens.next()?.trim_end_matches([',', ';']);
        duration_parts_ns(value, unit)
    }

    let reconciliation = metrics.contains(" of ") || metrics.contains("unavailable");
    let mut user = None;
    let mut sys = None;
    let mut tokens = metrics.split_whitespace().peekable();
    while let Some(label) = tokens.next() {
        if matches!(label, "user" | "sys") {
            let accounted = duration(&mut tokens)?;
            let process = if reconciliation {
                tokens.next_if_eq(&"of")?;
                duration(&mut tokens)?
            } else {
                accounted
            };
            if label == "user" {
                user = Some(process);
            } else {
                sys = Some(process);
            }
        }
    }
    match (user, sys) {
        (Some(user), Some(sys)) => Some(user.saturating_add(sys)),
        (Some(ns), None) | (None, Some(ns)) => (!reconciliation).then_some(ns),
        (None, None) => None,
    }
}

/// Synthetic profiles specify their elapsed time in milliseconds.
pub(super) fn parse_profile_summary(
    profile_text: &str,
    measured_wall_ms: f64,
    measured_cpu_ms: f64,
    measured_rss_bytes: u64,
    logical_cores: u32,
) -> ProfileSummary {
    let wall_ns = std::time::Duration::try_from_secs_f64(measured_wall_ms / 1000.0)
        .map_or(0, |duration| u64::try_from(duration.as_nanos()).unwrap_or(u64::MAX));
    parse_profile_with_start(
        profile_text,
        "",
        wall_ns,
        Some(measured_cpu_ms),
        Some(measured_rss_bytes),
        logical_cores,
    )
}

/// Engine accounting belongs to the profile. Phase summaries can occur in both logs.
pub(super) fn parse_profile_with_start(
    profile_text: &str,
    start_text: &str,
    wall_ns: u64,
    measured_cpu_ms: Option<f64>,
    measured_rss_bytes: Option<u64>,
    logical_cores: u32,
) -> ProfileSummary {
    let mut engine = EngineSection::None;
    let mut stages_sections = 0_u32;
    let mut stages_invalid = false;
    let mut phases_invalid = false;
    let mut saw_engine_phases = false;
    let mut phase_entered = [0_u64; STAGES.len()];
    let mut stage_entered = [0_u64; STAGES.len()];
    let mut stage_waste = 0_u64;
    let mut explicit_waste: Option<u64> = None;
    let mut explicit_waste_invalid = false;
    let mut driver_count = 0_usize;
    let mut certificate_driver = false;
    let mut certificate_stood = None;
    let mut granted_workers = None;
    let mut summary = ProfileSummary {
        wall_ns,
        cpu_measured: measured_cpu_ms.is_some(),
        rss_measured: measured_rss_bytes.is_some(),
        rss_mb: u64_to_f64(measured_rss_bytes.unwrap_or_default()) / (1024.0 * 1024.0),
        ..ProfileSummary::default()
    };
    let mut parsed_avg_cores: Option<f64> = None;
    // Rank by ratio for display, by elapsed time for potential wall savings.
    let mut lpt_tail: Option<(f64, f64)> = None;

    for raw_line in profile_text.lines() {
        let line = raw_line.trim();
        if line.starts_with("driver:") {
            driver_count = driver_count.saturating_add(1);
            certificate_driver |= line == "driver: certificate";
        }
        if line.starts_with("certificate stood:") {
            certificate_stood = Some(certificate_stood.is_none() && raw_line == CERTIFICATE_STOOD);
        }
        if line.starts_with("engine stages") {
            stages_sections = stages_sections.saturating_add(1);
            stages_invalid |= engine == EngineSection::Done
                || stages_sections > 1
                || !matches!(
                    line,
                    "engine stages (entered, identical)"
                        | "engine stages (entered, of which identical: the same bytes again)"
                );
            engine = EngineSection::Stages { seen: 0 };
        } else if line.starts_with("engine phases") {
            phases_invalid |= engine == EngineSection::Done
                || saw_engine_phases
                || !matches!(
                    line,
                    "engine phases (stage, wave: planned, entered)"
                        | "engine phases (planned, entered)"
                );
            saw_engine_phases = true;
            stages_invalid |= stages_sections > 0;
            engine = EngineSection::Phases;
        } else if line.starts_with("finish:") {
            match engine {
                EngineSection::None | EngineSection::Phases | EngineSection::Done => {
                    stages_invalid = true
                }
                EngineSection::Stages { .. } => {
                    stages_invalid |= !valid_engine_finish(raw_line);
                    if !stages_invalid {
                        summary.wasted_entries = stage_waste;
                    }
                }
            }
            engine = EngineSection::Done;
        } else if let EngineSection::Stages { seen } = &mut engine {
            // The engine emits at most one row per Stage::ALL member.
            if let Some((name, entered, identical)) = engine_counts(line)
                && let Some(index) = STAGES.iter().position(|&stage| stage == name)
                && *seen & (1 << index) == 0
                && entered > 0
                && identical <= entered
                && let Some(total) = stage_entered.get_mut(index)
            {
                *seen |= 1 << index;
                *total = entered;
                stage_waste = stage_waste.saturating_add(identical);
            } else {
                stages_invalid = true;
            }
        } else if engine == EngineSection::Phases && !line.is_empty() {
            if let Some((index, planned, entered)) = engine_phase_counts(line)
                && let Some(total) = phase_entered.get_mut(index)
                && let Some(sum) = total.checked_add(entered)
            {
                *total = sum;
                summary.planned_tasks = summary.planned_tasks.saturating_add(planned);
                summary.entered_tasks = summary.entered_tasks.saturating_add(entered);
            } else {
                phases_invalid = true;
            }
        }
        match parse_wasted_entries_kv(line) {
            WasteKv::Absent => {}
            WasteKv::Value(total) => explicit_waste = explicit_waste.max(Some(total)),
            WasteKv::Malformed => explicit_waste_invalid = true,
        }
        if line.starts_with("bodies:")
            && let Some(count) =
                line.split_once(" run(s) on ").and_then(|(_, rest)| rest.strip_suffix(" worker(s)"))
            && let Ok(n) = count.trim().parse::<u32>()
            && n > 0
        {
            granted_workers = Some(n);
        }
        if let Some(n) = worker_count(line, "granted_workers") {
            granted_workers = Some(n);
        }
        if let Some(n) = worker_count(line, "workers") {
            summary.observed_workers = Some(n);
        }
        // LPT tail summary emitted by `engine_bodies`:
        // `bodies: lpt tail: bodies_max_single_ms=12.3 bodies_lpt_tail_ratio=0.45 (wall_over_ideal=...)`
        if let Some(duration) = parse_kv_f64(line, "bodies_max_single_ms")
            && let Some(ratio) = parse_kv_f64(line, "bodies_lpt_tail_ratio")
            && duration >= 0.0
            && ratio >= 0.0
        {
            if Some((ratio, duration)) > lpt_tail {
                lpt_tail = Some((ratio, duration));
            }
            if ratio > 0.50 && Some((duration, ratio)) > summary.longest_qualifying_lpt_tail {
                summary.longest_qualifying_lpt_tail = Some((duration, ratio));
            }
        }
        if let Some(v) = parse_kv_f64(line, "avg_cores") {
            parsed_avg_cores = Some(v);
        }

        if let Some(v) =
            parse_kv_u64(line, "inlines").or_else(|| parse_kv_u64(line, "inline_count"))
        {
            summary.inlines = summary.inlines.max(v);
        }
    }

    if let Some(tail) = lpt_tail {
        (summary.bodies_lpt_tail_ratio, summary.bodies_max_single_ms) = tail;
    }
    let mut sources = PhaseSources::new();
    let (profile_ns, profile_seen) = collect_phases(profile_text, &mut sources, &mut summary);
    let (start_ns, start_seen) = collect_phases(start_text, &mut sources, &mut summary);
    summary.has_build_telemetry = start_seen;
    let meter_ns = profile_ns.max(start_ns);
    let (phases, phase_sum) = ranked_phases(sources);
    let wall_ms = if wall_ns > 0 { u64_to_f64(wall_ns) / 1_000_000.0 } else { phase_sum };
    let meter_cpu_ms = u64_to_f64(meter_ns) / 1_000_000.0;
    let cpu_ms = finite_or(measured_cpu_ms.unwrap_or_default(), 0.0).max(meter_cpu_ms);
    summary.observed_workers = granted_workers.or(summary.observed_workers);
    summary.effective_cores = summary.observed_workers.unwrap_or(logical_cores);
    let cores_cap = f64::from(summary.effective_cores.max(1));
    let avg_cores = if !summary.cpu_measured {
        0.0
    } else if let Some(v) = parsed_avg_cores.filter(|&v| v >= 0.0) {
        v.min(cores_cap)
    } else if wall_ms > 1e-6 && cpu_ms > 0.0 {
        (cpu_ms / wall_ms).clamp(0.0, cores_cap)
    } else {
        0.0
    };

    summary.wall_ms = wall_ms;
    summary.cpu_ms = cpu_ms;
    summary.avg_cores = avg_cores;
    // An explicit total may repeat the complete table. Never include partial rows.
    let valid_engine = !stages_invalid
        && !phases_invalid
        && (!saw_engine_phases
            || (engine == EngineSection::Done && phase_entered == stage_entered));
    let valid_stages = stages_sections == 1 && valid_engine && engine == EngineSection::Done;
    if !saw_engine_phases && valid_stages {
        summary.entered_tasks = stage_entered.into_iter().fold(0_u64, u64::saturating_add);
    }
    let explicit_wasted = explicit_waste.unwrap_or_default();
    let no_engine =
        !saw_engine_phases && stages_sections == 0 && !phases_invalid && !stages_invalid;
    let valid_certificate = driver_count == 1
        && certificate_driver
        && certificate_stood == Some(true)
        && no_engine
        && summary.entered_tasks == 0
        && summary.wasted_entries == 0
        && explicit_wasted == 0;
    summary.wasted_entries = summary.wasted_entries.max(explicit_wasted);
    summary.has_waste_telemetry = !explicit_waste_invalid
        && if certificate_driver || certificate_stood.is_some() {
            valid_certificate
        } else {
            valid_stages || (no_engine && explicit_waste.is_some())
        };
    summary.has_recognized_telemetry =
        profile_seen || start_seen || valid_stages || valid_certificate;
    summary.attribute(phases);
    summary
}

fn strip_grouping_delims(token: &str) -> &str {
    let mut s = token.trim_end_matches([',', ';']);
    if let Some((key, value)) = s.split_once('=') {
        // A group can span several tokens. Count its two ends independently.
        let opens = key.matches('(').count().saturating_sub(key.matches(')').count());
        let closes = value.matches(')').count().saturating_sub(value.matches('(').count());
        for _ in 0..opens {
            let Some(inner) = s.strip_prefix('(') else { break };
            s = inner;
        }
        for _ in 0..closes {
            let Some(inner) = s.strip_suffix(')') else { break };
            s = inner;
        }
    }
    s
}

type PhaseSources = BTreeMap<&'static str, BTreeMap<String, PhaseTotals>>;

#[derive(Clone, Copy)]
enum EngineTimes {
    Waves,
    Stages,
}

impl EngineTimes {
    fn row(self, line: &str) -> Option<(&'static str, String, f64)> {
        let (label, values) = line.split_once(':')?;
        let mut label = label.split_whitespace();
        let stage = label.next()?;
        if !STAGES.contains(&stage) {
            return None;
        }
        let mut fields = values.split_whitespace();
        let (source, name) = match self {
            Self::Waves => {
                let wave = parse_ascii_u16(label.next()?)?;
                ("engine waves", format!("engine.{stage}.{wave}"))
            }
            Self::Stages => {
                parse_ascii_u32(fields.next()?)?;
                ("engine stages", format!("engine.{stage}"))
            }
        };
        let metric = |raw: &str| {
            let Ok(value) = raw.parse::<f64>() else { return None };
            (value.is_finite() && value >= 0.0).then_some(value)
        };
        let wall = metric(fields.next()?)?;
        // Summed task durations are worker wall clocks, not self CPU.
        metric(fields.next()?)?;
        metric(fields.next()?)?;
        metric(fields.next()?)?;
        let tasks = fields.next()?;
        match self {
            Self::Waves => {
                parse_ascii_u32(tasks.strip_suffix(';')?)?;
                metric(fields.next()?)?;
            }
            Self::Stages => {
                parse_ascii_u32(tasks)?;
            }
        }
        (label.next().is_none() && fields.next().is_none()).then_some((source, name, wall))
    }
}

/// Return this log's largest process CPU total and whether it yielded a phase or meter.
fn collect_phases(
    text: &str,
    logs: &mut PhaseSources,
    summary: &mut ProfileSummary,
) -> (u64, bool) {
    // Sum repeated rows within each source before reconciling overlapping totals.
    let mut sources = PhaseSources::new();
    let mut explicit_fsyncs = 0_u64;
    let mut fsyncs = 0_u64;
    let mut meter_ns = 0_u64;
    let mut recognized = false;
    let mut timing = None;
    for line in text.lines().map(str::trim) {
        if line.starts_with("engine phase times (") {
            timing = Some(EngineTimes::Waves);
            continue;
        }
        if line.starts_with("engine stage times (") {
            timing = Some(EngineTimes::Stages);
            continue;
        }
        if let Some(section) = timing {
            if let Some((source, name, wall)) = section.row(line) {
                let phase = sources.entry(source).or_default().entry(name).or_default();
                phase.wall_ms = (phase.wall_ms + wall).min(f64::MAX);
                continue;
            }
            // Slowest tasks and wall accounting are nested under a wave.
            if matches!(section, EngineTimes::Waves)
                && (line.starts_with("wall ") || line.split_whitespace().nth(1) == Some("ms"))
            {
                continue;
            }
            timing = None;
        }
        if let Some(metrics) = line
            .strip_prefix("meter")
            .and_then(|rest| rest.strip_prefix(char::is_whitespace))
            .and_then(|rest| rest.trim_start().strip_prefix("accounted of the process's totals:"))
        {
            let resident =
                metrics.split_once("most resident ").and_then(|(_, after)| parse_size_to_mb(after));
            if let Some(mb) = resident {
                summary.rss_measured = true;
                summary.rss_mb = summary.rss_mb.max(mb);
            }
            let cpu = meter_cpu_ns(metrics);
            summary.cpu_measured |= cpu.is_some();
            recognized |= cpu.is_some() || resident.is_some();
            meter_ns = meter_ns.max(cpu.unwrap_or_default());
        }
        if let Some(v) = parse_kv_u64(line, "fsyncs").max(parse_kv_u64(line, "fsync")) {
            explicit_fsyncs = explicit_fsyncs.max(v);
        }
        let metered = if let Some(rest) = line.strip_prefix("phase used ") {
            phase_used(rest).map(|(name, metrics)| ("phase used", name, metrics))
        } else if let Some(rest) = line.strip_prefix("beside ")
            && let Some((kind, stretches)) = rest.split_once(", ")
            && let Some((_, metrics)) = stretches.split_once(" stretches on other threads:")
        {
            let metrics = metrics.trim_start();
            Some(("beside", kind, metrics.strip_prefix("used:").unwrap_or(metrics)))
        } else {
            None
        };
        if let Some((source, name, metrics)) = metered
            && !name.trim().is_empty()
        {
            fsyncs = fsyncs.saturating_add(meter_fsyncs(metrics));
            let cpu_ns = phase_cpu_ns(metrics);
            if cpu_ns > 0 {
                let phase = sources.entry(source).or_default().entry(phase_name(name)).or_default();
                phase.cpu_ns = phase.cpu_ns.saturating_add(cpu_ns);
            }
        }

        // These process counters span both startup intervals.
        if let Some(rest) = line.strip_prefix("before main ") {
            let cpu_ns = rest
                .split('·')
                .filter_map(|field| {
                    let field = field.trim();
                    let value = field
                        .strip_prefix("user ns ")
                        .or_else(|| field.strip_prefix("system ns "))?;
                    parse_ascii_u64(value)
                })
                .fold(0_u64, u64::saturating_add);
            if cpu_ns > 0 {
                let phase = sources
                    .entry("before main")
                    .or_default()
                    .entry("before_main".to_owned())
                    .or_default();
                phase.cpu_ns = phase.cpu_ns.saturating_add(cpu_ns);
            }
        }

        // Main `phases` line with nanosecond segments separated by `·`.
        if let Some(rest) = line.strip_prefix("phases ") {
            let phases = sources.entry("phases").or_default();
            for seg in rest.split('·') {
                let s = seg.trim();
                if s == "process start unknown" || s.starts_with("in main ") {
                    continue;
                }
                let Some((prefix, last)) = s.rsplit_once(' ') else { continue };
                let suffix =
                    last.strip_prefix('(').and_then(|v| v.strip_suffix(')')).unwrap_or(last);
                let (wall, cpu_ns) = if let Some(raw) = suffix.strip_prefix("self_cpu_ns=") {
                    let Ok(ns) = raw.parse::<u64>() else { continue };
                    (prefix.trim_end(), ns)
                } else {
                    (s, 0)
                };
                let Some((name, ns)) = wall.rsplit_once(' ') else { continue };
                let Ok(ns) = ns.trim().parse::<u64>() else { continue };
                let name = phase_name(name);
                if !name.is_empty() {
                    let ms = u64_to_f64(ns) / 1_000_000.0;
                    let phase = phases.entry(name).or_default();
                    phase.wall_ms = (phase.wall_ms + ms).min(f64::MAX);
                    phase.cpu_ns = phase.cpu_ns.saturating_add(cpu_ns);
                }
            }
        }

        // Sub-phase millisecond breakdowns (`build phases`, `lto phases`, `link phases`, `run phases`).
        if let Some(source) = ["build phases", "lto phases", "link phases", "run phases"]
            .into_iter()
            .find(|&source| {
                line.strip_prefix(source).is_some_and(|rest| rest.starts_with(char::is_whitespace))
            })
        {
            let phases = sources.entry(source).or_default();
            let mut current: Option<&str> = None;
            for token in line.split_whitespace() {
                let clean = strip_grouping_delims(token);
                let Some((k, v)) = clean.split_once('=') else {
                    current = None;
                    continue;
                };
                if k == "self_cpu_ns" {
                    let phase = current.and_then(|name| phases.get_mut(name));
                    if let (Some(phase), Ok(ns)) = (phase, v.parse::<u64>()) {
                        phase.cpu_ns = phase.cpu_ns.saturating_add(ns);
                    }
                    continue;
                }
                current = None;
                let (name, raw) = if let Some(raw) = v.strip_suffix("ms") {
                    (k, raw)
                } else if let Some(base) = k.strip_suffix("_ms") {
                    (base, v)
                } else {
                    continue;
                };
                let Ok(ms) = raw.parse::<f64>() else { continue };
                if ms.is_finite() && ms >= 0.0 && !name.is_empty() {
                    let name = canonical_phase(name);
                    let phase = phases.entry(name.to_owned()).or_default();
                    phase.wall_ms = (phase.wall_ms + ms).min(f64::MAX);
                    current = Some(name);
                }
            }
        }
    }

    // Worker and caller counters are disjoint. Other summaries and the other log
    // may repeat the same total, so reconcile those only after adding the two.
    if let Some(workers) = sources.remove("beside") {
        let callers = sources.entry("phase used").or_default();
        for (name, worker) in workers {
            let caller = callers.entry(name).or_default();
            caller.cpu_ns = caller.cpu_ns.saturating_add(worker.cpu_ns);
        }
    }
    for (source, totals) in sources {
        recognized |= !totals.is_empty();
        for (name, total) in totals {
            let phase = logs.entry(source).or_default().entry(name).or_default();
            phase.wall_ms = phase.wall_ms.max(total.wall_ms);
            phase.cpu_ns = phase.cpu_ns.max(total.cpu_ns);
        }
    }
    summary.fsyncs = summary.fsyncs.max(fsyncs).max(explicit_fsyncs);
    (meter_ns, recognized)
}

/// Rank every build interval and independent mark. Only disjoint intervals
/// contribute to the wall estimate when no measured wall clock is available.
fn ranked_phases(mut logs: PhaseSources) -> (BTreeMap<String, PhaseTotals>, f64) {
    let stages = logs.remove("engine stages").unwrap_or_default();
    let mut waves = logs.remove("engine waves").unwrap_or_default();
    let mut cpu = logs.remove("phase used").unwrap_or_default();
    let marks = logs.remove("phases").unwrap_or_default();
    let mut ranked = logs.remove("build phases").unwrap_or_default();
    // The AOT exporter prints the same assembly and I/O clocks in both rows.
    // Merge those before summing the build timeline and qualify the remaining
    // link breakdown so it stays distinct from the shared clocks.
    let mut shared_link = false;
    if !ranked.is_empty()
        && let Some(link) = logs.get_mut("link phases")
    {
        for name in ["assemble", "io"] {
            if let Some(detail) = link.remove(name) {
                let build = ranked.entry(name.to_owned()).or_default();
                build.wall_ms = build.wall_ms.max(detail.wall_ms);
                build.cpu_ns = build.cpu_ns.max(detail.cpu_ns);
                shared_link = true;
            }
        }
    }
    // Qualify ambiguous detail names before merging counters. A matching plain
    // nanosecond mark and a unique detail describe the same interval.
    let mut details = Vec::new();
    for (&source, rows) in &logs {
        for (name, row) in rows {
            let collision = ranked.contains_key(name)
                || logs.iter().any(|(&other, phases)| other != source && phases.contains_key(name));
            let qualify_link = shared_link && source == "link phases" && !collision;
            let key = if collision || qualify_link {
                format!("{}.{name}", source.trim_end_matches(" phases"))
            } else {
                name.clone()
            };
            details.push((source, key, row, qualify_link.then_some(name)));
        }
    }
    let front = ranked.contains_key("front");
    let walk = ranked.contains_key("walk");
    let launcher_probe = |name: &str| {
        name.starts_with("build_jit_launcher_")
            || matches!(
                name,
                "build_jit_output_missing_or_resized"
                    | "build_jit_output_not_executable"
                    | "build_jit_output_digest_changed"
                    | "build_jit_slot_invalid"
                    | "build_jit_cert_changed"
                    | "build_jit_executable_changed"
                    | "build_jit_checkout_changed"
                    | "build_jit_home_changed"
                    | "build_jit_sdk_changed"
                    | "build_jit_toolchain_changed"
                    | "build_jit_pgo_key_changed"
                    | "build_jit_template_changed"
                    | "build_jit_manifest_changed"
            )
    };
    // Build clocks truncate to milliseconds. Sum the disjoint marks before
    // comparing with the inclusive clock, keeping each detail for ranking.
    let inclusive_link = ranked.contains_key("link");
    let mut launcher_ms = 0.0;
    let mut link_ms = 0.0;
    for (name, mark) in marks {
        if name == "launcher" || launcher_probe(&name) {
            launcher_ms += mark.wall_ms;
        }
        if matches!(name.as_str(), "assemble" | "link" | "io") {
            link_ms += mark.wall_ms;
        }
        if mark.cpu_ns > 0 {
            let counter = cpu.entry(name.clone()).or_default();
            counter.cpu_ns = counter.cpu_ns.max(mark.cpu_ns);
        }
        let key = if front && name == "build_front" { "front".to_owned() } else { name };
        let phase = ranked.entry(key).or_default();
        phase.wall_ms = phase.wall_ms.max(mark.wall_ms);
    }
    if let Some(launcher) = ranked.get_mut("launcher") {
        launcher.wall_ms = launcher.wall_ms.max(launcher_ms.min(f64::MAX));
    }
    if inclusive_link && let Some(link) = ranked.get_mut("link") {
        link.wall_ms = link.wall_ms.max(link_ms.min(f64::MAX));
    }
    let has_front = ranked.contains_key("front");
    let has_launcher = ranked.contains_key("launcher");
    let mut wall_ms = ranked
        .iter()
        .filter(|(name, _)| match name.as_str() {
            "export_front"
            | "export_body_ids"
            | "export_crates"
            | "build_jit_crates"
            | "build_jit_body_ids"
            | "build_jit_roots"
            | "build_jit_stub_walk"
            | "build_jit_pgo_prewarm"
            | "build_jit_pgo_frontier_reused" => !has_front,
            name if launcher_probe(name) => !has_launcher,
            "verify" => !walk,
            "assemble" | "io" => !inclusive_link,
            _ => true,
        })
        .fold(0.0_f64, |sum, (_, phase)| (sum + phase.wall_ms).min(f64::MAX));
    let use_details = ranked.is_empty();
    // CPU meters can identify hot intervals even without a matching wall row.
    for (name, counter) in cpu {
        let phase = ranked.entry(name).or_default();
        phase.cpu_ns = phase.cpu_ns.max(counter.cpu_ns);
    }
    // Prefer the build/mark timeline for fallback wall, then the run timeline,
    // then the LTO and link breakdowns. All details still compete for ranking.
    let has_run = logs.contains_key("run phases");
    for (source, key, row, alias) in details {
        if use_details && (!has_run || source == "run phases") {
            wall_ms = (wall_ms + row.wall_ms).min(f64::MAX);
        }
        let matching = alias.and_then(|name| ranked.remove(name)).unwrap_or_default();
        let phase = ranked.entry(key).or_default();
        phase.wall_ms = phase.wall_ms.max(row.wall_ms).max(matching.wall_ms);
        phase.cpu_ns = phase.cpu_ns.max(row.cpu_ns).max(matching.cpu_ns);
    }
    // The stage cover and its waves can overlap each other and the build
    // timeline. Rank them only after computing the disjoint wall estimate.
    waves.retain(|name, _| {
        name.rsplit_once('.').is_none_or(|(stage, _)| !stages.contains_key(stage))
    });
    for (name, row) in waves.into_iter().chain(stages) {
        let phase = ranked.entry(name).or_default();
        phase.wall_ms = phase.wall_ms.max(row.wall_ms);
    }
    (ranked, wall_ms)
}

pub(super) fn curriculum_cases() -> Vec<SelftestCase> {
    let mut profile = parse_profile_summary(
        "granted_workers=8
engine phases (stage, wave: planned, entered)
  Outlines    0:  10  8
  Bodies    1:   6  5
engine stages (entered, of which identical: the same bytes again)
  Outlines: 8 2
  Bodies: 5 1
finish: owed cells 0, settled 0, saw calls 0, reads compared 0, 0 ms
unrelated: 7 9
phases       bodies 650000000 · layout 3000000 self_cpu_ns=600000 · front 125000000 · verify 51000000 self_cpu_ns=500000 · emit 30000000 · write 4000000 · setup 8000000
lto phases   emit=30ms
link phases  write=4ms
run phases   setup_ms=8
phase used   front: user 180ms sys 20ms
phase used   emit: used: 310 us user, 90 us sys, 0 waits
phase used   setup: used: 1.2 G instr, 1.1 s user, 20 ms sys, 17 stat 4 ms
phase used   write: used: 150 ns user, 50 ns sys
bodies: lpt tail: bodies_max_single_ms=540 bodies_lpt_tail_ratio=0.60",
        1000.0,
        1250.0,
        0,
        8,
    );
    let wall: Vec<_> = profile.top_phases_wall.iter().map(|p| p.name.as_str()).collect();
    let cpu: Vec<_> =
        profile.top_phases_cpu.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
    let ranks = SelftestCase {
        name: "profile_wall_cpu_and_engine",
        passed: wall == ["bodies", "front", "verify", "emit", "setup"]
            && profile.top_phases_cpu.len() == 5
            && cpu
                == [
                    ("setup", 1_120_000_000),
                    ("front", 200_000_000),
                    ("layout", 600_000),
                    ("verify", 500_000),
                    ("emit", 400_000),
                ]
            && profile.planned_tasks == 16
            && profile.entered_tasks == 13
            && profile.has_waste_telemetry
            && profile.wasted_entries == 3,
        detail: format!("wall={wall:?} cpu={cpu:?} wasted={}", profile.wasted_entries),
    };
    let opportunities = SelftestCase {
        name: "profile_speedup_opportunities",
        passed: profile.amdahl_serial_fraction.is_some_and(|s| (s - 27.0 / 35.0).abs() < 1e-9)
            && estimate_amdahl_serial_fraction(1.0, 1).is_none()
            && [0.0, -1.0, f64::NAN, f64::INFINITY]
                .iter()
                .all(|&v| estimate_amdahl_serial_fraction(v, 8).is_none())
            && estimate_amdahl_serial_fraction(16.0, 8) == Some(0.0)
            && ["phase bodies", "LPT tail", "Amdahl serial fraction"].iter().all(|keyword| {
                profile
                    .speedup_opportunities
                    .iter()
                    .any(|line| line.starts_with("🚨 >50% speedup: ") && line.contains(*keyword))
            }),
        detail: profile.speedup_opportunities.join(" | "),
    };
    let other = parse_profile_summary(
        "link phases write=750ms self_cpu_ns=1200000000\nwasted_entries=4",
        1000.0,
        2500.0,
        0,
        8,
    );
    profile.merge(&other);
    let combined = SelftestCase {
        name: "profile_merge_before_ranking",
        passed: (profile.wall_ms - 2000.0).abs() < 1e-9
            && (profile.cpu_ms - 3750.0).abs() < 1e-9
            && (profile.avg_cores - 1.875).abs() < 1e-9
            && profile.has_waste_telemetry
            && profile.wasted_entries == 7
            && profile.alerts.iter().any(|a| a.contains(">50% LPT TAIL"))
            && !profile.speedup_opportunities.iter().any(|a| a.contains("LPT tail"))
            && profile
                .top_phases_wall
                .first()
                .is_some_and(|p| p.name == "write" && (p.wall_ms - 754.0).abs() < 1e-9)
            && profile.top_phases_cpu.first().is_some_and(|p| p.self_cpu_ns == 1_200_000_200)
            && !profile.alerts.iter().any(|a| a.contains(">50% PHASE")),
        detail: format!("top={} wasted={}", profile.top_phase_label(), profile.wasted_entries),
    };
    vec![ranks, opportunities, combined]
}

fn parse_kv_f64(line: &str, key: &str) -> Option<f64> {
    for token in line.split_whitespace() {
        let clean = token.trim_matches(['(', ')', ',', ';']);
        let Some((k, v)) = clean.split_once('=') else { continue };
        if k == key
            && let Ok(parsed) = v.trim_end_matches("ms").parse::<f64>()
            && parsed.is_finite()
        {
            return Some(parsed);
        }
    }
    None
}

enum WasteKv {
    Absent,
    Value(u64),
    Malformed,
}

fn parse_wasted_entries_kv(line: &str) -> WasteKv {
    let mut largest = None;
    for raw in kv_values(line, "wasted_entries") {
        let Ok(value) = raw.parse::<u64>() else { return WasteKv::Malformed };
        if !raw.bytes().all(|b| b.is_ascii_digit()) {
            return WasteKv::Malformed;
        }
        largest = largest.max(Some(value));
    }
    largest.map_or(WasteKv::Absent, WasteKv::Value)
}

fn kv_values<'a>(line: &'a str, key: &'a str) -> impl Iterator<Item = &'a str> {
    line.split_whitespace().filter_map(move |token| {
        let (k, v) = token.trim_matches(['(', ')', ',', ';']).split_once('=')?;
        (k == key).then_some(v)
    })
}

fn parse_kv_u64(line: &str, key: &str) -> Option<u64> {
    let mut largest = None;
    for raw in kv_values(line, key) {
        if let Ok(value) = raw.parse::<u64>() {
            largest = largest.max(Some(value));
        }
    }
    largest
}

fn parse_size_to_mb(raw: &str) -> Option<f64> {
    let mut parts = raw.split_whitespace();
    let Ok(num) = parts.next()?.parse::<f64>() else { return None };
    if !num.is_finite() || num < 0.0 {
        return None;
    }
    let unit = parts.next().unwrap_or("B").trim_end_matches(|c: char| !c.is_ascii_alphabetic());
    let mb = match unit {
        "TB" => num * (1_000_000_000_000.0 / 1_048_576.0),
        "GB" => num * (1_000_000_000.0 / 1_048_576.0),
        "MB" => num * (1_000_000.0 / 1_048_576.0),
        "kB" | "KB" => num * (1_000.0 / 1_048_576.0),
        "TiB" => num * 1_048_576.0,
        "GiB" => num * 1024.0,
        "MiB" => num,
        "KiB" => num / 1024.0,
        "B" => num / 1_048_576.0,
        _ => return None,
    };
    mb.is_finite().then_some(mb)
}

// ---------------------------------------------------------------------------
// Ladder Rung Row & KPI Ledger (`tools/orc/kpis.tab`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub(super) struct RungResult {
    pub(super) rung: String,
    pub(super) label: String,
    pub(super) kind: String,
    pub(super) profile: ProfileSummary,
}

/// One row matching `tools/orc/kpis.tab` (16 columns).
#[derive(Clone, Debug, PartialEq)]
pub(super) struct KpiRow {
    pub(super) revision_id: String,
    pub(super) crate_name: String,
    pub(super) cold_ms: f64,
    pub(super) warm_ms: f64,
    pub(super) inc_ms: f64,
    pub(super) rss_mb: f64,
    pub(super) binary_bytes: u64,
    pub(super) fsyncs: u64,
    pub(super) inlines: u64,
    pub(super) parallelism: f64,
    pub(super) brier_score: f64,
    pub(super) cores: u32,
    pub(super) cpu_load_milli: u32,
    pub(super) warm_vs_cold: String,
    pub(super) thermal: String,
    pub(super) ts_epoch_s: u64,
}

pub(super) fn now_epoch_s() -> Result<u64, String> {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .map_err(|err| format!("KPI clock before Unix epoch: {err}"))
}

// blaze_repl::runs::parse_kpis_table derives the extra stratum column at read time.
const KPI_HEADER: &str = "[[revision_id crate cold_ms warm_ms inc_ms rss_mb binary_bytes fsyncs inlines parallelism brier_score cores cpu_load_milli warm_vs_cold thermal ts_epoch_s];";

// Match blaze_tab::Limits::SHIPPED and the canonical subset emitted by this writer.
// Quoted text and decimal numbers share JSON syntax, including Unicode escapes.
const MAX_KPI_BYTES: usize = 256 << 20;
// Each row consumes one list and 16 cells from the shipped value budget.
const MAX_KPI_ROWS: usize = 246_723;

fn validate_kpi_rows(rows: &str, mut row: usize) -> Result<usize, String> {
    let space = [' ', '\t', '\n', '\r'];
    let mut body = rows.trim_start_matches(space);
    while !body.is_empty() {
        if row >= MAX_KPI_ROWS {
            return Err(format!("KPI table exceeds {MAX_KPI_ROWS} rows"));
        }
        row += 1;
        body = body.strip_prefix('[').ok_or("expected KPI row")?.trim_start_matches(space);
        for column in 0..16 {
            if column > 0 {
                let next = body.trim_start_matches(space);
                if next.len() == body.len() {
                    return Err("missing KPI field separator".to_owned());
                }
                body = next;
            }
            let start = body;
            if let Some(quoted) = body.strip_prefix('"') {
                let mut chars = quoted.chars();
                loop {
                    match chars.next() {
                        Some('"') => break,
                        Some('\\') => {
                            chars.next().ok_or("incomplete KPI escape")?;
                        }
                        Some(_) => {}
                        None => return Err("unterminated KPI string".to_owned()),
                    }
                }
                body = chars.as_str();
            } else {
                let rest = body.trim_start_matches(|c: char| {
                    !c.is_whitespace() && !matches!(c, '[' | ']' | '"' | ';' | '#')
                });
                if rest.is_empty() {
                    return Err("incomplete KPI row".to_owned());
                }
                if rest.len() == body.len() {
                    return Err("missing KPI field".to_owned());
                }
                body = rest;
            }
            let field = start
                .get(..start.len().saturating_sub(body.len()))
                .ok_or("invalid KPI field boundary")?;
            let text = matches!(column, 0 | 1 | 13 | 14);
            if !(text && is_valid_bare_tab_ident(field)) {
                let location = || format!("KPI row {row}, column {}", column + 1);
                if !text && field.len() > 100 {
                    return Err(format!("{}: number exceeds 100 bytes", location()));
                }
                let value = json::parse(field).map_err(|err| format!("{}: {err}", location()))?;
                let valid = if text {
                    value.as_str().is_some()
                } else if matches!(column, 2..=5 | 9 | 10) {
                    value.as_f64().is_some_and(f64::is_finite)
                } else if matches!(column, 11 | 12) {
                    value.as_u64().is_some_and(|n| n <= u64::from(u32::MAX))
                } else {
                    value.as_i64().is_some_and(|n| n >= 0)
                };
                if !valid {
                    return Err(format!("{}: wrong field type or range", location()));
                }
            }
        }
        let rest =
            body.trim_start_matches(space).strip_prefix(']').ok_or("expected end of KPI row")?;
        body = rest.trim_start_matches(space);
        if !body.is_empty() && rest.len() == body.len() {
            return Err("missing KPI row separator".to_owned());
        }
    }
    Ok(row)
}

pub(super) fn append_kpi_tab_text(existing: &str, rows: &[KpiRow]) -> Result<String, String> {
    let mut bytes = existing.bytes();
    while let Some(byte) = bytes.next() {
        if byte == b'\r' {
            if bytes.next() != Some(b'\n') {
                return Err("bare carriage return in KPI table".to_owned());
            }
        } else if byte.is_ascii_control() && !matches!(byte, b'\t' | b'\n') {
            return Err("control character in KPI table".to_owned());
        }
    }
    let space = [' ', '\t', '\n', '\r'];
    let trimmed = existing.trim_end_matches(space);
    let (prefix, existing_rows) = if trimmed.is_empty() {
        ("", 0)
    } else {
        let prefix = trimmed.strip_suffix(']').ok_or("missing closing KPI table bracket")?;
        let mut table = prefix.trim_start_matches(space);
        while table.starts_with('#') {
            table = table.split_once('\n').ok_or("missing KPI header")?.1.trim_start_matches(space);
        }
        let body = table.strip_prefix(KPI_HEADER).ok_or("unexpected KPI column schema")?;
        (prefix.trim_end_matches(space), validate_kpi_rows(body, 0)?)
    };
    if existing_rows.saturating_add(rows.len()) > MAX_KPI_ROWS {
        return Err(format!("KPI table exceeds {MAX_KPI_ROWS} rows"));
    }
    if rows.is_empty() {
        return Ok(existing.to_owned());
    }
    let mut formatted = String::new();
    for r in rows {
        if ![r.cold_ms, r.warm_ms, r.inc_ms, r.rss_mb, r.parallelism, r.brier_score]
            .iter()
            .all(|x| x.is_finite())
            || [r.binary_bytes, r.fsyncs, r.inlines, r.ts_epoch_s]
                .iter()
                .any(|&x| i64::try_from(x).is_err())
        {
            return Err(format!("invalid KPI measurement for {}", r.crate_name));
        }
        write!(
            formatted,
            "\n  [{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}]",
            tab_atom(&r.revision_id),
            tab_atom(&r.crate_name),
            fmt_tab_f64(r.cold_ms, 2),
            fmt_tab_f64(r.warm_ms, 2),
            fmt_tab_f64(r.inc_ms, 2),
            fmt_tab_f64(r.rss_mb, 2),
            r.binary_bytes,
            r.fsyncs,
            r.inlines,
            fmt_tab_f64(r.parallelism, 2),
            fmt_tab_f64(r.brier_score, 4),
            r.cores,
            r.cpu_load_milli,
            tab_atom(&r.warm_vs_cold),
            tab_atom(&r.thermal),
            r.ts_epoch_s,
        )
        .map_err(|err| format!("format KPI row for {}: {err}", r.crate_name))?;
    }

    validate_kpi_rows(&formatted, existing_rows)?;
    let mut out = if prefix.is_empty() {
        format!("# Committed repo KPI baseline ledger (`tools/orc/kpis.tab`).\n{KPI_HEADER}")
    } else {
        prefix.to_owned()
    };
    if out.len().saturating_add(formatted.len()).saturating_add(2) > MAX_KPI_BYTES {
        return Err(format!("KPI table exceeds {MAX_KPI_BYTES} bytes"));
    }
    out.push_str(&formatted);
    out.push_str("]\n");
    Ok(out)
}

pub(super) fn record_kpis_to_file(path: &Path, rows: &[KpiRow]) -> Result<(), String> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;

    if rows.is_empty() {
        return Ok(());
    }
    // Path::file_name normalizes trailing separators and "/." away.
    let file_name = path
        .file_name()
        .filter(|name| path.as_os_str().as_encoded_bytes().ends_with(name.as_encoded_bytes()))
        .ok_or_else(|| format!("{}: expected a KPI filename", path.display()))?;
    let parent =
        path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|err| format!("create {}: {err}", parent.display()))?;
    let canon = fs::canonicalize(parent)
        .map_err(|err| format!("canonicalize {}: {err}", parent.display()))?;
    let guard =
        super::lock::directory(&canon).map_err(|err| format!("lock {}: {err}", canon.display()))?;
    let inspect = |err| format!("inspect KPI directory {}: {err}", canon.display());
    #[cfg(unix)]
    let locked_id = {
        let meta = guard.metadata().map_err(inspect)?;
        (meta.dev(), meta.ino())
    };
    let verify_dir = || {
        let changed = || format!("{}: locked KPI directory changed", canon.display());
        if fs::canonicalize(&canon).map_err(inspect)? != canon {
            return Err(changed());
        }
        let meta = fs::symlink_metadata(&canon).map_err(inspect)?;
        if !meta.is_dir() {
            return Err(changed());
        }
        #[cfg(unix)]
        if (meta.dev(), meta.ino()) != locked_id {
            return Err(changed());
        }
        Ok(())
    };
    verify_dir()?;
    let target = canon.join(file_name);
    let existing = match fs::symlink_metadata(&target) {
        Ok(meta) => {
            let max_bytes = MAX_KPI_BYTES.widen_to::<u64>();
            if !meta.is_file() || meta.len() > max_bytes {
                return Err(format!(
                    "{}: expected a regular KPI file of at most {MAX_KPI_BYTES} bytes",
                    path.display()
                ));
            }
            #[cfg(unix)]
            let file = super::lock::open_read(&target);
            #[cfg(not(unix))]
            let file = fs::File::open(&target);
            let file = file.map_err(|err| format!("open {}: {err}", path.display()))?;
            let opened = file
                .metadata()
                .map_err(|err| format!("inspect opened {}: {err}", path.display()))?;
            if !opened.is_file() || opened.len() != meta.len() {
                return Err(format!(
                    "{}: KPI file type or size changed during open",
                    path.display()
                ));
            }
            #[cfg(unix)]
            if (opened.dev(), opened.ino()) != (meta.dev(), meta.ino()) {
                return Err(format!("{}: KPI file replaced during open", path.display()));
            }
            let mut text = String::new();
            file.take(max_bytes + 1)
                .read_to_string(&mut text)
                .map_err(|err| format!("read {}: {err}", path.display()))?;
            if text.len() > MAX_KPI_BYTES || text.len().widen_to::<u64>() != meta.len() {
                return Err(format!("{}: KPI file size changed while reading", path.display()));
            }
            if text.trim().is_empty() {
                return Err(format!("{}: existing KPI file has no header", path.display()));
            }
            text
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(err) => return Err(format!("read {}: {err}", path.display())),
    };
    let next = append_kpi_tab_text(&existing, rows)
        .map_err(|err| format!("append {}: {err}", path.display()))?;
    verify_dir()?;
    super::atomic::write(&target, next.as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))?;
    drop(guard);
    Ok(())
}

// ---------------------------------------------------------------------------
// `blaze-tab` Formatters
// ---------------------------------------------------------------------------

/// TAB allows at most 100 bytes per number. Near f64::MAX, rounding to
/// five significant figures can overflow on readback, so retain full precision.
pub(super) fn fmt_tab_f64(value: f64, decimals: usize) -> String {
    let value = finite_or(value, 0.0);
    if value == 0.0 || (1e-4..1e15).contains(&value.abs()) {
        let decimals = decimals.min(80);
        let formatted = format!("{value:.decimals$}");
        if value != 0.0 && formatted.bytes().all(|b| matches!(b, b'0' | b'.' | b'-')) {
            format!("{value:.4e}")
        } else {
            formatted
        }
    } else if value.abs() > 1.7976e308 {
        format!("{value:e}")
    } else {
        format!("{value:.4e}")
    }
}

fn is_valid_bare_tab_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    if matches!(s, "null" | "true" | "false" | "inf" | "nan" | "_") {
        return false;
    }
    bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b':'))
}

pub(super) fn tab_atom(raw: &str) -> String {
    if is_valid_bare_tab_ident(raw) { raw.to_owned() } else { tab_quoted(raw) }
}

pub(super) fn tab_quoted(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    out.push('"');
    for ch in raw.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c.is_ascii_control() => check_format(write!(out, "\\u{:04x}", u32::from(c))),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

pub(super) fn format_ladder_tab(total_wall_ms: f64, rungs: &[RungResult]) -> String {
    let alert_count: usize = rungs.iter().map(|r| r.profile.alerts.len()).sum();
    let mut out = format!(
        "{{rungs: {} total_wall_ms: {} alerts: {}\n\
         ladder: [[rung label kind wall_ms avg_cores amdahl_serial_fraction rss_mb max_single_ms lpt_tail fsyncs top_phase alert];",
        rungs.len(),
        fmt_tab_f64(total_wall_ms, 1),
        alert_count,
    );
    for r in rungs {
        let p = &r.profile;
        check_format(write!(
            out,
            "\n  [{} {} {} {} {} {} {} {} {} {} {} {}]",
            tab_atom(&r.rung),
            tab_atom(&r.label),
            tab_atom(&r.kind),
            fmt_tab_f64(p.wall_ms, 1),
            fmt_tab_f64(p.avg_cores, 2),
            p.amdahl_tab(),
            fmt_tab_f64(p.rss_mb, 1),
            fmt_tab_f64(p.bodies_max_single_ms, 1),
            fmt_tab_f64(p.bodies_lpt_tail_ratio, 2),
            p.fsyncs,
            tab_atom(&p.top_phase_label()),
            tab_quoted(&p.alert_summary()),
        ));
    }
    out.push_str("]}\n");
    out
}

pub(super) fn format_scaling_tab(
    stressor: &str,
    measurements: &[(usize, ProfileSummary)],
    report: &ScalingReport,
) -> String {
    let alert = report.alert_text();
    let aicc = |score: Option<f64>| score.map_or_else(|| "null".to_owned(), |v| fmt_tab_f64(v, 2));
    let mut out = format!(
        "{{stressor: {} alpha: {} ci95: [{} {}] best_class: {} r2: {} aicc: {} bic: {} extrap_100k_ms: {} outliers: {} alert: {}\n",
        tab_atom(stressor),
        fmt_tab_f64(report.alpha_theil_sen, 3),
        fmt_tab_f64(report.alpha_ci_low, 3),
        fmt_tab_f64(report.alpha_ci_high, 3),
        tab_quoted(report.best_class.label()),
        fmt_tab_f64(report.best_r_squared, 4),
        aicc(report.best_aicc),
        fmt_tab_f64(report.best_bic, 2),
        fmt_tab_f64(report.extrapolated_100k_ms, 1),
        report.outlier_count,
        tab_quoted(alert),
    );
    if let Some(warn) = &report.residual_warning {
        out.push_str("warning: ");
        out.push_str(&tab_quoted(warn));
        out.push('\n');
    }
    out.push_str("samples: [[n wall_ms avg_cores amdahl_serial_fraction rss_mb max_single_ms lpt_tail top_phase];");
    for (n, prof) in measurements {
        check_format(write!(
            out,
            "\n  [{} {} {} {} {} {} {} {}]",
            n,
            fmt_tab_f64(prof.wall_ms, 1),
            fmt_tab_f64(prof.avg_cores, 2),
            prof.amdahl_tab(),
            fmt_tab_f64(prof.rss_mb, 1),
            fmt_tab_f64(prof.bodies_max_single_ms, 1),
            fmt_tab_f64(prof.bodies_lpt_tail_ratio, 2),
            tab_atom(&prof.top_phase_label()),
        ));
    }
    out.push_str("]\n");
    out.push_str("models: [[class k r2 aicc bic extrap_100k_ms];");
    for m in &report.candidates {
        check_format(write!(
            out,
            "\n  [{} {} {} {} {} {}]",
            tab_quoted(m.class.label()),
            m.k_params,
            fmt_tab_f64(m.r_squared, 4),
            aicc(m.aicc),
            fmt_tab_f64(m.bic, 2),
            fmt_tab_f64(m.predict(100_000.0), 1),
        ));
    }
    out.push_str("]}\n");
    out
}

pub(super) fn format_amdahl_tab(
    stressor: &str,
    size: usize,
    measurements: &[(u32, ProfileSummary)],
    report: &AmdahlReport,
) -> String {
    let ceiling = report
        .amdahl_ceiling
        .filter(|c| c.is_finite())
        .map_or_else(|| "null".to_owned(), |c| fmt_tab_f64(c, 2));
    let alert = report.alert_text();
    let mut out = format!(
        "{{stressor: {} size: {} serial_fraction: {} amdahl_ceiling: {} eff_par: {} eff_pct: {} serial_wall_share_pct: {} r2: {} alert: {}\n",
        tab_atom(stressor),
        size,
        fmt_tab_f64(report.serial_fraction, 4),
        ceiling,
        fmt_tab_f64(finite_or(report.effective_parallelism, 1.0), 2),
        fmt_tab_f64(report.parallel_efficiency * 100.0, 1),
        fmt_tab_f64(report.serial_wall_share_at_max * 100.0, 1),
        fmt_tab_f64(report.r_squared, 4),
        tab_quoted(alert),
    );
    out.push_str(
        "cores: [[workers wall_ms speedup avg_cores amdahl_serial_fraction rss_mb top_phase];",
    );
    let t1_obs = measurements
        .iter()
        .find(|(c, _)| *c == 1)
        .map_or(report.t1_ms, |(_, p)| p.wall_ms)
        .max(1e-6);
    for (workers, prof) in measurements {
        let speedup = t1_obs / prof.wall_ms.max(1e-6);
        check_format(write!(
            out,
            "\n  [{} {} {} {} {} {} {}]",
            workers,
            fmt_tab_f64(prof.wall_ms, 1),
            fmt_tab_f64(finite_or(speedup, 1.0), 2),
            fmt_tab_f64(prof.avg_cores, 2),
            prof.amdahl_tab(),
            fmt_tab_f64(prof.rss_mb, 1),
            tab_atom(&prof.top_phase_label()),
        ));
    }
    out.push_str("]}\n");
    out
}

pub(super) fn format_ab_tab(
    stressor: &str,
    size: usize,
    baseline_label: &str,
    candidate_label: &str,
    report: &AbReport,
) -> String {
    let bf10 = fmt_tab_f64(finite_or(report.bf10, 1.0), 2);
    let mut out = format!(
        "{{stressor: {} size: {} pairs: {} speedup_hl: {} ci95: [{} {}] mw_p: {} wilcoxon_p: {} bf10: {bf10} decision: {}\n",
        tab_atom(stressor),
        size,
        report.pairs,
        fmt_tab_f64(finite_or(report.speedup_hl, 1.0), 4),
        fmt_tab_f64(finite_or(report.speedup_ci_low, 1.0), 4),
        fmt_tab_f64(finite_or(report.speedup_ci_high, 1.0), 4),
        fmt_tab_f64(finite_or(report.mann_whitney_p, 1.0), 4),
        fmt_tab_f64(finite_or(report.wilcoxon_p, 1.0), 4),
        tab_atom(report.decision.as_str()),
    );
    out.push_str("arms: [[arm label n min_ms p50_ms p95_ms p99_ms mad_ms outlier_pct bimodal];");
    for (arm, label, s) in [
        ("baseline", baseline_label, &report.baseline),
        ("candidate", candidate_label, &report.candidate),
    ] {
        check_format(write!(
            out,
            "\n  [{} {} {} {} {} {} {} {} {} {}]",
            arm,
            tab_atom(label),
            s.n,
            fmt_tab_f64(s.min, 1),
            fmt_tab_f64(s.p50, 1),
            fmt_tab_f64(s.p95, 1),
            fmt_tab_f64(s.p99, 1),
            fmt_tab_f64(s.mad, 1),
            fmt_tab_f64(s.outlier_fraction * 100.0, 1),
            s.bimodal_or_noisy,
        ));
    }
    out.push_str("]}\n");
    out
}

pub(super) fn format_selftest_tab(cases: &[SelftestCase]) -> String {
    let passed = cases.iter().filter(|c| c.passed).count();
    let mut out = format!(
        "{{passed: {} total: {} ok: {}\nselftest: [[case passed detail];",
        passed,
        cases.len(),
        passed == cases.len(),
    );
    for c in cases {
        check_format(write!(
            out,
            "\n  [{} {} {}]",
            tab_atom(c.name),
            c.passed,
            tab_quoted(&c.detail)
        ));
    }
    out.push_str("]}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::{
        CERTIFICATE_STOOD, parse_profile_summary, parse_profile_with_start, parse_size_to_mb,
        tab_quoted,
    };

    const FINISH: &str = "finish: owed cells 1, settled 2, saw calls 3, reads compared 4, 5 ms";

    const ENGINE_WAVES: &str = "engine phase times (stage, wave: wall ms, task ms summed, merge ms, put ms, tasks timed; task ms / wall ms)
  Bodies    0:       60.0      240.0      1.0      2.0       8; 4.0
              32.0 ms example::slow
        wall 60.0 ms = its tasks 50.0 + other Bodies tasks 5.0 + Names tasks 3.0 + coordinator 2.0 + unaccounted 0.0
  Bodies    1:       25.0       75.0      1.0      2.0       4; 3.0
  Names     0:       40.0       80.0      0.0      0.0       2; 2.0";

    #[test]
    fn engine_stage_covers_rank_without_changing_wall_or_cpu() {
        let text = format!(
            "{ENGINE_WAVES}
engine stage times (stage: phases, wall ms, task ms summed, merge ms, put ms, tasks timed)
  Names:    1       40.0       80.0      0.0      0.0       2
  Bodies:    2       80.0      315.0      2.0      4.0      12
Names ran 0.0 s beside Scripts
phases setup 50000000 self_cpu_ns=123 · finish 50000000"
        );
        for wall_ns in [0, 100_000_000] {
            let profile = parse_profile_with_start(&text, "", wall_ns, None, None, 8);
            assert_eq!(profile.wall_ns, wall_ns);
            assert_eq!(profile.wall_ms, 100.0);
            assert!(!profile.cpu_measured);
            assert_eq!(profile.cpu_ms, 0.0);
            let wall: Vec<_> =
                profile.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
            assert_eq!(
                wall,
                [
                    ("engine.Bodies", 80.0),
                    ("finish", 50.0),
                    ("setup", 50.0),
                    ("engine.Names", 40.0)
                ]
            );
            let cpu: Vec<_> =
                profile.top_phases_cpu.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
            assert_eq!(cpu, [("setup", 123)]);
            assert_eq!(
                profile.speedup_opportunities,
                ["🚨 >50% speedup: phase engine.Bodies is 80.0% of wall"]
            );
        }
    }

    #[test]
    fn engine_waves_rank_separately_without_stage_covers() {
        let profile = parse_profile_with_start(ENGINE_WAVES, "", 100_000_000, None, None, 8);
        let wall: Vec<_> =
            profile.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(
            wall,
            [("engine.Bodies.0", 60.0), ("engine.Names.0", 40.0), ("engine.Bodies.1", 25.0)]
        );
        assert_eq!(
            profile.speedup_opportunities,
            ["🚨 >50% speedup: phase engine.Bodies.0 is 60.0% of wall"]
        );
        assert!(profile.top_phases_cpu.is_empty());
        let untimed = parse_profile_with_start(ENGINE_WAVES, "", 0, None, None, 8);
        assert_eq!(untimed.wall_ms, 0.0);
        assert!(untimed.speedup_opportunities.is_empty());
    }

    #[test]
    fn kpi_controls_and_row_budget() -> Result<(), String> {
        let table = format!("{}]", super::KPI_HEADER);
        let valid = format!("# header\tcomment\r\n{table}\r\n");
        assert_eq!(super::append_kpi_tab_text(&valid, &[])?, valid);
        for invalid in [format!("{table}\r"), format!("# invalid\x01comment\n{table}")] {
            assert!(super::append_kpi_tab_text(&invalid, &[]).is_err());
        }
        let row = "[rev crate 1 2 3 4 5 6 7 8 9 10 11 warm cool 12]";
        assert_eq!(super::validate_kpi_rows(row, 246_722)?, 246_723);
        assert!(super::validate_kpi_rows(row, 246_723).is_err());
        Ok(())
    }

    #[test]
    fn small_sample_scaling_tab_has_null_aicc() -> Result<(), String> {
        use super::super::stats::{ScalingPoint, fit_scaling};
        let points = [16.0, 32.0, 64.0].map(|n| ScalingPoint { n, wall_ms: n });
        let report = fit_scaling(&points)?;
        let tab = super::format_scaling_tab("sample", &[], &report);
        assert!(tab.contains(" aicc: null bic: "));
        assert_eq!(tab.matches(" null ").count(), report.candidates.len() + 1);
        Ok(())
    }

    #[test]
    fn engine_stages_must_match_each_stages_entered_count_across_waves() {
        let parse = |phases: &str, stages: &str| {
            parse_profile_summary(
                &format!(
                    "engine phases (stage, wave: planned, entered)\n{phases}\nengine stages (entered, identical)\n{stages}{FINISH}"
                ),
                1.0,
                0.0,
                0,
                8,
            )
        };
        let bodies = "Bodies 0: 5 5";
        assert!(!parse(bodies, "").has_waste_telemetry);
        assert!(!parse(bodies, "Bodies: 4 1\n").has_waste_telemetry);
        assert!(!parse(bodies, "Heads: 5 1\n").has_waste_telemetry);
        let matched = parse(bodies, "Bodies: 5 1\n");
        assert!(matched.has_waste_telemetry);
        assert_eq!(matched.wasted_entries, 1);
        assert!(parse("Bodies 0: 3 2\nBodies 1: 3 3", "Bodies: 5 1\n").has_waste_telemetry);
    }

    #[test]
    fn duplicate_stages_preserve_previous_waste_but_invalidate_the_table() {
        let text = format!(
            "engine stages (entered, identical)\nBodies: 5 3\n{FINISH}\n\
                    engine stages (entered, identical)\n{FINISH}"
        );
        let profile = parse_profile_summary(&text, 1.0, 0.0, 0, 8);
        assert!(!profile.has_waste_telemetry);
        assert!(!profile.has_recognized_telemetry);
        assert_eq!(profile.wasted_entries, 3);
    }

    #[test]
    fn malformed_engine_phases_cannot_certify_zero_work() {
        let text = format!(
            "engine phases (stage, wave: planned, entered)\nBodies 0: bad\n\
                    driver: certificate\n{CERTIFICATE_STOOD}"
        );
        let profile = parse_profile_summary(&text, 1.0, 0.0, 0, 8);
        assert!(!profile.has_waste_telemetry);
        assert!(!profile.has_recognized_telemetry);
        let rows = format!(
            "engine phases (stage, wave: planned, entered)\nBodies x: 9 9\n\
                    Bogus 0: 1 1\n\nBodies 1: 3 2\n{FINISH}"
        );
        let parsed = parse_profile_summary(&rows, 1.0, 0.0, 0, 8);
        assert_eq!((parsed.planned_tasks, parsed.entered_tasks), (3, 2));
    }

    #[test]
    fn truncated_engine_rows_do_not_establish_telemetry() {
        let rows = "engine phases (stage, wave: planned, entered)\n  Bodies 0: 1 1";
        assert!(!parse_profile_summary(rows, 1.0, 0.0, 0, 8).has_recognized_telemetry);
        assert!(
            parse_profile_with_start(rows, "phases front 1", 1, None, None, 8)
                .has_recognized_telemetry
        );
    }

    #[test]
    fn recognized_telemetry_requires_a_parsed_record() {
        let recognized = |profile: &str, start: &str| {
            parse_profile_with_start(profile, start, 1, Some(1.0), Some(1024), 8)
                .has_recognized_telemetry
        };
        for text in [
            "",
            "unrecognized",
            "phases bad",
            "build phases mode=aot",
            "meter accounted of the process's totals: garbage",
        ] {
            assert!(!recognized(text, ""), "{text}");
        }
        assert!(recognized("phases bodies 10000", ""));
        assert!(recognized("", "build phases front=4ms"));
        assert!(recognized(&format!("engine stages (entered, identical)\n{FINISH}"), ""));
        assert!(recognized(&format!("driver: certificate\n{CERTIFICATE_STOOD}"), ""));
        assert!(recognized("", "meter accounted of the process's totals: user 0ms"));
    }

    #[test]
    fn certificate_requires_a_consistent_no_task_assertion() {
        let driver = "driver: certificate";
        let stood = "certificate stood: nothing the stored answer read moved; no task entered, no page read (the lines record alone), nothing written but the roots renewed (and the journal's checkpoint when due)";
        let hit = format!("{driver}\n{stood}");
        let parse = |text: &str| parse_profile_summary(text, 1.0, 0.0, 0, 8);
        let profile = parse(&hit);
        assert!(profile.has_waste_telemetry);
        assert_eq!(profile.wasted_entries, 0);
        assert!(!parse(driver).has_waste_telemetry);
        assert!(!parse(stood).has_waste_telemetry);
        assert!(
            !parse("driver: certificate\ncertificate stood: no task enteredX").has_waste_telemetry
        );
        assert!(
            !parse(&format!("{driver}\ncertificate stood: task entered\n{stood}"))
                .has_waste_telemetry
        );
        assert!(!parse(&format!("{driver}\nwasted_entries=0")).has_waste_telemetry);
        assert!(!parse_profile_with_start("", &hit, 1, None, None, 8).has_waste_telemetry);
        for conflict in [
            driver,
            "  driver: ready (cached)  ",
            stood,
            "certificate stood: task entered",
            "wasted_entries=1",
            "wasted_entries=0 wasted_entries=1",
            &format!("engine phases (stage, wave: planned, entered)\nBodies 0: 0 0\n{FINISH}"),
            &format!("engine stages (entered, identical)\n{FINISH}"),
            &format!("engine stages (entered, identical)\nBodies: 2 0\n{FINISH}"),
            &format!("engine stages (entered, identical)\nBodies: 0 1\n{FINISH}"),
            &format!("engine stages (entered, identical)\nBodies: bad\n{FINISH}"),
            "engine stages (entered, identical)",
            &format!("engine stages garbage\n{FINISH}"),
        ] {
            assert!(!parse(&format!("{hit}\n{conflict}")).has_waste_telemetry, "{conflict}");
        }
    }

    #[test]
    fn short_runs_distinguish_missing_process_counters_from_measured_zero() {
        let parse = |text| parse_profile_with_start(text, "", 300_000_000, None, None, 8);
        let missing =
            parse("avg_cores=1.0\nphase used front: used: 1 ms user, most resident 8 MiB");
        assert!(!missing.cpu_measured && !missing.rss_measured);
        assert_eq!(missing.avg_cores, 0.0);
        assert_eq!(missing.amdahl_serial_fraction, None);
        assert!(!missing.alerts.iter().any(|a| a.contains("LOW PARALLELISM")));
        let cpu_only = parse("meter accounted of the process's totals: user 0ms");
        assert!(cpu_only.cpu_measured && !cpu_only.rss_measured);
        let mut measured =
            parse("meter accounted of the process's totals: user 600ms · most resident 2 MiB");
        assert!(measured.cpu_measured && measured.rss_measured);
        assert_eq!(measured.avg_cores, 2.0);
        for profile in [&missing, &cpu_only, &measured] {
            let snapshot = profile.snapshot();
            for (key, expected) in
                [("cpu_measured", profile.cpu_measured), ("rss_measured", profile.rss_measured)]
            {
                assert_eq!(snapshot.get(key).and_then(|v| v.as_bool()), Some(expected));
            }
        }
        measured.merge(&missing);
        assert!(!measured.cpu_measured && !measured.rss_measured);
        assert_eq!(measured.amdahl_serial_fraction, None);
        assert!(!measured.alerts.iter().any(|a| a.contains("LOW PARALLELISM")));
    }

    #[test]
    fn meter_uses_process_totals_when_sampling_missed_the_child() {
        let text = "meter        accounted of the process's totals: · instr 1 G of 2 G (50%) · user 240 ms of 250 ms (96%) · sys 45 ms of 50 ms (90%) · most resident 512.0 MB";
        let profile =
            parse_profile_with_start("most resident 900 MiB", text, 150_000_000, None, None, 8);
        assert!(profile.cpu_measured && profile.rss_measured);
        assert_eq!(profile.rss_mb, 512_000_000.0 / 1_048_576.0);
        assert_eq!(profile.cpu_ms, 300.0);
        assert_eq!(profile.avg_cores, 2.0);
        assert_eq!(parse_profile_summary(text, 150.0, 275.0, 0, 8).cpu_ms, 300.0);
        let compact = "meter accounted of the process's totals: user 2400ms sys 100ms";
        assert_eq!(parse_profile_summary(compact, 1000.0, 0.0, 0, 8).cpu_ms, 2500.0);
    }

    #[test]
    fn malformed_accounted_duration_invalidates_process_cpu() {
        let text =
            "meter accounted of the process's totals: user bad ms of 120 ms · sys 5 ms of 10 ms";
        let summary = parse_profile_with_start(text, "", 250_000_000, None, None, 8);
        assert!(!summary.cpu_measured);
    }

    #[test]
    fn partial_cpu_samples_do_not_replace_complete_meter_totals() {
        let text =
            "meter accounted of the process's totals: user 900 ms of 980 ms · sys 0 ms of 0 ms";
        assert_eq!(parse_profile_summary(text, 1000.0, 500.0, 0, 8).cpu_ms, 980.0);
        assert_eq!(parse_profile_summary(text, 1000.0, 1100.0, 0, 8).cpu_ms, 1100.0);
    }

    #[test]
    fn incomplete_reconciliation_preserves_rss_without_inferring_cpu() {
        for text in [
            "meter accounted of the process's totals: · user 100 ms of 120 ms (83%) · sys unavailable (unsupported) · most resident 64 MB",
            "meter accounted of the process's totals: user 100 ms of 120 ms · most resident 64 MB",
            "meter accounted of the process's totals: user 100 ms · sys 1 ms of 2 ms · most resident 64 MB",
        ] {
            let summary = parse_profile_with_start(text, "", 250_000_000, None, None, 8);
            assert!(!summary.cpu_measured);
            assert_eq!(summary.amdahl_serial_fraction, None);
            assert!(summary.rss_measured);
            assert!(summary.speedup_opportunities.is_empty());
        }
    }

    #[test]
    fn grouped_fsync_before_comma() {
        let row = "phase used front: used: 1,234 fsync, 2 waits";
        assert_eq!(parse_profile_summary(row, 1.0, 0.0, 0, 8).fsyncs, 1234);
    }

    #[test]
    fn tab_floats_stay_finite_and_bounded() {
        for value in [f64::MAX, f64::MIN, 1e100, 1e15, f64::from_bits(1), 0.0, -1.0] {
            let token = super::fmt_tab_f64(value, 4);
            assert!(
                token.len() <= 100 && token.parse::<f64>().is_ok_and(f64::is_finite),
                "{token}"
            );
        }
        assert_eq!(super::fmt_tab_f64(1e18, 1), "1.0000e18");
        assert_eq!(super::fmt_tab_f64(1e-5, 1), "1.0000e-5");
        assert_eq!(super::fmt_tab_f64(1.25, 2), "1.25");
    }

    #[test]
    fn tab_fixed_precision_preserves_nonzero_values() {
        assert_eq!(super::fmt_tab_f64(0.0004, 3), "4.0000e-4");
        assert_eq!(super::fmt_tab_f64(0.0, 3), "0.000");
        assert_eq!(super::fmt_tab_f64(-0.0004, 3), "-4.0000e-4");
    }

    #[test]
    fn build_merges_start_phases_and_preserves_engine_waste() {
        let profile = parse_profile_with_start(
            &format!(
                "engine stages (entered, identical)\nBodies: 8 2\n{FINISH}\n\
             build phases front=4ms\nphase used front: used: 500 ns user"
            ),
            "build phases front=3ms\nbuild phases front=2ms\nlto phases emit=4ms\n\
             link phases write=2ms\nphases setup 1000000\nphase used front: used: 400 ns user",
            12_000_001,
            Some(8.0),
            Some(0),
            8,
        );
        assert!(profile.has_waste_telemetry);
        assert_eq!(profile.wasted_entries, 2);
        assert_eq!(profile.wall_ns, 12_000_001);
        let phases: Vec<_> = profile
            .phase_shares
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
            .collect();
        assert_eq!(
            phases,
            [("front", 5.0, 500), ("emit", 4.0, 0), ("write", 2.0, 0), ("setup", 1.0, 0)]
        );
    }

    #[test]
    fn merge_converts_summed_nanoseconds_to_milliseconds_once() {
        let parse = |ns| parse_profile_with_start("", "", ns, None, None, 8);
        let mut profile = parse(100_000);
        profile.merge(&parse(200_000));
        assert_eq!(profile.wall_ns, 300_000);
        assert_eq!(profile.wall_ms, 0.3);
    }

    #[test]
    fn wall_ns_overflow_invalidates_the_entire_merge() {
        let mut profile = parse_profile_with_start("", "", u64::MAX, None, None, 8);
        let measured = parse_profile_with_start("", "", 1, None, None, 8);
        profile.merge(&measured);
        assert_eq!(profile.wall_ns, 0);
        profile.merge(&measured);
        assert_eq!(profile.wall_ns, 0);
    }

    #[test]
    fn worker_cpu_ranks_by_sum_without_counting_followups_or_duplicate_logs() {
        let rows = "phase used front: used: 410 ms user
beside       bodies, 8 stretches on other threads: used: 400 ms user, 20 ms sys, 0 waits
             1 stretches not metered, the first: unavailable
             the mean one: used: 50 ms user
             each counter's most: used: 100 ms user";
        let profile = parse_profile_with_start(rows, rows, 1_000_000_000, None, None, 8);
        let ranked: Vec<_> = profile
            .top_phases_cpu
            .iter()
            .map(|phase| (phase.name.as_str(), phase.self_cpu_ns))
            .collect();
        assert_eq!(ranked, [("bodies", 420_000_000), ("front", 410_000_000)]);
    }

    #[test]
    fn worker_cpu_adds_to_caller_before_reconciling_summaries() {
        let rows = "phase used check body: used: 3 ms user\n\
                    beside check   body, 2 stretches on other threads: used: 5 ms user\n\
                    beside check body, 2 stretches on other threads: used: 2 ms sys\n\
                    build phases check_body=5ms self_cpu_ns=9000000";
        let profile = parse_profile_with_start(rows, rows, 5_000_000, None, None, 8);
        assert_eq!(profile.phase_shares.len(), 1);
        assert_eq!(profile.top_phases_cpu.first().map(|p| p.self_cpu_ns), Some(10_000_000));
    }

    #[test]
    fn fsyncs_sum_phase_and_beside_counts_once() {
        let rows = "phase used front: used: 1,234 fsync 2 ms, 0 waits\n\
                    beside workers, 2 stretches on other threads: used: 66 fsync 1 ms\n\
                    meter total: used: 1,300 fsync 3 ms";
        let parse = |extra: &str| {
            parse_profile_with_start(&format!("{rows}\n{extra}"), rows, 1_000_000, None, None, 8)
                .fsyncs
        };
        assert_eq!(parse(""), 1300);
        assert_eq!(parse("fsyncs=1234"), 1300);
        assert_eq!(parse("fsyncs=1300 fsync=1301"), 1301);
    }

    #[test]
    fn grouped_cpu_suffix_preserves_phase_name_parentheses() {
        let profile = parse_profile_summary(
            "phases front 3000000 (self_cpu_ns=20) · check(a) 2000000 (self_cpu_ns=15)",
            5.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> = profile
            .phase_shares
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
            .collect();
        assert_eq!(phases, [("front", 3.0, 20), ("check(a)", 2.0, 15)]);
    }

    #[test]
    fn subphase_groups_preserve_parentheses_in_names() {
        let text = "build phases mode=aot (verify=20ms) check(a)=12ms (front=5ms";
        let profile = parse_profile_summary(text, 50.0, 0.0, 0, 8);
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(phases, [("verify", 20.0), ("check(a)", 12.0), ("front", 5.0)]);
        assert_eq!(super::strip_grouping_delims("((phase(a)=3ms));"), "phase(a)=3ms");
        assert_eq!(super::strip_grouping_delims("io=25ms),"), "io=25ms");
    }

    #[test]
    fn grouping_spans_a_phase_with_balanced_parentheses_and_its_neighbor() {
        let profile = parse_profile_summary("build phases (check(a)=3ms emit=1ms)", 4.0, 0.0, 0, 8);
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(phases, [("check(a)", 3.0), ("emit", 1.0)]);
    }

    #[test]
    fn parentheses_do_not_end_the_phase_list() {
        let profile = parse_profile_summary(
            "phases process start unknown · runtime start to main 1000000 · open checkout: the checkout's root resolved (one realpath) 3000000 · bodies 2000000 · in main 5000000 (ns; total)\n\
             before main  user ns unread (Unavailable) · system ns 500000 · instructions 123456 ·",
            6.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> =
            profile.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(
            phases,
            [
                ("open_checkout:_the_checkout's_root_resolved_(one_realpath)", 3.0),
                ("bodies", 2.0),
                ("runtime_start_to_main", 1.0)
            ]
        );
        assert_eq!(
            profile.top_phases_cpu.first().map(|p| (p.name.as_str(), p.self_cpu_ns)),
            Some(("before_main", 500_000))
        );
    }

    #[test]
    fn warm_startup_ranks_wall_intervals_and_combines_cpu_counters() {
        let profile = parse_profile_summary(
            "phases process start to runtime start 7000000 · runtime start to main 1000000 · check 2000000 · in main 10000000\n\
             before main  user ns 4000000 · system ns 1000000 ·",
            10.0,
            0.0,
            0,
            8,
        );
        let wall: Vec<_> = profile
            .top_phases_wall
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.share_pct))
            .collect();
        assert_eq!(
            wall,
            [
                ("process_start_to_runtime_start", 7.0, 70.0),
                ("check", 2.0, 20.0),
                ("runtime_start_to_main", 1.0, 10.0),
            ]
        );
        let cpu: Vec<_> =
            profile.top_phases_cpu.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(cpu, [("before_main", 5_000_000)]);
        assert_eq!(
            profile.speedup_opportunities,
            ["🚨 >50% speedup: phase process_start_to_runtime_start is 70.0% of wall"]
        );
    }

    #[test]
    fn phase_name_can_contain_the_used_delimiter() {
        let profile = parse_profile_summary(
            "phase used scan: used: units: used: 3 ms user\n\
             phase used scan: used: units: not metered: 5 ms user",
            3.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(phases, [("scan:_used:_units", 3_000_000)]);
    }

    #[test]
    fn phase_name_can_contain_the_not_metered_delimiter() {
        let profile = parse_profile_summary(
            "phase used scan: not metered: units: used: 100 us user, 50 us sys",
            1.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(phases, [("scan:_not_metered:_units", 150_000)]);
    }

    #[test]
    fn compact_phase_metrics_preserve_embedded_markers() {
        let profile = parse_profile_summary(
            "phase used scan: used: units: user 3ms\n\
             phase used a: not metered: b: user 4ms\n\
             phase used front: not metered: two threads' snapshots",
            7.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(phases, [("a:_not_metered:_b", 4_000_000), ("scan:_used:_units", 3_000_000)]);
        assert_eq!(super::phase_used("front: not metered: two threads' snapshots"), None);
        assert_eq!(super::phase_used("front: used: user 3ms"), Some(("front", " user 3ms")));
    }

    #[test]
    fn phase_used_keeps_counters_before_waited() {
        let row = "phase used front: used: 10 ms user, 2 ms sys, 1,234 fsync 1 ms, waited: 2 ms";
        let profile = parse_profile_summary(row, 12.0, 0.0, 0, 8);
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(phases, [("front", 12_000_000)]);
        assert_eq!(profile.fsyncs, 1234);
    }

    #[test]
    fn phase_used_preserves_colons() {
        let profile = parse_profile_summary(
            "phase used   open checkout: root: used: 400 us user, 100 us sys, 0 waits\nphase used   open checkout: root: not metered: 50 us user",
            1.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(phases, [("open_checkout:_root", 500_000)]);
    }

    #[test]
    fn independent_start_mark_can_dominate_build_wall_time() {
        let build = "build phases mode=jit front=2ms launcher=1ms";
        let marks = "phases store committed 80000000 · names 4000000 · bodies 3000000";
        for (profile, start) in [(build, marks), (marks, build)] {
            let summary = parse_profile_with_start(profile, start, 100_000_000, None, None, 8);
            let wall: Vec<_> =
                summary.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
            assert_eq!(
                wall,
                [
                    ("store_committed", 80.0),
                    ("names", 4.0),
                    ("bodies", 3.0),
                    ("front", 2.0),
                    ("launcher", 1.0)
                ]
            );
            assert_eq!(
                summary.speedup_opportunities,
                ["🚨 >50% speedup: phase store_committed is 80.0% of wall"]
            );
        }
    }

    #[test]
    fn inclusive_build_rollups_count_nested_times_only_once() {
        let front = parse_profile_with_start(
            "build phases front=80ms",
            "phases export_front 5000000 self_cpu_ns=12",
            0,
            None,
            None,
            8,
        );
        let ranked: Vec<_> = front
            .top_phases_wall
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
            .collect();
        assert_eq!(ranked, [("front", 80.0, 0), ("export_front", 5.0, 12)]);
        assert_eq!(front.wall_ms, 80.0);
        let rollups =
            "build phases front=80ms walk=35ms (verify=30ms) assemble=10ms link=20ms io=5ms";
        let marks = "phases export_body_ids 75000000 · export_front 5000000 · build_front 1000000 · export_link 5000000\nphase used export_front: 5 ns user";
        for profile in [
            parse_profile_with_start(rollups, marks, 0, None, None, 8),
            parse_profile_with_start(marks, rollups, 0, None, None, 8),
            parse_profile_with_start(&format!("{marks}\n{rollups}"), "", 0, None, None, 8),
        ] {
            let wall: Vec<_> = profile
                .phase_shares
                .iter()
                .filter(|p| p.wall_ms > 0.0)
                .map(|p| (p.name.as_str(), p.wall_ms))
                .collect();
            assert_eq!(
                wall,
                [
                    ("front", 80.0),
                    ("export_body_ids", 75.0),
                    ("walk", 35.0),
                    ("verify", 30.0),
                    ("link", 20.0),
                    ("assemble", 10.0),
                    ("export_front", 5.0),
                    ("io", 5.0)
                ]
            );
            assert_eq!(profile.wall_ms, 135.0);
            assert_eq!(
                profile.top_phases_cpu.first().map(|p| (p.name.as_str(), p.self_cpu_ns)),
                Some(("export_front", 5))
            );
        }
    }

    #[test]
    fn jit_front_includes_nested_marks_but_keeps_them_ranked() {
        let marks = "phases build_jit_crates 4000000 · build_jit_body_ids 3000000 · build_jit_roots 2000000";
        let profile =
            parse_profile_with_start("build phases mode=jit front=10ms", marks, 0, None, None, 8);
        assert_eq!(profile.wall_ms, 10.0);
        let phases: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(
            phases,
            [
                ("front", 10.0),
                ("build_jit_crates", 4.0),
                ("build_jit_body_ids", 3.0),
                ("build_jit_roots", 2.0)
            ]
        );
        assert_eq!(profile.top_phases_wall, profile.phase_shares);
        assert_eq!(parse_profile_with_start(marks, "", 0, None, None, 8).wall_ms, 9.0);
    }

    #[test]
    fn link_breakdown_shares_assembly_and_io_with_build() {
        let build = "build phases mode=aot assemble=20ms io=10ms";
        let link = "link phases assemble=20ms write=15ms io=10ms";
        for profile in [
            parse_profile_summary(&format!("{build}\n{link}"), 0.0, 0.0, 0, 8),
            parse_profile_with_start(link, build, 0, None, None, 8),
        ] {
            let phases: Vec<_> =
                profile.phase_shares.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
            assert_eq!(phases, [("assemble", 20.0), ("link.write", 15.0), ("io", 10.0)]);
            assert_eq!(profile.wall_ms, 30.0);
        }
        let profile = parse_profile_with_start(
            build,
            "link phases assemble=21ms write=15ms io=9ms\nphase used write: 70 ns user",
            0,
            None,
            None,
            8,
        );
        assert_eq!(profile.wall_ms, 31.0);
        let phases: Vec<_> = profile
            .phase_shares
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
            .collect();
        assert_eq!(phases, [("assemble", 21.0, 0), ("link.write", 15.0, 70), ("io", 10.0, 0)]);
    }

    #[test]
    fn disjoint_marks_recover_truncated_inclusive_clocks() {
        for (build, marks, name) in [
            (
                "build phases mode=jit launcher=1ms",
                "phases build_jit_launcher_miss 900000 · build_jit_launcher 900000",
                "launcher",
            ),
            (
                "build phases mode=aot assemble=0ms link=1ms io=0ms",
                "phases export_assemble 600000 · export_link 600000 · export_io 600000",
                "link",
            ),
        ] {
            let profile = parse_profile_with_start(build, marks, 3_000_000, None, None, 8);
            let top = profile.top_phases_wall.first();
            assert_eq!(top.map(|p| p.name.as_str()), Some(name));
            assert!(top.is_some_and(|p| (p.wall_ms - 1.8).abs() < 1e-12));
            assert_eq!(
                profile.speedup_opportunities,
                [format!("🚨 >50% speedup: phase {name} is 60.0% of wall")]
            );
            let inferred = parse_profile_with_start(build, marks, 0, None, None, 8);
            assert!((inferred.wall_ms - 1.8).abs() < 1e-12);
        }
    }

    #[test]
    fn launcher_miss_keeps_the_inclusive_wall_once() {
        for reason in [
            "build_jit_output_missing_or_resized",
            "build_jit_cert_changed",
            "build_jit_slot_invalid",
            "build_jit_launcher_compile",
            "build_jit_launcher_miss",
        ] {
            let probe = format!("phases {reason} 55000000");
            let marks = format!("{probe} · build_jit_launcher 15000000");
            let profile = parse_profile_with_start(
                "build phases mode=jit launcher=70ms",
                &marks,
                0,
                None,
                None,
                8,
            );
            assert_eq!(profile.wall_ms, 70.0);
            let phases: Vec<_> =
                profile.phase_shares.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
            assert_eq!(phases, [("launcher", 70.0), (reason, 55.0)]);
            assert_eq!(parse_profile_with_start(&probe, "", 0, None, None, 8).wall_ms, 55.0);
        }
    }

    #[test]
    fn jit_and_aot_aliases_refine_a_single_wall_interval() {
        for (mode, alias, name, coarse_ms) in [
            ("jit", "build_jit_launcher", "launcher", 6),
            ("aot", "export_lto", "lto", 7),
            ("aot", "export_link", "link", 7),
            ("aot", "export_assemble", "assemble", 7),
            ("aot", "export_walk", "walk", 7),
            ("aot", "export_verify", "verify", 7),
            ("aot", "export_io", "io", 7),
        ] {
            let precise = format!("phases {alias} 6250000\nphase used {alias}: 20 ns user");
            let coarse = format!("build phases mode={mode} {name}={coarse_ms}ms");
            for profile in [
                parse_profile_summary(&format!("{precise}\n{coarse}"), 10.0, 0.0, 0, 8),
                parse_profile_with_start(&precise, &coarse, 10_000_000, None, None, 8),
                parse_profile_with_start(&coarse, &precise, 10_000_000, None, None, 8),
            ] {
                let phases: Vec<_> = profile
                    .phase_shares
                    .iter()
                    .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
                    .collect();
                let expected = f64::from(coarse_ms).max(6.25);
                assert_eq!(phases, [(name, expected, 20)]);
                assert_eq!(profile.top_phases_wall, profile.phase_shares);
                assert_eq!(
                    profile.speedup_opportunities,
                    [format!("🚨 >50% speedup: phase {name} is {:.1}% of wall", expected * 10.0)]
                );
            }
        }
    }

    #[test]
    fn submillisecond_front_mark_survives_rounded_build_rollup() {
        let profile = parse_profile_with_start(
            "build phases front=0ms",
            "phases export_front 800000",
            0,
            None,
            None,
            8,
        );
        assert_eq!(profile.wall_ms, 0.0);
        assert_eq!(
            profile.top_phases_wall.first().map(|p| (p.name.as_str(), p.wall_ms)),
            Some(("export_front", 0.8))
        );
        let standalone =
            parse_profile_with_start("phases export_front 800000", "", 0, None, None, 8);
        assert_eq!(standalone.wall_ms, 0.8);
    }

    #[test]
    fn lto_detail_ranks_without_inflating_fallback_wall() {
        let profile = parse_profile_with_start(
            "build phases lto=5ms",
            "lto phases emit=4ms",
            0,
            None,
            None,
            8,
        );
        assert_eq!(profile.wall_ms, 5.0);
        let phases: Vec<_> =
            profile.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(phases, [("lto", 5.0), ("emit", 4.0)]);
    }

    #[test]
    fn distinct_breakdowns_preserve_same_named_details() {
        let profile = parse_profile_with_start(
            "build phases link=10ms",
            "lto phases emit=4ms\nlink phases emit=3ms\nrun phases jit_loop_ms=2",
            0,
            None,
            None,
            8,
        );
        assert_eq!(profile.wall_ms, 10.0);
        let phases: Vec<_> =
            profile.top_phases_wall.iter().map(|p| (p.name.as_str(), p.wall_ms)).collect();
        assert_eq!(
            phases,
            [("link", 10.0), ("lto.emit", 4.0), ("link.emit", 3.0), ("jit_loop", 2.0)]
        );
    }

    #[test]
    fn front_rollup_covers_export_and_jit_prewarm_marks() {
        let marks = "phases export_crates 3000000 · build_jit_stub_walk 2000000 · build_jit_pgo_prewarm 1000000 · build_jit_pgo_frontier_reused 500000";
        let profile = parse_profile_with_start("build phases front=10ms", marks, 0, None, None, 8);
        assert_eq!(profile.wall_ms, 10.0);
        assert_eq!(profile.top_phases_wall.len(), 5);
        assert_eq!(parse_profile_with_start(marks, "", 0, None, None, 8).wall_ms, 6.5);
    }

    #[test]
    fn lto_cpu_survives_build_wall_selection() {
        let profile = parse_profile_summary(
            "build phases front=1ms\nlto phases emit=2ms self_cpu_ns=900",
            0.0,
            0.0,
            0,
            8,
        );
        assert_eq!(profile.wall_ms, 1.0);
        assert_eq!(
            profile.top_phases_cpu.first().map(|p| (p.name.as_str(), p.self_cpu_ns, p.wall_ms)),
            Some(("emit", 900, 2.0))
        );
    }

    #[test]
    fn every_source_competes_for_the_top_five_cpu_phases() {
        let rows = "phase used parse: used: 700 ns user
beside bodies, 2 stretches on other threads: used: 600 ns user
phases export_lto 1000000 self_cpu_ns=500
build phases front=1ms self_cpu_ns=400 lto=1ms self_cpu_ns=20
lto phases emit=2ms self_cpu_ns=300
link phases write=3ms self_cpu_ns=200
run phases setup_ms=4 self_cpu_ns=100";
        let profile = parse_profile_with_start(rows, rows, 0, None, None, 8);
        assert_eq!(profile.wall_ms, 2.0);
        assert_eq!(profile.top_phases_cpu.len(), 5);
        let ranked: Vec<_> = profile
            .top_phases_cpu
            .iter()
            .map(|phase| (phase.name.as_str(), phase.self_cpu_ns))
            .collect();
        assert_eq!(
            ranked,
            [("parse", 700), ("bodies", 600), ("lto", 500), ("front", 400), ("emit", 300)]
        );
        for (name, ns) in [("write", 200), ("setup", 100)] {
            assert!(profile.phase_shares.iter().any(|p| p.name == name && p.self_cpu_ns == ns));
        }
    }

    #[test]
    fn repeated_phases_sum_within_each_source() {
        let profile = parse_profile_summary(
            "phases front 2000000 · front 3000000 · emit 1000000\n\
             build phases front=4ms self_cpu_ns=300 emit=2ms self_cpu_ns=10\n\
             build phases emit=3ms self_cpu_ns=20\n\
             phase used front: 200 ns user\nphase used front: 250 ns user",
            10.0,
            0.0,
            0,
            8,
        );
        let phases: Vec<_> = profile
            .phase_shares
            .iter()
            .map(|p| (p.name.as_str(), p.wall_ms, p.self_cpu_ns))
            .collect();
        assert_eq!(phases, [("emit", 5.0, 30), ("front", 5.0, 450)]);
        let marks = parse_profile_summary("phases front 2000000 · front 3000000", 5.0, 0.0, 0, 8);
        assert_eq!(marks.top_phases_wall.first().map(|p| p.wall_ms), Some(5.0));
    }

    #[test]
    fn longest_qualifying_tail_survives_a_shorter_higher_ratio() {
        let long = "bodies: lpt tail: bodies_max_single_ms=600.0 bodies_lpt_tail_ratio=0.75";
        let short = "bodies: lpt tail: bodies_max_single_ms=9.0 bodies_lpt_tail_ratio=0.90";
        let parse = |text: &str, wall| parse_profile_summary(text, wall, 0.0, 0, 8);
        let mut merged = parse("", 100.0);
        merged.merge(&parse(&format!("{short}\n{long}"), 900.0));
        for profile in [parse(&format!("{long}\n{short}"), 1000.0), merged] {
            assert_eq!((profile.bodies_max_single_ms, profile.bodies_lpt_tail_ratio), (9.0, 0.90));
            assert_eq!(
                profile.speedup_opportunities,
                ["🚨 >50% speedup: LPT tail 600.0ms (ratio 0.75)"]
            );
        }
    }

    #[test]
    fn highest_tail_ratio_keeps_its_own_duration_across_lines_and_builds() {
        let long = "bodies: lpt tail: bodies_max_single_ms=600.0 bodies_lpt_tail_ratio=0.10";
        let short = "bodies: lpt tail: bodies_max_single_ms=9.0 bodies_lpt_tail_ratio=0.90";
        let parse = |text: &str, wall| parse_profile_summary(text, wall, 0.0, 0, 8);
        let mut merged = parse(short, 100.0);
        merged.merge(&parse(long, 900.0));
        for profile in [parse(&format!("{long}\n{short}"), 1000.0), merged] {
            assert_eq!((profile.bodies_max_single_ms, profile.bodies_lpt_tail_ratio), (9.0, 0.90));
            assert!(profile.speedup_opportunities.is_empty());
        }
        let tie = "bodies: lpt tail: bodies_max_single_ms=12.0 bodies_lpt_tail_ratio=0.90";
        assert_eq!(parse(&format!("{short}\n{tie}"), 1000.0).bodies_max_single_ms, 12.0);
    }

    #[test]
    fn opportunities_survive_legacy_alert_filters() {
        let short = parse_profile_summary("build phases front=3ms", 4.0, 0.0, 0, 8);
        assert!(short.alerts.is_empty());
        assert_eq!(short.speedup_opportunities, ["🚨 >50% speedup: phase front is 75.0% of wall"]);

        // 400/330 average cores on two workers implies s = 2 / (400/330) - 1.
        let serial = parse_profile_summary("workers=2", 330.0, 400.0, 0, 2);
        assert!(serial.alerts.is_empty());
        assert_eq!(
            serial.speedup_opportunities,
            ["🚨 >50% speedup: Amdahl serial fraction s=0.65"]
        );
    }

    #[test]
    fn stages_require_a_clean_finish_even_with_no_entries() {
        let parse = |rows: &str| {
            parse_profile_summary(
                &format!("engine stages (entered, identical)\n{rows}"),
                1.0,
                0.0,
                0,
                8,
            )
        };
        let empty = parse(FINISH);
        assert!(empty.has_waste_telemetry);
        assert_eq!(empty.wasted_entries, 0);
        let standalone = parse(&format!("Bodies: 5 3\n{FINISH}"));
        assert!(standalone.has_waste_telemetry);
        assert_eq!((standalone.entered_tasks, standalone.wasted_entries), (5, 3));
        let combined = parse(&format!("Heads: {} 0\nBodies: 5 3\n{FINISH}", u32::MAX));
        assert!(combined.has_waste_telemetry);
        assert_eq!(combined.entered_tasks, u64::from(u32::MAX) + 5);
        let oversized = parse(&format!("Heads: {} 0\nBodies: 5 3\n{FINISH}", u64::MAX));
        assert!(!oversized.has_waste_telemetry);
        for rows in [
            "finish:garbage",
            "finish: owed cells 1, settled 2, saw calls 3, reads compared 4, 18446744073709551616 ms",
            &format!("{FINISH} extra"),
            &format!("Bogus: 2 1\n{FINISH}"),
            &format!("Bodies: 0 0\n{FINISH}"),
            &FINISH.replace("settled 2", "settled +2"),
            &FINISH.replace("saw calls 3", "saw calls +2"),
            &format!("Bodies: 2 1\nBodies: 2 1\n{FINISH}"),
            &format!("Outlines: 3 2\nBodies: bad\n{FINISH}"),
            "Outlines: 3 2",
            &format!("Outlines: 1 2\n{FINISH}"),
            &format!("Outlines: 3 2\n\n{FINISH}"),
            &format!("{FINISH}\nengine stages (entered, identical)\nOutlines: 3 2"),
            &format!("{FINISH}\nengine stages (entered, identical)\nbad\n{FINISH}"),
        ] {
            assert!(!parse(rows).has_waste_telemetry, "{rows}");
        }
        assert!(!parse("Outlines: 3 2\nwasted_entries=1").has_waste_telemetry);
        let explicit = parse_profile_summary("wasted_entries=1", 1.0, 0.0, 0, 8);
        assert!(explicit.has_waste_telemetry);
        assert_eq!(explicit.wasted_entries, 1);
    }

    #[test]
    fn finish_counters_match_engine_widths() {
        for (owed, settled, valid) in [
            (4294967295_u64, 4294967295_u64, true),
            (4294967296, 4294967295, false),
            (4294967295, 4294967296, false),
        ] {
            let max = u64::MAX;
            let text = format!(
                "engine stages (entered, identical)\nfinish: owed cells {owed}, settled {settled}, saw calls {max}, reads compared {max}, {max} ms"
            );
            assert_eq!(
                parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry,
                valid,
                "{text}"
            );
        }
    }

    #[test]
    fn stray_or_duplicate_finish_invalidates_explicit_waste() {
        for prefix in ["", &format!("engine stages (entered, identical)\n{FINISH}\n")] {
            for terminator in [FINISH, "finish:garbage"] {
                let text = format!("{prefix}{terminator}\nwasted_entries=0");
                assert!(
                    !parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry,
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn engine_headers_cannot_reopen_a_finished_section() {
        for (first, second) in [
            ("phases (planned, entered)", "stages (entered, identical)"),
            ("stages (entered, identical)", "phases (planned, entered)"),
        ] {
            let text = format!("engine {first}\n{FINISH}\nengine {second}\n{FINISH}");
            assert!(!parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry, "{text}");
        }
    }

    #[test]
    fn malformed_phases_invalidate_even_complete_stages() {
        let text = format!(
            "engine phases (stage, wave: planned, entered)\nBodies 0: bad\n\
                    engine stages (entered, identical)\nBodies: 2 0\n{FINISH}"
        );
        assert!(!parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry);
    }

    #[test]
    fn empty_engine_phases_still_require_stages_before_finish() {
        let text = "engine phases (stage, wave: planned, entered)\n\
                    finish: owed cells 0, settled 0, saw calls 0, reads compared 0, 0 ms\n\
                    wasted_entries=0";
        assert!(!parse_profile_summary(text, 1.0, 0.0, 0, 8).has_waste_telemetry);
    }

    #[test]
    fn explicit_zero_cannot_rescue_malformed_or_truncated_engine_tables() {
        for text in [
            "wasted_entries=0\nengine stages (entered, identical)\nBodies: 2 0",
            &format!("engine stages (entered, identical)\nBodies: bad\n{FINISH}\nwasted_entries=0"),
            &format!("engine phases (planned, entered)\nBodies 0: bad\n{FINISH}\nwasted_entries=0"),
            "engine phases (stage, wave: planned, entered)\nBodies 0: 2 0\nwasted_entries=0",
            "wasted_entries=0\nengine phases (stage, wave: planned, entered)\nBodies 0: 2 0",
        ] {
            assert!(!parse_profile_summary(text, 1.0, 0.0, 0, 8).has_waste_telemetry, "{text}");
        }
    }

    #[test]
    fn parallelism_estimates_require_observed_workers() {
        let parse = |text, cpu_ms| parse_profile_summary(text, 300.0, cpu_ms, 0, 8);
        let missing = parse("driver: certificate", 450.0);
        assert_eq!(missing.avg_cores, 1.5);
        assert_eq!(missing.amdahl_serial_fraction, None);
        assert!(missing.speedup_opportunities.is_empty());
        assert!(missing.alerts.is_empty());
        let granted = parse("granted_workers=2", 450.0);
        assert!(granted.amdahl_serial_fraction.is_some_and(|s| (s - 1.0 / 3.0).abs() < 1e-12));

        // Exercise the alert below its strict 1.5-core cutoff too.
        assert!(parse("", 300.0).alerts.is_empty());
        let mut observed = parse("workers=8", 300.0);
        assert!(observed.alerts.iter().any(|a| a.contains("LOW PARALLELISM")));
        observed.merge(&missing);
        assert_eq!(observed.amdahl_serial_fraction, None);
        assert!(observed.alerts.is_empty());
    }

    #[test]
    fn merged_amdahl_requires_uniform_worker_grants() {
        let parse = |text| parse_profile_summary(text, 1.0, 2.0, 0, 8);
        let mut mixed = parse("granted_workers=1");
        mixed.merge(&parse("granted_workers=8"));
        assert_eq!(mixed.amdahl_serial_fraction, None);
        let mut nested = parse("granted_workers=8");
        nested.merge(&mixed);
        assert_eq!(nested.amdahl_serial_fraction, None);

        let mut uniform = parse("granted_workers=4");
        uniform.merge(&parse("granted_workers=4"));
        assert!(uniform.amdahl_serial_fraction.is_some());
    }

    #[test]
    fn worker_grant_takes_precedence_over_request() {
        let parse = |text| parse_profile_summary(text, 1.0, 8.0, 0, 8);
        assert_eq!(parse("").effective_cores, 8);
        assert_eq!(parse("workers=4").effective_cores, 4);
        let granted = parse("granted_workers=2\nworkers=4");
        assert_eq!(granted.effective_cores, 2);
        assert_eq!(granted.avg_cores, 2.0);
    }

    #[test]
    fn bodies_reports_the_granted_worker_count() {
        let text = "bodies: 12 entered, 12 checked, 0 refused, 0 in files no crate holds; 1 run(s) on 2 worker(s)";
        let summary = parse_profile_summary(text, 1.0, 8.0, 0, 8);
        assert_eq!(summary.effective_cores, 2);
    }

    #[test]
    fn decimal_and_binary_resident_sizes_are_reported_in_mib() {
        assert_eq!(parse_size_to_mb("1048.576 kB"), Some(1.0));
        assert_eq!(parse_size_to_mb("256.0 MiB"), Some(256.0));
    }

    #[test]
    fn zero_and_invalid_durations_do_not_leak_cpu_to_previous_phase() {
        let profile = parse_profile_summary(
            "build phases front=1ms verify=0ms self_cpu_ns=900",
            1.0,
            0.0,
            0,
            8,
        );
        let cpu: Vec<_> =
            profile.phase_shares.iter().map(|p| (p.name.as_str(), p.self_cpu_ns)).collect();
        assert_eq!(cpu, [("front", 0), ("verify", 900)]);
        for token in
            ["verify=badms", "verify=NaNms", "verify=infms", "verify=-1ms", "count=1", "bad"]
        {
            let text = format!("link phases front=1ms {token} self_cpu_ns=900");
            assert!(
                parse_profile_summary(&text, 1.0, 0.0, 0, 8).top_phases_cpu.is_empty(),
                "{text}"
            );
        }
    }

    #[test]
    fn malformed_explicit_waste_invalidates_every_source() {
        for invalid in [
            "wasted_entries=0 wasted_entries=bad",
            "wasted_entries=99999999999999999999999",
            "wasted_entries=bad\nwasted_entries=0",
            "wasted_entries=0\nwasted_entries=",
        ] {
            for prefix in [
                String::new(),
                format!("engine stages (entered, identical)\nBodies: 5 1\n{FINISH}\n"),
                format!("driver: certificate\n{CERTIFICATE_STOOD}\n"),
            ] {
                let text = format!("{prefix}{invalid}");
                assert!(
                    !parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry,
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn engine_rows_require_unsigned_ascii_digits_within_wire_widths() {
        for row in [
            "Bodies 70000: 1 1",
            "Bodies 0: 5000000000 1",
            "Bodies 0: 1 5000000000",
            "Bodies +2: 1 1",
            "Bodies 0: +2 1",
            "Bodies 0: 1 +1",
        ] {
            assert_eq!(super::engine_phase_counts(row), None, "{row}");
            let text = format!(
                "engine phases (planned, entered)\n{row}\nengine stages (entered, identical)\nBodies: 1 0\n{FINISH}"
            );
            assert!(!parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry, "{row}");
        }
        for row in ["Bodies: 5000000000 1", "Bodies: 1 5000000000", "Bodies: +2 1", "Bodies: 2 +2"]
        {
            assert_eq!(super::engine_counts(row), None, "{row}");
            let text = format!("engine stages (entered, identical)\n{row}\n{FINISH}");
            assert!(!parse_profile_summary(&text, 1.0, 0.0, 0, 8).has_waste_telemetry, "{row}");
        }
        assert_eq!(
            super::engine_phase_counts("Bodies 65535: 4294967295 4294967295"),
            Some((5, u64::from(u32::MAX), u64::from(u32::MAX)))
        );
    }

    #[test]
    fn every_workspace_needs_waste_telemetry() {
        let parse = |text: &str| parse_profile_summary(text, 1.0, 0.0, 0, 8);
        let mut merged =
            parse(&format!("engine stages (entered, identical)\n  Outlines: 2 0\n{FINISH}"));
        merged.merge(&parse("wasted_entries=0"));
        assert!(merged.has_waste_telemetry);
        for text in [
            "",
            "wasted_entries=-2",
            "engine phases (planned, entered)\n  Outlines 0: 2 0",
            "engine stages (entered, identical)\n  Outlines: 2 bad",
            "engine stages (entered, identical)\n  Outlines: 1 2",
        ] {
            assert!(!parse(text).has_waste_telemetry, "{text}");
        }
        merged.merge(&parse(""));
        assert!(!merged.has_waste_telemetry);
        assert_eq!(merged.amdahl_tab(), "null");
    }

    #[test]
    fn control_escapes_are_four_hex_digits() {
        assert_eq!(tab_quoted("a\x7fb"), "\"a\\u007fb\"");
        assert_eq!(tab_quoted("\t\u{1f}"), r#""\u0009\u001f""#);
    }
}
