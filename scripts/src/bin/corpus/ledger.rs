//! 5-layer fail-fast persistent corpus ledger, linear-envelope perf/fuel/RSS anomaly evaluator,
//! `.blaze/profile.txt` phase parser, and iteration planner (`--frontier`, `--cluster`,
//! `--repros-only`, `--full-sweep`).

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs::OpenOptions,
    io::Write as _,
    path::{Path, PathBuf},
};

use blaze_script::{Map, Put, Value, json};

use super::{
    Kind, MAX_COPY_DEPTH, Status,
    scheduler::DepGraph,
};

pub(crate) const DEFAULT_MAX_MS_PER_KLOC: u64 = 500;
pub(crate) const DEFAULT_MIN_ANOMALY_MS: u64 = 1_500;
pub(crate) const DEFAULT_MAX_RSS_MB_PER_KLOC: u64 = 128;
pub(crate) const DEFAULT_MIN_ANOMALY_RSS_MB: u64 = 256;
pub(crate) const DEFAULT_TIMEOUT_MS: u64 = 60_000;

/// Canonical crate identifier (`name@version`) used across ledger, DAG scheduler, and reports.
pub(crate) fn crate_id(name: &str, version: &str) -> String {
    format!("{name}@{version}")
}

/// Ordered 5-layer compilation & parity progression tracked per crate in the persistent ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum PassLayer {
    None,
    L0ParseZir,
    L1ExpandResolve,
    L2CheckTypeckBorrow,
    L3Codegen,
    L4TestParity,
}

impl PassLayer {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            PassLayer::None => "none",
            PassLayer::L0ParseZir => "l0_parse_zir",
            PassLayer::L1ExpandResolve => "l1_expand_resolve",
            PassLayer::L2CheckTypeckBorrow => "l2_check_typeck_borrow",
            PassLayer::L3Codegen => "l3_codegen",
            PassLayer::L4TestParity => "l4_test_parity",
        }
    }

    pub(crate) fn short_tag(self) -> &'static str {
        match self {
            PassLayer::None => "none",
            PassLayer::L0ParseZir => "l0",
            PassLayer::L1ExpandResolve => "l1",
            PassLayer::L2CheckTypeckBorrow => "l2",
            PassLayer::L3Codegen => "l3",
            PassLayer::L4TestParity => "l4",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<PassLayer> {
        match s {
            "none" => Some(PassLayer::None),
            "l0" | "l0_parse_zir" => Some(PassLayer::L0ParseZir),
            "l1" | "l1_expand_resolve" => Some(PassLayer::L1ExpandResolve),
            "l2" | "l2_check_typeck_borrow" => Some(PassLayer::L2CheckTypeckBorrow),
            "l3" | "l3_codegen" => Some(PassLayer::L3Codegen),
            "l4" | "l4_test_parity" => Some(PassLayer::L4TestParity),
            _ => None,
        }
    }

    pub(crate) fn target_for_kind(kind: Kind) -> PassLayer {
        match kind {
            Kind::Check => PassLayer::L2CheckTypeckBorrow,
            Kind::Test => PassLayer::L4TestParity,
        }
    }

    pub(crate) fn prior_layer(self) -> PassLayer {
        match self {
            PassLayer::None | PassLayer::L0ParseZir => PassLayer::None,
            PassLayer::L1ExpandResolve => PassLayer::L0ParseZir,
            PassLayer::L2CheckTypeckBorrow => PassLayer::L1ExpandResolve,
            PassLayer::L3Codegen => PassLayer::L2CheckTypeckBorrow,
            PassLayer::L4TestParity => PassLayer::L3Codegen,
        }
    }
}

/// First-class outcome / bug taxonomy including performance, fuel, and RSS scaling anomalies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum FailKind {
    None,
    CompileError {
        code: Option<String>,
        message_template: String,
    },
    IcePanic {
        panic_site: String,
        message_template: String,
    },
    ScopeRefusal {
        refusal_tag: String,
    },
    FetchError {
        reason: String,
    },
    SkippedPlatform,
    BlockedBy {
        root_crate: String,
    },
    PerfAnomaly {
        slowest_phase: String,
        ms_per_kloc: u64,
        fuel_exhausted: bool,
    },
    RssAnomaly {
        slowest_phase: String,
        rss_mb_per_kloc: u64,
        peak_rss_kb: u64,
    },
    Timeout {
        slowest_phase: String,
        elapsed_ms: u64,
    },
}

impl FailKind {
    pub(crate) fn tag(&self) -> &'static str {
        match self {
            FailKind::None => "none",
            FailKind::CompileError { .. } => "compile_err",
            FailKind::IcePanic { .. } => "ice_panic",
            FailKind::ScopeRefusal { .. } => "scope_refusal",
            FailKind::FetchError { .. } => "fetch_err",
            FailKind::SkippedPlatform => "skipped_platform",
            FailKind::BlockedBy { .. } => "blocked_by",
            FailKind::PerfAnomaly { fuel_exhausted: true, .. } => "fuel_blowup",
            FailKind::PerfAnomaly { fuel_exhausted: false, .. } => "perf_anomaly",
            FailKind::RssAnomaly { .. } => "rss_anomaly",
            FailKind::Timeout { .. } => "timeout",
        }
    }

    pub(crate) fn is_failure(&self) -> bool {
        !matches!(self, FailKind::None | FailKind::SkippedPlatform)
    }

    pub(crate) fn is_direct_failure(&self) -> bool {
        self.is_failure() && !matches!(self, FailKind::BlockedBy { .. })
    }

    pub(crate) fn is_anomaly(&self) -> bool {
        matches!(
            self,
            FailKind::PerfAnomaly { .. } | FailKind::RssAnomaly { .. } | FailKind::Timeout { .. }
        )
    }

    pub(crate) fn slowest_phase(&self) -> Option<&str> {
        match self {
            FailKind::PerfAnomaly { slowest_phase, .. }
            | FailKind::RssAnomaly { slowest_phase, .. }
            | FailKind::Timeout { slowest_phase, .. } => Some(slowest_phase.as_str()),
            FailKind::None | FailKind::CompileError { .. } | FailKind::IcePanic { .. }
            | FailKind::ScopeRefusal { .. } | FailKind::FetchError { .. }
            | FailKind::SkippedPlatform | FailKind::BlockedBy { .. } => None,
        }
    }

    pub(crate) fn to_json_value(&self) -> Value {
        let mut obj = json::map();
        match self {
            FailKind::None => {
                obj.put("kind", json::text("none"));
            }
            FailKind::CompileError { code, message_template } => {
                obj.put("kind", json::text("compile_err"));
                if let Some(c) = code {
                    obj.put("code", json::text(c));
                }
                obj.put("message_template", json::text(message_template));
            }
            FailKind::IcePanic { panic_site, message_template } => {
                obj.put("kind", json::text("ice_panic"));
                obj.put("panic_site", json::text(panic_site));
                obj.put("message_template", json::text(message_template));
            }
            FailKind::ScopeRefusal { refusal_tag } => {
                obj.put("kind", json::text("scope_refusal"));
                obj.put("refusal_tag", json::text(refusal_tag));
            }
            FailKind::FetchError { reason } => {
                obj.put("kind", json::text("fetch_err"));
                obj.put("reason", json::text(reason));
            }
            FailKind::SkippedPlatform => {
                obj.put("kind", json::text("skipped_platform"));
            }
            FailKind::BlockedBy { root_crate } => {
                obj.put("kind", json::text("blocked_by"));
                obj.put("root_crate", json::text(root_crate));
            }
            FailKind::PerfAnomaly { slowest_phase, ms_per_kloc, fuel_exhausted } => {
                obj.put("kind", json::text("perf_anomaly"));
                obj.put("slowest_phase", json::text(slowest_phase));
                obj.put("ms_per_kloc", json::of(ms_per_kloc));
                obj.put("fuel_exhausted", json::of(fuel_exhausted));
            }
            FailKind::RssAnomaly { slowest_phase, rss_mb_per_kloc, peak_rss_kb } => {
                obj.put("kind", json::text("rss_anomaly"));
                obj.put("slowest_phase", json::text(slowest_phase));
                obj.put("rss_mb_per_kloc", json::of(rss_mb_per_kloc));
                obj.put("peak_rss_kb", json::of(peak_rss_kb));
            }
            FailKind::Timeout { slowest_phase, elapsed_ms } => {
                obj.put("kind", json::text("timeout"));
                obj.put("slowest_phase", json::text(slowest_phase));
                obj.put("elapsed_ms", json::of(elapsed_ms));
            }
        }
        Value::Map(obj)
    }

    pub(crate) fn from_json_value(val: &Value) -> Result<FailKind, String> {
        let obj = val.as_map().ok_or_else(|| "fail_kind must be a JSON object".to_owned())?;
        let kind = req_str(obj, "kind")?;
        match kind.as_str() {
            "none" => Ok(FailKind::None),
            "compile_err" => Ok(FailKind::CompileError {
                code: opt_str(obj, "code")?,
                message_template: req_str(obj, "message_template")?,
            }),
            "ice_panic" => Ok(FailKind::IcePanic {
                panic_site: req_str(obj, "panic_site")?,
                message_template: req_str(obj, "message_template")?,
            }),
            "scope_refusal" => {
                Ok(FailKind::ScopeRefusal { refusal_tag: req_str(obj, "refusal_tag")? })
            }
            "fetch_err" => Ok(FailKind::FetchError { reason: req_str(obj, "reason")? }),
            "skipped_platform" => Ok(FailKind::SkippedPlatform),
            "blocked_by" => Ok(FailKind::BlockedBy { root_crate: req_str(obj, "root_crate")? }),
            "perf_anomaly" => Ok(FailKind::PerfAnomaly {
                slowest_phase: req_str(obj, "slowest_phase")?,
                ms_per_kloc: req_u64(obj, "ms_per_kloc")?,
                fuel_exhausted: req_bool(obj, "fuel_exhausted")?,
            }),
            "rss_anomaly" => Ok(FailKind::RssAnomaly {
                slowest_phase: req_str(obj, "slowest_phase")?,
                rss_mb_per_kloc: req_u64(obj, "rss_mb_per_kloc")?,
                peak_rss_kb: req_u64(obj, "peak_rss_kb")?,
            }),
            "timeout" => Ok(FailKind::Timeout {
                slowest_phase: req_str(obj, "slowest_phase")?,
                elapsed_ms: req_u64(obj, "elapsed_ms")?,
            }),
            other => Err(format!("unknown fail_kind {other:?}")),
        }
    }
}

/// Configurable linear-envelope budgets turning unexpected slowness, fuel blowup, or RSS blowup
/// into first-class compiler bugs even when the crate exits with status 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct AnomalyBudgets {
    pub(crate) max_ms_per_kloc: u64,
    pub(crate) min_anomaly_ms: u64,
    pub(crate) max_rss_mb_per_kloc: u64,
    pub(crate) min_anomaly_rss_mb: u64,
    pub(crate) timeout_ms: u64,
}

impl Default for AnomalyBudgets {
    fn default() -> AnomalyBudgets {
        AnomalyBudgets {
            max_ms_per_kloc: DEFAULT_MAX_MS_PER_KLOC,
            min_anomaly_ms: DEFAULT_MIN_ANOMALY_MS,
            max_rss_mb_per_kloc: DEFAULT_MAX_RSS_MB_PER_KLOC,
            min_anomaly_rss_mb: DEFAULT_MIN_ANOMALY_RSS_MB,
            timeout_ms: DEFAULT_TIMEOUT_MS,
        }
    }
}

/// Metrics extracted from `.blaze/profile.txt` (sans-IO parser).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct ProfileMetrics {
    pub(crate) slowest_phase: Option<String>,
    pub(crate) slowest_phase_ms: u64,
    pub(crate) peak_rss_kb: u64,
    pub(crate) phase_ms: BTreeMap<String, u64>,
}

/// Parses Blaze's `.blaze/profile.txt` output to identify the slowest compiler phase and peak RSS.
pub(crate) fn parse_profile_metrics(profile_text: &str) -> ProfileMetrics {
    let mut metrics = ProfileMetrics::default();
    for raw_line in profile_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        // Main phase wall-time summary line:
        // `phases       process start to runtime start 123 · runtime start to main 456 · typeck 980000000 · in main ...`
        if let Some(rest) = line.strip_prefix("phases") {
            let rest = rest.trim_start();
            for segment in rest.split('·') {
                let seg = segment.trim();
                if seg.is_empty()
                    || seg.starts_with("process start")
                    || seg.starts_with("runtime start")
                    || seg.starts_with("in main")
                {
                    continue;
                }
                // Strip optional trailing parenthetical note.
                let clean = seg.split('(').next().unwrap_or(seg).trim();
                if let Some((name, ns_str)) = clean.rsplit_once(' ') {
                    let Ok(ns) = ns_str.trim().parse::<u64>() else { continue };
                    let name = canonical_phase_name(name.trim());
                    if !name.is_empty() {
                        let ms = ns / 1_000_000;
                        let entry = metrics.phase_ms.entry(name).or_insert(0);
                        *entry = (*entry).max(ms);
                    }
                }
            }
        }
        // Sub-phase millisecond breakdowns:
        // `build phases mode=aot front=10ms walk=50ms (verify=20ms) lto=30ms ...`
        // `lto phases   bfs=5ms pgo=1ms inline=20ms prep=4ms emit=80ms ...`
        // `link phases  assemble=5ms ...`
        // `run phases   pre_front_ms=5 jit_loop_ms=90 ...`
        if line.starts_with("build phases")
            || line.starts_with("lto phases")
            || line.starts_with("link phases")
            || line.starts_with("run phases")
        {
            for token in line.split_whitespace() {
                let cleaned = token.trim_matches(|c: char| matches!(c, '(' | ')' | ','));
                if let Some((key, val)) = cleaned.split_once('=') {
                    let (phase, number) = match (val.strip_suffix("ms"), key.strip_suffix("_ms")) {
                        (Some(number), _) => (key, number),
                        (None, Some(base_key)) => (base_key, val),
                        (None, None) => continue,
                    };
                    if let Ok(ms) = number.parse::<u64>() {
                        let name = canonical_phase_name(phase);
                        if !name.is_empty() {
                            let entry = metrics.phase_ms.entry(name).or_insert(0);
                            *entry = (*entry).max(ms);
                        }
                    }
                }
            }
        }
        // Resident memory counter from meter line:
        // `meter        accounted of the process's totals: ... · most resident 412.5 MiB`
        if let Some(kb) = line.split_once("most resident ")
            .and_then(|(_, after)| parse_size_to_kb(after.trim()))
        {
            metrics.peak_rss_kb = metrics.peak_rss_kb.max(kb);
        }
    }

    for (phase, &ms) in &metrics.phase_ms {
        if ms > metrics.slowest_phase_ms
            || (ms == metrics.slowest_phase_ms && metrics.slowest_phase.is_none())
        {
            metrics.slowest_phase_ms = ms;
            metrics.slowest_phase = Some(phase.clone());
        }
    }
    metrics
}

fn canonical_phase_name(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut prev_sep = false;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            prev_sep = false;
        } else if !out.is_empty() && !prev_sep {
            out.push('_');
            prev_sep = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    out
}

fn parse_size_to_kb(text: &str) -> Option<u64> {
    let mut parts = text.split_whitespace();
    let num_str = parts.next()?;
    let unit = parts.next().unwrap_or("B");
    let unit = unit.trim_end_matches(|c: char| matches!(c, ',' | ';' | ')' | '.'));
    // Parse integer + optional single fractional digit without floats.
    let (whole_str, frac_str) = match num_str.split_once('.') {
        Some((w, f)) => (w, f),
        None => (num_str, ""),
    };
    let whole = u128::from(whole_str.parse::<u64>().ok()?);
    let tenths = frac_str
        .chars()
        .next()
        .and_then(|c| c.to_digit(10))
        .map(u128::from)
        .unwrap_or(0);
    // Keep the extra decimal digit through unit conversion, even at u64::MAX.
    let scaled_x10 = whole.checked_mul(10)?.checked_add(tenths)?;
    let kb = match unit {
        "B" | "bytes" => scaled_x10 / 10_240,
        "KB" | "KiB" | "kB" => scaled_x10 / 10,
        "MB" | "MiB" => scaled_x10.checked_mul(1024)? / 10,
        "GB" | "GiB" => scaled_x10.checked_mul(1024 * 1024)? / 10,
        _ => return None,
    };
    Some(u64::try_from(kb).unwrap_or(u64::MAX))
}

/// Extracts `(fuel_used, fuel_exhausted)` from compiler diagnostics / stderr output.
pub(crate) fn parse_fuel_metrics(output: &str) -> (u64, bool) {
    let mut fuel_used = 0u64;
    let mut exhausted = false;
    for line in output.lines() {
        let lower = line.to_ascii_lowercase();
        if lower.contains("fuel exhausted")
            || lower.contains("blaze_fuel_limit")
            || lower.contains("out of fuel")
        {
            exhausted = true;
        }
        if lower.contains("fuel") {
            for token in line.split_whitespace() {
                let digits: String = token
                    .trim_matches(|c: char| !c.is_ascii_digit() && c != '_')
                    .chars()
                    .filter(|c| *c != '_')
                    .collect();
                if let Ok(n) = digits.parse::<u64>() {
                    fuel_used = fuel_used.max(n);
                }
            }
        }
    }
    (fuel_used, exhausted)
}

/// Counts non-empty lines of Rust source code under `dir` without following symlinks.
pub(crate) fn count_crate_rust_loc(dir: &Path) -> u64 {
    let src_dir = dir.join("src");
    let root = match src_dir.symlink_metadata() {
        Ok(meta) if meta.is_dir() => src_dir.as_path(),
        Ok(_) => dir,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => dir,
        Err(e) => super::fail(super::SCRIPT, &format!("inspect {}: {e}", src_dir.display())),
    };
    count_rust_loc_bounded(root, 0)
}

fn count_rust_loc_bounded(dir: &Path, depth: usize) -> u64 {
    if depth > MAX_COPY_DEPTH {
        super::fail(super::SCRIPT, &format!("LOC depth exceeded at {}", dir.display()));
    }
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| {
        super::fail(super::SCRIPT, &format!("read {}: {e}", dir.display()))
    });
    let mut total = 0u64;
    for entry in entries {
        let entry = entry.unwrap_or_else(|e| {
            super::fail(super::SCRIPT, &format!("read entry in {}: {e}", dir.display()))
        });
        let ft = entry.file_type().unwrap_or_else(|e| {
            super::fail(super::SCRIPT, &format!("inspect {}: {e}", entry.path().display()))
        });
        if ft.is_symlink() {
            continue;
        }
        let path = entry.path();
        if ft.is_dir() {
            let name = entry.file_name();
            if name == "target" || name == ".blaze" || name == ".git" {
                continue;
            }
            total = total.saturating_add(count_rust_loc_bounded(&path, depth + 1));
        } else if ft.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            let bytes = std::fs::read(&path).unwrap_or_else(|e| {
                super::fail(super::SCRIPT, &format!("read {}: {e}", path.display()))
            });
            let text = String::from_utf8_lossy(&bytes);
            let lines = u64::try_from(text.lines().filter(|l| !l.trim().is_empty()).count())
                .unwrap_or(u64::MAX);
            total = total.saturating_add(lines);
        }
    }
    total
}

/// Pure integer-only linear-envelope evaluator classifying timeouts, fuel blowups,
/// unexpected slowness (`ms/kLOC`), and RSS blowups (`MiB/kLOC`) as first-class failures.
pub(crate) fn evaluate_envelope(
    loc: u64,
    elapsed_ms: u64,
    peak_rss_kb: u64,
    fuel_exhausted: bool,
    timed_out: bool,
    slowest_phase: &str,
    budgets: AnomalyBudgets,
) -> Option<FailKind> {
    let phase = if slowest_phase.is_empty() { "unknown" } else { slowest_phase };
    let per_kloc = |value: u64| {
        let scaled = u128::from(value).saturating_mul(1000) / u128::from(loc.max(1));
        u64::try_from(scaled).unwrap_or(u64::MAX)
    };
    let ms_per_kloc = per_kloc(elapsed_ms);

    if timed_out {
        return Some(FailKind::Timeout { slowest_phase: phase.to_owned(), elapsed_ms });
    }
    if fuel_exhausted {
        return Some(FailKind::PerfAnomaly {
            slowest_phase: phase.to_owned(),
            ms_per_kloc,
            fuel_exhausted: true,
        });
    }
    if elapsed_ms >= budgets.min_anomaly_ms && ms_per_kloc > budgets.max_ms_per_kloc {
        return Some(FailKind::PerfAnomaly {
            slowest_phase: phase.to_owned(),
            ms_per_kloc,
            fuel_exhausted: false,
        });
    }
    let peak_rss_mb = peak_rss_kb / 1024;
    let rss_mb_per_kloc = per_kloc(peak_rss_mb);
    if peak_rss_mb >= budgets.min_anomaly_rss_mb && rss_mb_per_kloc > budgets.max_rss_mb_per_kloc {
        return Some(FailKind::RssAnomaly {
            slowest_phase: phase.to_owned(),
            rss_mb_per_kloc,
            peak_rss_kb,
        });
    }
    None
}

/// Infers the earliest failing compilation layer from diagnostic output, status, and fail kind.
pub(crate) fn infer_fail_layer(
    kind: Kind,
    status: Status,
    fail_kind: &FailKind,
    diagnostics: &str,
    first_error: &str,
) -> PassLayer {
    if let Some(phase) = fail_kind.slowest_phase() {
        let lower = phase.to_ascii_lowercase();
        if lower.contains("parse") || lower.contains("lex") || lower.contains("zir") {
            return PassLayer::L0ParseZir;
        }
        if lower.contains("expand")
            || lower.contains("macro")
            || lower.contains("name")
            || lower.contains("scope")
            || lower.contains("resolve")
        {
            return PassLayer::L1ExpandResolve;
        }
        if lower.contains("type")
            || lower.contains("borrow")
            || lower.contains("infer")
            || lower.contains("solve")
            || lower.contains("body")
            || lower.contains("check")
        {
            return PassLayer::L2CheckTypeckBorrow;
        }
        if lower.contains("lir")
            || lower.contains("emit")
            || lower.contains("lto")
            || lower.contains("link")
            || lower.contains("codegen")
            || lower.contains("jit")
            || lower.contains("isel")
        {
            return PassLayer::L3Codegen;
        }
        if lower.contains("test") || lower.contains("run") {
            return PassLayer::L4TestParity;
        }
    }

    match fail_kind {
        FailKind::ScopeRefusal { .. } => return PassLayer::L1ExpandResolve,
        FailKind::FetchError { .. } => return PassLayer::L0ParseZir,
        FailKind::None | FailKind::CompileError { .. } | FailKind::IcePanic { .. }
        | FailKind::SkippedPlatform | FailKind::BlockedBy { .. } | FailKind::PerfAnomaly { .. }
        | FailKind::RssAnomaly { .. } | FailKind::Timeout { .. } => {}
    }

    let sample = if first_error.is_empty() { diagnostics } else { first_error };
    let lower = sample.to_ascii_lowercase();
    if lower.contains("expected ")
        && (lower.contains("found `") || lower.contains("syntax") || lower.contains("parse"))
        || lower.contains("blaze-zir")
        || lower.contains("unexpected token")
        || lower.contains("unclosed delimiter")
    {
        return PassLayer::L0ParseZir;
    }
    if lower.contains("error[e04")
        || lower.contains("failed to resolve")
        || lower.contains("cannot find macro")
        || lower.contains("unresolved import")
        || lower.contains("blaze-expand")
        || lower.contains("blaze-scope")
        || lower.contains("proc-macro")
        || lower.contains("proc macro")
    {
        return PassLayer::L1ExpandResolve;
    }
    if lower.contains("blaze-lir")
        || lower.contains("blaze-emit")
        || lower.contains("blaze-link")
        || lower.contains("codegen")
        || lower.contains("relocation")
        || lower.contains("undefined symbol")
    {
        return PassLayer::L3Codegen;
    }
    if kind == Kind::Test
        && (lower.contains("test result: failed")
            || lower.contains("assertion `left == right` failed")
            || lower.contains("assertion failed"))
    {
        return PassLayer::L4TestParity;
    }
    if status == Status::Timeout {
        return PassLayer::target_for_kind(kind);
    }
    PassLayer::L2CheckTypeckBorrow
}

/// Persistent per-crate ledger record serialized as one compact JSONL line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LedgerEntry {
    pub(crate) crate_name: String,
    pub(crate) crate_version: String,
    pub(crate) pass_layer: PassLayer,
    pub(crate) first_fail_layer: Option<PassLayer>,
    pub(crate) fail_kind: FailKind,
    pub(crate) cluster_id: Option<String>,
    pub(crate) blocked_by: Option<String>,
    pub(crate) repro_path: Option<String>,
    pub(crate) compiler_build_id: String,
    pub(crate) loc: u64,
    pub(crate) elapsed_ms: u64,
    pub(crate) peak_rss_kb: u64,
    pub(crate) fuel_used: u64,
    pub(crate) fuel_exhausted: bool,
    pub(crate) slowest_phase: Option<String>,
    pub(crate) first_error: String,
    pub(crate) signature: String,
}

impl LedgerEntry {
    pub(crate) fn id(&self) -> String {
        crate_id(&self.crate_name, &self.crate_version)
    }

    pub(crate) fn passed_target(&self, target: PassLayer) -> bool {
        self.pass_layer >= target
            && !self.fail_kind.is_failure()
            && self.blocked_by.is_none()
    }

    pub(crate) fn to_json_value(&self) -> Value {
        let mut obj = json::map();
        obj.put("crate_name", json::text(&self.crate_name));
        obj.put("crate_version", json::text(&self.crate_version));
        obj.put("pass_layer", json::text(self.pass_layer.as_str()));
        obj.put(
            "first_fail_layer",
            match self.first_fail_layer {
                Some(layer) => json::text(layer.as_str()),
                None => Value::Null,
            },
        );
        obj.put("fail_kind", self.fail_kind.to_json_value());
        obj.put("cluster_id", json::of(&self.cluster_id));
        obj.put("blocked_by", json::of(&self.blocked_by));
        obj.put("repro_path", json::of(&self.repro_path));
        obj.put("compiler_build_id", json::text(&self.compiler_build_id));
        obj.put("loc", json::of(&self.loc));
        obj.put("elapsed_ms", json::of(&self.elapsed_ms));
        obj.put("peak_rss_kb", json::of(&self.peak_rss_kb));
        obj.put("fuel_used", json::of(&self.fuel_used));
        obj.put("fuel_exhausted", json::of(&self.fuel_exhausted));
        obj.put("slowest_phase", json::of(&self.slowest_phase));
        obj.put("first_error", json::text(&self.first_error));
        obj.put("signature", json::text(&self.signature));
        Value::Map(obj)
    }

    pub(crate) fn to_json_line(&self) -> String {
        json::to_string(&self.to_json_value())
    }

    pub(crate) fn from_json_line(line: &str) -> Result<LedgerEntry, String> {
        let val = json::parse(line).map_err(|e| format!("invalid JSON: {e}"))?;
        let obj = val.as_map().ok_or_else(|| "ledger row must be a JSON object".to_owned())?;
        let pass_raw = req_str(obj, "pass_layer")?;
        let pass_layer = PassLayer::parse(&pass_raw)
            .ok_or_else(|| format!("unknown pass_layer {pass_raw:?}"))?;
        let first_fail_layer = match opt_str(obj, "first_fail_layer")? {
            Some(raw) => Some(
                PassLayer::parse(&raw)
                    .ok_or_else(|| format!("unknown first_fail_layer {raw:?}"))?,
            ),
            None => None,
        };
        let fail_kind_val = obj
            .get("fail_kind")
            .ok_or_else(|| "missing required field `fail_kind`".to_owned())?;
        let fail_kind = FailKind::from_json_value(fail_kind_val)?;
        Ok(LedgerEntry {
            crate_name: req_str(obj, "crate_name")?,
            crate_version: req_str(obj, "crate_version")?,
            pass_layer,
            first_fail_layer,
            fail_kind,
            cluster_id: opt_str(obj, "cluster_id")?,
            blocked_by: opt_str(obj, "blocked_by")?,
            repro_path: opt_str(obj, "repro_path")?,
            compiler_build_id: req_str(obj, "compiler_build_id")?,
            loc: req_u64(obj, "loc")?,
            elapsed_ms: req_u64(obj, "elapsed_ms")?,
            peak_rss_kb: req_u64(obj, "peak_rss_kb")?,
            fuel_used: req_u64(obj, "fuel_used")?,
            fuel_exhausted: req_bool(obj, "fuel_exhausted")?,
            slowest_phase: opt_str(obj, "slowest_phase")?,
            first_error: req_str(obj, "first_error")?,
            signature: req_str(obj, "signature")?,
        })
    }
}

fn req_str(obj: &Map, key: &str) -> Result<String, String> {
    obj.get(key)
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| format!("missing or non-string field `{key}`"))
}

fn opt_str(obj: &Map, key: &str) -> Result<Option<String>, String> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(v) => v
            .as_str()
            .map(|s| Some(s.to_owned()))
            .ok_or_else(|| format!("field `{key}` must be a string or null")),
    }
}

fn req_u64(obj: &Map, key: &str) -> Result<u64, String> {
    obj.get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("missing or non-u64 field `{key}`"))
}

fn req_bool(obj: &Map, key: &str) -> Result<bool, String> {
    obj.get(key)
        .and_then(Value::as_bool)
        .ok_or_else(|| format!("missing or non-bool field `{key}`"))
}

/// Crisp iteration mode governing which crates execute on repeat runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IterationMode {
    /// Default on repeat runs: skip crates already at or above target layer; run ONLY failed,
    /// unseen, and newly unblocked dependents.
    Frontier,
    /// Re-run ONLY saved minimized repros + crates in `<cluster_id>` + crates `blocked_by` them.
    Cluster(String),
    /// Run ONLY saved minimized `.rs` repros in milliseconds (tight inner compiler fix loop).
    ReprosOnly,
    /// End-of-wave full sweep across every selected crate to catch regressions.
    FullSweep,
}

/// Decision output from `CorpusLedger::plan_iteration`. Marked `#[must_use]` so callers never
/// drop a computed iteration plan unread.
#[must_use]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IterationPlan {
    pub(crate) to_run: Vec<String>,
    pub(crate) skipped_passing: Vec<String>,
    pub(crate) skipped_out_of_cluster: Vec<String>,
    pub(crate) repro_files: Vec<PathBuf>,
}

/// Persistent per-crate corpus ledger backed by append-friendly JSONL.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct CorpusLedger {
    entries: BTreeMap<String, LedgerEntry>,
}

impl CorpusLedger {
    pub(crate) fn new() -> CorpusLedger {
        CorpusLedger { entries: BTreeMap::new() }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn upsert(&mut self, entry: LedgerEntry) {
        self.entries.insert(entry.id(), entry);
    }

    pub(crate) fn get(&self, id: &str) -> Option<&LedgerEntry> {
        self.entries.get(id)
    }

    pub(crate) fn entries(&self) -> &BTreeMap<String, LedgerEntry> {
        &self.entries
    }

    pub(crate) fn load_jsonl(path: &Path) -> Result<CorpusLedger, String> {
        let text = match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(CorpusLedger::new()),
            Err(e) => return Err(format!("failed to read ledger {}: {e}", path.display())),
        };
        let mut ledger = CorpusLedger::new();
        for (idx, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let entry = LedgerEntry::from_json_line(line)
                .map_err(|e| format!("{}:{}: {e}", path.display(), idx.saturating_add(1)))?;
            ledger.upsert(entry);
        }
        Ok(ledger)
    }

    pub(crate) fn append_jsonl(path: &Path, entry: &LedgerEntry) -> Result<(), String> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("create ledger dir {}: {e}", parent.display()))?;
        }
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|e| format!("open ledger {}: {e}", path.display()))?;
        writeln!(file, "{}", entry.to_json_line())
            .and_then(|()| file.flush())
            .map_err(|e| format!("append ledger {}: {e}", path.display()))
    }

    pub(crate) fn save_atomic(&self, path: &Path) -> Result<(), String> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("create ledger dir {}: {e}", parent.display()))?;
        }
        let (stage, mut file) = super::mirror::StagingFile::create(path)?;
        let tmp_path = &stage.0;
        {
            for entry in self.entries.values() {
                writeln!(file, "{}", entry.to_json_line())
                    .map_err(|e| format!("write temp ledger {}: {e}", tmp_path.display()))?;
            }
            file.sync_all()
                .map_err(|e| format!("sync temp ledger {}: {e}", tmp_path.display()))?;
        }
        drop(file);
        stage.commit(path)
    }

    /// Computes which crates to run vs skip for the requested iteration mode.
    pub(crate) fn plan_iteration(
        &self,
        crate_ids: &[String],
        mode: &IterationMode,
        target_layer: PassLayer,
        dep_graph: &DepGraph,
        repro_dir: Option<&Path>,
    ) -> IterationPlan {
        match mode {
            IterationMode::FullSweep => IterationPlan {
                to_run: crate_ids.to_vec(),
                skipped_passing: Vec::new(),
                skipped_out_of_cluster: Vec::new(),
                repro_files: Vec::new(),
            },
            IterationMode::ReprosOnly => {
                let mut repro_files = Vec::new();
                if let Some(dir) = repro_dir {
                    let read_dir = std::fs::read_dir(dir).unwrap_or_else(|e| {
                        super::fail(super::SCRIPT, &format!("read repro dir {}: {e}", dir.display()))
                    });
                    for entry in read_dir {
                        let entry = entry.unwrap_or_else(|e| {
                            super::fail(super::SCRIPT, &format!("read entry in {}: {e}", dir.display()))
                        });
                        let path = entry.path();
                        if (path.is_file() && path.extension().is_some_and(|e| e == "rs"))
                            || (path.is_dir() && path.join("Cargo.toml").is_file())
                        {
                            repro_files.push(path);
                        }
                    }
                }
                repro_files.sort();
                IterationPlan {
                    to_run: Vec::new(),
                    skipped_passing: Vec::new(),
                    skipped_out_of_cluster: Vec::new(),
                    repro_files,
                }
            }
            IterationMode::Frontier => {
                let mut to_run = Vec::new();
                let mut skipped_passing = Vec::new();
                for id in crate_ids {
                    if self.entries.get(id).is_some_and(|e| e.passed_target(target_layer)) {
                        skipped_passing.push(id.clone());
                    } else {
                        to_run.push(id.clone());
                    }
                }
                IterationPlan {
                    to_run,
                    skipped_passing,
                    skipped_out_of_cluster: Vec::new(),
                    repro_files: Vec::new(),
                }
            }
            IterationMode::Cluster(target_cluster) => {
                // Seed with direct members of `target_cluster` plus crates recorded `blocked_by`
                // them or transitively dependent on them in `dep_graph`.
                let mut selected = BTreeSet::new();
                let mut queue = VecDeque::new();
                let mut repro_files = Vec::new();

                if let Some(dir) = repro_dir {
                    let single_file = dir.join(format!("{target_cluster}.rs"));
                    let multi_dir = dir.join(target_cluster);
                    if single_file.is_file() {
                        repro_files.push(single_file);
                    } else if multi_dir.is_dir() && multi_dir.join("Cargo.toml").is_file() {
                        repro_files.push(multi_dir);
                    }
                }

                let mut blocked = BTreeMap::<&str, Vec<&String>>::new();
                for (id, entry) in &self.entries {
                    if let Some(root) = entry.blocked_by.as_deref() {
                        blocked.entry(root).or_default().push(id);
                    }
                    if entry.cluster_id.as_deref() == Some(target_cluster.as_str()) {
                        if let Some(rp) = &entry.repro_path {
                            let p = PathBuf::from(rp);
                            if (p.is_file() || p.join("Cargo.toml").is_file())
                                && !repro_files.contains(&p)
                            {
                                repro_files.push(p);
                            }
                        }
                        if selected.insert(id.clone()) {
                            queue.push_back(id.clone());
                        }
                    }
                }

                // Expand transitively through both recorded `blocked_by` edges and `dep_graph.rdeps`.
                while let Some(curr) = queue.pop_front() {
                    if let Some(ids) = blocked.get(curr.as_str()) {
                        for &other_id in ids {
                            if selected.insert(other_id.clone()) {
                                queue.push_back(other_id.clone());
                            }
                        }
                    }
                    for rdep in dep_graph.rdeps_of(&curr) {
                        if selected.insert(rdep.clone()) {
                            queue.push_back(rdep.clone());
                        }
                    }
                }

                let mut to_run = Vec::new();
                let mut skipped_passing = Vec::new();
                let mut skipped_out_of_cluster = Vec::new();
                for id in crate_ids {
                    if selected.contains(id) {
                        to_run.push(id.clone());
                    } else if self.entries.get(id).is_some_and(|e| e.passed_target(target_layer)) {
                        skipped_passing.push(id.clone());
                    } else {
                        skipped_out_of_cluster.push(id.clone());
                    }
                }
                repro_files.sort();
                IterationPlan { to_run, skipped_passing, skipped_out_of_cluster, repro_files }
            }
        }
    }
}
