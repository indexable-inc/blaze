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
    pub(crate) fn subcommand(self) -> &'static str {
        Kind::from_target(self).as_str()
    }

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
            Kind::Build => PassLayer::L3Codegen,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum PromotionStage {
    L1Check,
    L2Build,
    L3Test,
}

impl PromotionStage {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::L1Check => "check",
            Self::L2Build => "build",
            Self::L3Test => "test",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        [
            Self::L1Check,
            Self::L2Build,
            Self::L3Test,
        ]
        .into_iter()
        .find(|x| x.as_str() == s)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PromotionOutcome {
    PassedAll,
    CheckFail,
    BuildFail,
    TestFail,
    Timeout,
    StallHang,
    UpstreamEnvFail,
}

impl PromotionOutcome {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::PassedAll => "passed_all",
            Self::CheckFail => "check_fail",
            Self::BuildFail => "build_fail",
            Self::TestFail => "test_fail",
            Self::Timeout => "timeout",
            Self::StallHang => "stall_hang",
            Self::UpstreamEnvFail => "upstream_env_fail",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        [
            Self::PassedAll,
            Self::CheckFail,
            Self::BuildFail,
            Self::TestFail,
            Self::Timeout,
            Self::StallHang,
            Self::UpstreamEnvFail,
        ]
        .into_iter()
        .find(|x| x.as_str() == s)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum CompilerLayer {
    L0Parse,
    L1ResolveExpand,
    L2TypeckBorrow,
    L3LirOpt,
    L4JitLower,
    L5LinkRun,
    L6TestFail,
    L7StallHang,
    L8EnvSkip,
}

impl CompilerLayer {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::L0Parse => "L0:Parse",
            Self::L1ResolveExpand => "L1:ResolveExpand",
            Self::L2TypeckBorrow => "L2:TypeckBorrow",
            Self::L3LirOpt => "L3:LirOpt",
            Self::L4JitLower => "L4:JitLower",
            Self::L5LinkRun => "L5:LinkRun",
            Self::L6TestFail => "L6:TestFail",
            Self::L7StallHang => "L7:StallHang",
            Self::L8EnvSkip => "L8:EnvSkip",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        [
            Self::L0Parse,
            Self::L1ResolveExpand,
            Self::L2TypeckBorrow,
            Self::L3LirOpt,
            Self::L4JitLower,
            Self::L5LinkRun,
            Self::L6TestFail,
            Self::L7StallHang,
            Self::L8EnvSkip,
        ]
        .into_iter()
        .find(|x| x.as_str() == s)
    }
}

/// First-class outcome / bug taxonomy including performance, fuel, and RSS scaling anomalies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum FailKind {
    None,
    TestFail {
        message_template: String,
    },
    StallHang {
        last_phase: String,
        stall_ms: u64,
        wall_ms: u64,
    },
    UpstreamEnvFail {
        reason: String,
    },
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
            FailKind::TestFail { .. } => "test_fail",
            FailKind::StallHang { .. } => "stall_hang",
            FailKind::UpstreamEnvFail { .. } => "upstream_env_fail",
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
        !matches!(self, FailKind::None | FailKind::SkippedPlatform | FailKind::UpstreamEnvFail { .. })
    }

    pub(crate) fn is_direct_failure(&self) -> bool {
        self.is_failure() && !matches!(self, FailKind::BlockedBy { .. } | FailKind::FetchError { .. })
    }

    pub(crate) fn is_anomaly(&self) -> bool {
        matches!(
            self,
            FailKind::PerfAnomaly { .. } | FailKind::RssAnomaly { .. } | FailKind::Timeout { .. }
            | FailKind::StallHang { .. }
        )
    }

    pub(crate) fn slowest_phase(&self) -> Option<&str> {
        match self {
            FailKind::StallHang { last_phase, .. } => Some(last_phase.as_str()),
            FailKind::PerfAnomaly { slowest_phase, .. }
            | FailKind::RssAnomaly { slowest_phase, .. }
            | FailKind::Timeout { slowest_phase, .. } => Some(slowest_phase.as_str()),
            FailKind::None | FailKind::CompileError { .. } | FailKind::IcePanic { .. }
            | FailKind::ScopeRefusal { .. } | FailKind::FetchError { .. }
            | FailKind::TestFail { .. } | FailKind::UpstreamEnvFail { .. }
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
            FailKind::TestFail { message_template } => {
                obj.put("kind", json::text(self.tag()));
                obj.put("message_template", json::text(message_template));
            }
            FailKind::StallHang { last_phase, stall_ms, wall_ms } => {
                obj.put("kind", json::text(self.tag()));
                obj.put("last_phase", json::text(last_phase));
                obj.put("stall_ms", json::of(stall_ms));
                obj.put("wall_ms", json::of(wall_ms));
            }
            FailKind::FetchError { reason } | FailKind::UpstreamEnvFail { reason } => {
                obj.put("kind", json::text(self.tag()));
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
            "test_fail" => Ok(FailKind::TestFail {
                message_template: req_str(obj, "message_template")?,
            }),
            "stall_hang" => Ok(FailKind::StallHang {
                last_phase: req_str(obj, "last_phase")?,
                stall_ms: req_u64(obj, "stall_ms")?,
                wall_ms: req_u64(obj, "wall_ms")?,
            }),
            "upstream_env_fail" => Ok(FailKind::UpstreamEnvFail { reason: req_str(obj, "reason")? }),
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
pub(crate) fn parse_fuel_metrics(output: &str, exit_code: i32) -> (u64, bool) {
    let mut fuel_used = 0u64;
    let mut clean = super::strip_ansi(output);
    clean.make_ascii_lowercase();
    let exhausted = super::fuel_failure(&clean, exit_code);
    for lower in clean.lines().filter(|line| !super::is_non_fatal_warning_line(line)) {
        for (offset, _) in lower.match_indices("fuel") {
            let Some((prefix, tail)) = lower.split_at_checked(offset) else { continue };
            if prefix.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
                continue;
            }
            let Some(value) = ["fuel exhausted after ", "fuel exhausted ", "fuel used", "fuel=", "fuel:"]
                .into_iter().find_map(|label| tail.strip_prefix(label))
            else { continue };
            let digits: String = value
                .trim_start_matches(['=', ':', ' ', '\t'])
                .chars()
                .take_while(|c| c.is_ascii_digit() || *c == '_')
                .filter(|c| *c != '_')
                .collect();
            if let Ok(n) = digits.parse::<u64>() {
                fuel_used = fuel_used.max(n);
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

/// Display only. Compare the original counters by cross multiplication before rounding.
pub(crate) fn per_kloc(value: u64, loc: u64) -> u64 {
    let denominator = u128::from(loc.max(1));
    let scaled = u128::from(value).saturating_mul(1000).saturating_add(denominator / 2)
        / denominator;
    u64::try_from(scaled).unwrap_or(u64::MAX)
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
    if timed_out {
        return Some(FailKind::Timeout { slowest_phase: phase.to_owned(), elapsed_ms });
    }
    let lines = u128::from(loc.max(1));
    if fuel_exhausted
        || (elapsed_ms >= budgets.min_anomaly_ms
            && budgets.max_ms_per_kloc != u64::MAX
            && u128::from(elapsed_ms).saturating_mul(1000)
                > u128::from(budgets.max_ms_per_kloc).saturating_mul(lines))
    {
        return Some(FailKind::PerfAnomaly {
            slowest_phase: phase.to_owned(),
            ms_per_kloc: per_kloc(elapsed_ms, loc),
            fuel_exhausted,
        });
    }
    let kib_lines = lines.saturating_mul(1024);
    let scaled_rss = u128::from(peak_rss_kb).saturating_mul(1000);
    if peak_rss_kb / 1024 >= budgets.min_anomaly_rss_mb
        && budgets.max_rss_mb_per_kloc != u64::MAX
        && scaled_rss > u128::from(budgets.max_rss_mb_per_kloc).saturating_mul(kib_lines)
    {
        let rounded = scaled_rss.saturating_add(kib_lines / 2) / kib_lines;
        return Some(FailKind::RssAnomaly {
            slowest_phase: phase.to_owned(),
            rss_mb_per_kloc: u64::try_from(rounded).unwrap_or(u64::MAX),
            peak_rss_kb,
        });
    }
    None
}

/// Reject targets whose platform requirements are known before workspace preparation.
pub(crate) fn check_host_env_prefilter(
    crate_name: &str,
    host_os: &str,
    host_arch: &str,
) -> Option<&'static str> {
    if host_os != "windows"
        && (matches!(
            crate_name,
            "windows" | "windows-sys" | "windows-targets" | "windows-core" | "windows-bindgen"
            | "windows-implement" | "windows-interface" | "windows-result" | "windows-strings"
            | "winapi" | "winapi-util" | "winapi-i686-pc-windows-gnu" | "winapi-x86_64-pc-windows-gnu"
            | "winreg" | "schannel" | "miow" | "ntapi"
        ) || crate_name.starts_with("windows_aarch64_")
            || crate_name.starts_with("windows_i686_")
            || crate_name.starts_with("windows_x86_64_"))
    {
        return Some("requires Windows");
    }
    if host_os != "redox" && matches!(crate_name, "redox_syscall" | "redox_users" | "libredox") {
        return Some("requires Redox");
    }
    if host_os != "android" && matches!(crate_name, "android-activity" | "android_log-sys") {
        return Some("requires Android");
    }
    if host_os != "fuchsia" && matches!(crate_name, "fuchsia-zircon" | "fuchsia-cprng") {
        return Some("requires Fuchsia");
    }
    if host_os != "hermit" && crate_name == "hermit-abi" {
        return Some("requires Hermit");
    }
    if host_arch != "wasm32"
        && (matches!(
            crate_name,
            "wasm-bindgen" | "wasm-bindgen-futures" | "js-sys" | "web-sys" | "wasi" | "wasip2"
        ) || crate_name.starts_with("gloo-"))
    {
        return Some("requires WebAssembly");
    }
    if host_os != "linux"
        && matches!(
            crate_name,
            "io-uring" | "linux-raw-sys" | "inotify" | "inotify-sys" | "epoll" | "seccomp"
            | "libseccomp" | "procfs" | "caps" | "netlink-sys" | "rtnetlink" | "udev"
            | "libudev-sys" | "alsa-sys" | "x11" | "x11-dl" | "wayland-sys" | "wayland-client"
            | "wayland-backend"
        )
    {
        return Some("requires Linux host");
    }
    if host_os != "macos"
        && matches!(
            crate_name,
            "core-foundation" | "core-foundation-sys" | "core-graphics" | "security-framework"
            | "security-framework-sys" | "cocoa" | "metal" | "objc-sys"
        )
    {
        return Some("requires macOS");
    }
    None
}

/// Check lowercase diagnostic text before matching incidental environment keywords.
pub(super) fn has_compiler_error(lower: &str) -> bool {
    lower.contains("error[e")
        || lower.contains("internal compiler error")
        || lower.contains("blaze ice")
        || lower.contains("direct fast isel")
        || lower.contains("direct(unsupportedop")
        || lower.contains("scoperefusal")
        || ((lower.contains("crates/blaze-") || lower.contains("crates\\blaze-"))
            && (lower.contains("panic") || lower.contains("assertion")))
}

/// Require a named foreign platform in the macro itself. Notes and source paths
/// mentioning a different OS are insufficient evidence to suppress compiler errors.
pub(super) fn explicit_platform_error(lower: &str, host_os: &str) -> bool {
    lower.lines().any(|line| {
        let Some((_, message)) = line.split_once("compile_error!") else { return false };
        let message = message.split(')').next().unwrap_or_default();
        mentions_foreign_platform(message, host_os)
    })
}

pub(super) fn mentions_foreign_platform(message: &str, host_os: &str) -> bool {
    let mut foreign = false;
    for platform in message.split(|c: char| !c.is_ascii_alphanumeric()) {
        let os = match platform {
            "darwin" => "macos",
            "windows" | "linux" | "macos" | "android" | "fuchsia" | "hermit" | "redox"
            | "ios" | "freebsd" | "openbsd" | "netbsd" | "solaris" => platform,
            _ => continue,
        };
        if os == host_os {
            return false;
        }
        foreign = true;
    }
    foreign
}

pub(super) fn is_diagnostic_note(line: &str) -> bool {
    let message = line.strip_prefix('=').unwrap_or(line).trim_start();
    message.starts_with("note:") || message.starts_with("help:")
}

pub(crate) fn classify_upstream_env_failure(
    diagnostics: &str,
    first_error: &str,
    host_os: &str,
    ref_rustc_failed: bool,
) -> Option<String> {
    if ref_rustc_failed {
        return Some("reference rustc also rejected this crate".to_owned());
    }
    let lower = first_error.lines().next()?.trim().to_ascii_lowercase();
    let transcript = diagnostics.to_ascii_lowercase();
    if is_diagnostic_note(&lower)
        || has_compiler_error(&lower) || has_compiler_error(&transcript)
    {
        return None;
    }
    if explicit_platform_error(&lower, host_os) || super::is_platform_skip(&lower, host_os) {
        return Some("explicit diagnostic for another OS".to_owned());
    }
    let any = |patterns: &[&str]| patterns.iter().any(|s| lower.contains(*s));
    if host_os != "linux" && any(&[
        "epoll_create", "inotify_init", "io_uring_setup", "memfd_create", "signalfd", "timerfd",
        "sys/epoll.h", "linux/io_uring.h",
    ]) {
        return Some("requires Linux system calls or headers".to_owned());
    }
    let network_error = |text: &str| [
        "connection refused", "network is unreachable", "network unreachable",
        "failed to lookup address", "dns error", "dns lookup failed",
        "temporary failure in name resolution", "could not resolve host",
    ].iter().any(|marker| text.contains(*marker));
    // Stop before unrelated diagnostics or backtraces.
    let payload_network_error = || {
        let mut lines = transcript.lines().map(str::trim);
        if lower.starts_with("test result: failed") {
            // A bare failure message may not have been picked up as first_error.
            if !lines.any(|line| line.starts_with("test ") && line.ends_with("... failed")) {
                return false;
            }
        } else if !lower.starts_with("thread ")
            || !lines.any(|line| line.contains("panicked at") && lower.starts_with(line))
        {
            return false;
        }
        lines.take(3).take_while(|line| {
            !line.is_empty()
                && !is_diagnostic_note(line)
                && !["warning:", "error:", "thread ", "stack backtrace:", "test "]
                    .iter().any(|prefix| line.starts_with(*prefix))
        }).any(network_error)
    };
    if network_error(&lower) || payload_network_error() {
        return Some("requires live network access".to_owned());
    }
    let missing = any(&[
        "not found", "could not find", "no such file", "missing", "not installed", "cannot find",
        "failed to execute", "failed to run command", "could not run", "unable to find",
    ]);
    if (lower.contains("pkg-config")
        && (missing || any(&["failed", "exited with status", "error: pkg-config"])))
        || (lower.contains("failed to run custom build command")
            && lower.contains("could not find system library"))
        || (lower.contains("cmake") && missing)
        || (lower.contains("openssl") && missing && any(&["header", "openssl/", "include directory"]))
    {
        return Some("missing system library, headers or build tools".to_owned());
    }
    None
}

#[cfg(test)]
#[test]
fn network_panic_payload_stays_with_its_header() {
    let header = "thread 'client' panicked at src/lib.rs:1:1";
    let classify = |payload: &str| {
        classify_upstream_env_failure(&format!("{header}\n{payload}"), header, "linux", false)
    };
    assert!(classify("connection refused").is_some());
    assert!(classify("request failed:\n  connection refused").is_some());
    assert!(classify("assertion failed\nnote: connection refused").is_none());
    for note in ["note:", "= note:"] {
        for start in [header, "test client ... FAILED"] {
            let output = format!("{start}\n  {note} connection refused\ntest result: FAILED");
            let first = super::extract_first_error(&output);
            assert!(classify_upstream_env_failure(&output, &first, "linux", false).is_none());
        }
    }
    assert!(classify("connection refused\nerror[E0308]: mismatched types").is_none());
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
        // The watchdog starts with the command name, before any compilation.
        // A "test" phase alone says nothing about whether tests actually ran.
    }

    match fail_kind {
        FailKind::ScopeRefusal { .. } => return PassLayer::L1ExpandResolve,
        FailKind::TestFail { .. } => return PassLayer::L4TestParity,
        FailKind::UpstreamEnvFail { .. } => return PassLayer::None,
        FailKind::FetchError { .. } => return PassLayer::L0ParseZir,
        FailKind::None | FailKind::CompileError { .. } | FailKind::IcePanic { .. }
        | FailKind::StallHang { .. }
        | FailKind::SkippedPlatform | FailKind::BlockedBy { .. } | FailKind::PerfAnomaly { .. }
        | FailKind::RssAnomaly { .. } | FailKind::Timeout { .. } => {}
    }

    match classify_compiler_layer(None, kind, status, fail_kind, diagnostics, first_error) {
        CompilerLayer::L0Parse => PassLayer::L0ParseZir,
        CompilerLayer::L1ResolveExpand => PassLayer::L1ExpandResolve,
        CompilerLayer::L2TypeckBorrow => PassLayer::L2CheckTypeckBorrow,
        CompilerLayer::L3LirOpt | CompilerLayer::L4JitLower | CompilerLayer::L5LinkRun => PassLayer::L3Codegen,
        CompilerLayer::L6TestFail => PassLayer::L4TestParity,
        CompilerLayer::L7StallHang => PassLayer::target_for_kind(kind),
        CompilerLayer::L8EnvSkip => PassLayer::None,
    }
}

/// The fallback layer names the requested command. Only test output can
/// distinguish a failed test from a failed attempt to compile its harness.
pub(super) fn has_test_failure_evidence(diagnostics: &str, first_error: &str) -> bool {
    let mut lower = super::strip_ansi(&format!("{first_error}\n{diagnostics}"));
    lower.make_ascii_lowercase();
    test_summary(&lower) || test_assertion(&lower)
}

fn test_summary(lower: &str) -> bool {
    let mut failures = false;
    for line in lower.lines().map(str::trim) {
        if line.starts_with("test result: failed") {
            return true;
        }
        failures |= line == "failures:";
    }
    failures && lower.contains("panicked at")
}

fn test_assertion(lower: &str) -> bool {
    !has_compiler_error(lower)
        && !lower.contains("failed to run custom build command")
        && lower.lines().map(str::trim).any(|line| {
            line.starts_with("assertion `left == right` failed")
                || line.starts_with("assertion failed")
                || (line.starts_with("thread ") && line.contains("panicked at")
                    && line.contains(": assertion failed"))
        })
}

pub(crate) fn classify_compiler_layer(
    stage_hint: Option<PromotionStage>,
    kind: Kind,
    status: Status,
    fail_kind: &FailKind,
    diagnostics: &str,
    first_error: &str,
) -> CompilerLayer {
    if status == Status::SkippedPlatform
        || matches!(fail_kind, FailKind::SkippedPlatform | FailKind::UpstreamEnvFail { .. })
    {
        return CompilerLayer::L8EnvSkip;
    }
    if matches!(fail_kind, FailKind::StallHang { .. } | FailKind::Timeout { .. })
        || (status == Status::Timeout && !matches!(fail_kind, FailKind::PerfAnomaly { .. }))
    {
        return CompilerLayer::L7StallHang;
    }
    let phase = fail_kind.slowest_phase().unwrap_or_default();
    let panic_site = if let FailKind::IcePanic { panic_site, .. } = fail_kind {
        panic_site.as_str()
    } else {
        ""
    };
    let mut lower = super::strip_ansi(&format!("{first_error}\n{diagnostics}\n{phase}\n{panic_site}"));
    lower.make_ascii_lowercase();
    let any = |patterns: &[&str]| patterns.iter().any(|s| lower.contains(*s));
    let word = |pattern: &str| lower.split(|c: char| !c.is_ascii_alphanumeric()).any(|s| s == pattern);
    let testing = stage_hint.map_or(kind == Kind::Test, |s| s == PromotionStage::L3Test);
    // A harness summary proves the test ran, even if its name mentions a backend.
    if testing && (matches!(fail_kind, FailKind::TestFail { .. }) || test_summary(&lower)) {
        return CompilerLayer::L6TestFail;
    }
    // A diagnostic code outranks backend names in paths, identifiers and notes.
    if lower.contains("error[e04") {
        return CompilerLayer::L1ResolveExpand;
    }
    if any(&["error[e02", "error[e03", "error[e05"]) {
        return CompilerLayer::L2TypeckBorrow;
    }
    // Bare assertions can also come from a compiler backend.
    if any(&[
        "unsupportedop", "direct fast isel does not support", "blaze-jit", "jit_lower",
        "unsupported lir op", "jit trap",
        "cranelift", "blaze-emit",
    ]) || word("isel") || phase == "jit" {
        return CompilerLayer::L4JitLower;
    }
    if any(&[
        "blaze-link", "undefined symbol", "undefined reference", "relocation",
        "linker", "linking with", "ld.lld", "dyld:", "failed to load object", "failed to load symbol",
    ]) || lower.lines().any(|line| {
        line.contains("failed to load")
            && ["dyld", "ld.so", "dlopen", "shared library", "dylib"]
                .iter().any(|marker| line.contains(marker))
    }) || lower.split_whitespace().any(|w| w.starts_with("ld:") || w.contains("/ld:"))
        || word("lld") || phase == "link"
    {
        return CompilerLayer::L5LinkRun;
    }
    if testing && test_assertion(&lower) {
        return CompilerLayer::L6TestFail;
    }
    if any(&[
        "blaze-zir", "blaze-parse", "unexpected token", "unclosed delimiter", "mismatched closing delimiter",
        "unexpected closing delimiter", "syntax error", "parse error", "failed to parse",
    ]) || (lower.contains("expected ") && lower.contains("found `") && !lower.contains("mismatched types"))
        || matches!(phase, "parse" | "lex" | "zir")
    {
        return CompilerLayer::L0Parse;
    }
    if matches!(fail_kind, FailKind::ScopeRefusal { .. }) || any(&[
        "failed to resolve", "cannot find macro", "unresolved import", "blaze-expand",
        "blaze-scope", "blaze-resolve", "proc-macro", "proc macro", "macro expansion",
    ]) || matches!(phase, "expand" | "resolve" | "scope") {
        return CompilerLayer::L1ResolveExpand;
    }
    if any(&["blaze-lir", "codegen", "lir_opt", "optimization pass"]) || word("lir") || word("lto") {
        return CompilerLayer::L3LirOpt;
    }
    if has_compiler_error(&lower)
        || any(&["typeck", "blaze-ty", "borrow", "mismatched types", "type mismatch"])
    {
        return CompilerLayer::L2TypeckBorrow;
    }
    match stage_hint {
        Some(PromotionStage::L1Check) => CompilerLayer::L2TypeckBorrow,
        Some(PromotionStage::L2Build) => CompilerLayer::L3LirOpt,
        Some(PromotionStage::L3Test) => CompilerLayer::L6TestFail,
        None => match kind {
            Kind::Check => CompilerLayer::L2TypeckBorrow,
            Kind::Build => CompilerLayer::L3LirOpt,
            Kind::Test => CompilerLayer::L6TestFail,
        },
    }
}

#[cfg(test)]
#[test]
fn diagnostic_codes_outrank_backend_names() {
    let failure = FailKind::CompileError { code: None, message_template: String::new() };
    for (code, layer) in [
        ("E0456", CompilerLayer::L1ResolveExpand),
        ("E0277", CompilerLayer::L2TypeckBorrow),
        ("E0308", CompilerLayer::L2TypeckBorrow),
        ("E0502", CompilerLayer::L2TypeckBorrow),
    ] {
        let error = format!("error[{code}]: invalid `linker` in blaze-jit");
        assert_eq!(
            classify_compiler_layer(None, Kind::Build, Status::CompileErr, &failure, &error, ""),
            layer,
        );
    }
}

pub(crate) fn suspected_compiler_crate(
    layer: CompilerLayer,
    diagnostics: &str,
    first_error: &str,
) -> String {
    for text in [first_error, diagnostics] {
        if let Some((_, rest)) = text
            .split_once("crates/blaze-")
            .or_else(|| text.split_once("crates\\blaze-"))
        {
            let name = rest
                .split(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '-' | '_'))
                .next()
                .unwrap_or_default();
            if !name.is_empty() {
                return format!("blaze-{name}");
            }
        }
    }
    match layer {
        CompilerLayer::L0Parse => "blaze-zir",
        CompilerLayer::L1ResolveExpand => "blaze-expand",
        CompilerLayer::L2TypeckBorrow => "blaze-typeck",
        CompilerLayer::L3LirOpt => "blaze-lir",
        CompilerLayer::L4JitLower => "blaze-jit",
        CompilerLayer::L5LinkRun => "blaze-link",
        CompilerLayer::L6TestFail => "blaze-runtime",
        CompilerLayer::L7StallHang => "blaze-scheduler",
        CompilerLayer::L8EnvSkip => "env",
    }.to_owned()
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
    pub(crate) blaze_binary_digest: String,
    pub(crate) source_rev: Option<String>,
    pub(crate) execution_profile: String,
    pub(crate) compiler_layer: CompilerLayer,
    pub(crate) suspected_compiler_crate: String,
    pub(crate) promotion_outcome: Option<PromotionOutcome>,
    pub(crate) root_failing_crate: Option<String>,
    pub(crate) check_passed: bool,
    pub(crate) build_passed: bool,
    pub(crate) test_passed: bool,
    pub(crate) loc: u64,
    pub(crate) elapsed_ms: u64,
    pub(crate) peak_rss_kb: u64,
    pub(crate) fuel_used: u64,
    pub(crate) fuel_exhausted: bool,
    pub(crate) slowest_phase: Option<String>,
    pub(crate) first_error: String,
    pub(crate) signature: String,
}

/// The failed command is independent of where the diagnostic originated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StageEvidence {
    pub(crate) pass_layer: PassLayer,
    pub(crate) first_fail_layer: Option<PassLayer>,
    pub(crate) check_passed: bool,
    pub(crate) build_passed: bool,
    pub(crate) test_passed: bool,
}

impl StageEvidence {
    pub(crate) fn write(self, obj: &mut Map) {
        obj.put("pass_layer", json::text(self.pass_layer.as_str()));
        obj.put(
            "first_fail_layer",
            match self.first_fail_layer {
                Some(layer) => json::text(layer.as_str()),
                None => Value::Null,
            },
        );
        obj.put("check_passed", json::of(&self.check_passed));
        obj.put("build_passed", json::of(&self.build_passed));
        obj.put("test_passed", json::of(&self.test_passed));
    }

    pub(crate) fn read(obj: &Map) -> Result<Self, String> {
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
        let passed = |key: &str, layer: PassLayer| match obj.get(key) {
            None => Ok(pass_layer >= layer),
            Some(_) => req_bool(obj, key),
        };
        Ok(Self {
            pass_layer,
            first_fail_layer,
            check_passed: passed("check_passed", PassLayer::L2CheckTypeckBorrow)?,
            build_passed: passed("build_passed", PassLayer::L3Codegen)?,
            test_passed: passed("test_passed", PassLayer::L4TestParity)?,
        })
    }
}

impl LedgerEntry {
    pub(crate) fn stages(&self) -> StageEvidence {
        StageEvidence {
            pass_layer: self.pass_layer,
            first_fail_layer: self.first_fail_layer,
            check_passed: self.check_passed,
            build_passed: self.build_passed,
            test_passed: self.test_passed,
        }
    }

    pub(crate) fn id(&self) -> String {
        crate_id(&self.crate_name, &self.crate_version)
    }

    pub(crate) fn passed_target(&self, target: PassLayer) -> bool {
        self.pass_layer >= target
            && self.fail_kind == FailKind::None
            && self.blocked_by.is_none()
    }

    pub(crate) fn reusable_pass(&self, digest: &str, profile: &str, target: PassLayer) -> bool {
        !digest.is_empty() && !profile.is_empty()
            && self.blaze_binary_digest == digest
            && self.execution_profile == profile
            && self.passed_target(target)
    }

    /// A failed unit test or resource budget still leaves a usable library.
    pub(crate) fn dep_build_ok(&self, target: PassLayer) -> bool {
        self.check_passed && (target <= PassLayer::L2CheckTypeckBorrow || self.build_passed)
    }

    pub(crate) fn to_json_value(&self) -> Value {
        let mut obj = json::map();
        obj.put("crate_name", json::text(&self.crate_name));
        obj.put("crate_version", json::text(&self.crate_version));
        self.stages().write(&mut obj);
        obj.put("fail_kind", self.fail_kind.to_json_value());
        obj.put("cluster_id", json::of(&self.cluster_id));
        obj.put("blocked_by", json::of(&self.blocked_by));
        obj.put("repro_path", json::of(&self.repro_path));
        obj.put("compiler_build_id", json::text(&self.compiler_build_id));
        obj.put("blaze_binary_digest", json::text(&self.blaze_binary_digest));
        obj.put("source_rev", json::of(&self.source_rev));
        obj.put("execution_profile", json::text(&self.execution_profile));
        obj.put("compiler_layer", json::text(self.compiler_layer.as_str()));
        obj.put("suspected_compiler_crate", json::text(&self.suspected_compiler_crate));
        obj.put(
            "promotion_outcome",
            self.promotion_outcome.map_or(Value::Null, |o| json::text(o.as_str())),
        );
        obj.put("root_failing_crate", json::of(&self.root_failing_crate));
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
        Self::from_json_value(&val)
    }

    pub(crate) fn from_json_value(val: &Value) -> Result<Self, String> {
        let obj = val.as_map().ok_or_else(|| "ledger row must be a JSON object".to_owned())?;
        let StageEvidence {
            pass_layer, first_fail_layer, check_passed, build_passed, test_passed,
        } = StageEvidence::read(obj)?;
        let fail_kind_val = obj
            .get("fail_kind")
            .ok_or_else(|| "missing required field `fail_kind`".to_owned())?;
        let fail_kind = FailKind::from_json_value(fail_kind_val)?;
        let first_error = req_str(obj, "first_error")?;
        let signature = req_str(obj, "signature")?;
        let compiler_layer = match opt_str(obj, "compiler_layer")? {
            Some(raw) => CompilerLayer::parse(&raw)
                .ok_or_else(|| format!("unknown compiler_layer {raw:?}"))?,
            None => {
                let stage = match first_fail_layer.unwrap_or(pass_layer) {
                    PassLayer::L4TestParity => PromotionStage::L3Test,
                    PassLayer::L3Codegen => PromotionStage::L2Build,
                    PassLayer::None | PassLayer::L0ParseZir | PassLayer::L1ExpandResolve
                    | PassLayer::L2CheckTypeckBorrow => PromotionStage::L1Check,
                };
                let kind = Kind::from_target(first_fail_layer.unwrap_or(pass_layer));
                let status = if fail_kind == FailKind::None { Status::Ok } else { Status::CompileErr };
                let inferred = classify_compiler_layer(
                    Some(stage), kind, status, &fail_kind, &signature, &first_error,
                );
                // Legacy rows may only have a pass-layer boundary, without a diagnostic.
                if inferred == CompilerLayer::L2TypeckBorrow {
                    match first_fail_layer {
                        Some(PassLayer::L0ParseZir) => CompilerLayer::L0Parse,
                        Some(PassLayer::L1ExpandResolve) => CompilerLayer::L1ResolveExpand,
                        None | Some(PassLayer::None | PassLayer::L2CheckTypeckBorrow
                            | PassLayer::L3Codegen | PassLayer::L4TestParity) => inferred,
                    }
                } else {
                    inferred
                }
            }
        };
        let suspect = opt_str(obj, "suspected_compiler_crate")?
            .unwrap_or_else(|| suspected_compiler_crate(compiler_layer, &signature, &first_error));
        let promotion_outcome = opt_str(obj, "promotion_outcome")?
            .map(|raw| PromotionOutcome::parse(&raw)
                .ok_or_else(|| format!("unknown promotion_outcome {raw:?}")))
            .transpose()?;
        Ok(LedgerEntry {
            blaze_binary_digest: opt_str(obj, "blaze_binary_digest")?.unwrap_or_default(),
            source_rev: opt_str(obj, "source_rev")?,
            execution_profile: opt_str(obj, "execution_profile")?.unwrap_or_default(),
            compiler_layer,
            suspected_compiler_crate: suspect,
            promotion_outcome,
            root_failing_crate: opt_str(obj, "root_failing_crate")?,
            check_passed,
            build_passed,
            test_passed,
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
            first_error,
            signature,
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
        Self::parse_jsonl(path, &text).map(|entries| Self { entries })
    }

    pub(crate) fn parse_jsonl(
        path: &Path,
        text: &str,
    ) -> Result<BTreeMap<String, LedgerEntry>, String> {
        let mut entries = BTreeMap::new();
        for (idx, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let entry = LedgerEntry::from_json_line(line)
                .map_err(|e| format!("{}:{}: {e}", path.display(), idx.saturating_add(1)))?;
            entries.insert(entry.id(), entry);
        }
        Ok(entries)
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
        super::atomic::write_with(path, |file| {
            for entry in self.entries.values() {
                writeln!(file, "{}", entry.to_json_line())?;
            }
            Ok(())
        })
        .map_err(|e| format!("publish ledger {}: {e}", path.display()))
    }

    /// Computes which crates to run vs skip for the requested iteration mode.
    pub(crate) fn plan_iteration(
        &self,
        crate_ids: &[String],
        mode: &IterationMode,
        digest: &str,
        profiles: &BTreeMap<String, String>,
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
                    if self.entries.get(id).is_some_and(|e| {
                        profiles.get(id).is_some_and(|profile| e.reusable_pass(digest, profile, target_layer))
                    }) {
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
                let mut repro_files = BTreeSet::new();

                if let Some(dir) = repro_dir {
                    let single_file = dir.join(format!("{target_cluster}.rs"));
                    let multi_dir = dir.join(target_cluster);
                    if !single_file.is_symlink() && single_file.is_file() {
                        repro_files.insert(single_file);
                    } else if !multi_dir.is_symlink() && multi_dir.is_dir() && multi_dir.join("Cargo.toml").is_file() {
                        repro_files.insert(multi_dir);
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
                            if repro_dir.is_some_and(|dir| p.parent() == Some(dir))
                                && !p.is_symlink()
                                && (p.is_file() || p.join("Cargo.toml").is_file())
                            {
                                repro_files.insert(p);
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
                    } else if self.entries.get(id).is_some_and(|e| {
                        profiles.get(id).is_some_and(|profile| e.reusable_pass(digest, profile, target_layer))
                    }) {
                        // Prerequisites only. Cluster reporting counts just the selected `to_run`.
                        skipped_passing.push(id.clone());
                    } else {
                        skipped_out_of_cluster.push(id.clone());
                    }
                }
                let repro_files = repro_files.into_iter().collect();
                IterationPlan { to_run, skipped_passing, skipped_out_of_cluster, repro_files }
            }
        }
    }
}
