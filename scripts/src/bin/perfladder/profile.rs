//! `.blaze/profile.txt` parser, `tools/orc/kpis.tab` ledger writer, and `blaze-tab` formatters.
//!
//! Zero `unsafe`, zero panics. Only
//! [`record_kpis_to_file`] performs atomic file I/O.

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
use super::stats::{AbReport, AmdahlReport, ScalingReport, SelftestCase, finite_or, u64_to_f64};

pub(super) const DEFAULT_KPIS_REL: &str = "tools/orc/kpis.tab";

#[derive(Clone, Debug, PartialEq)]
pub(super) struct PhaseShare {
    pub(super) name: String,
    pub(super) wall_ms: f64,
    pub(super) share_pct: f64,
}

impl PhaseShare {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("name", json::text(&self.name)),
            ("wall_ms", json::of(&finite_or(self.wall_ms, 0.0))),
            ("share_pct", json::of(&finite_or(self.share_pct, 0.0))),
        ])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ProfileSummary {
    pub(super) wall_ms: f64,
    pub(super) cpu_ms: f64,
    pub(super) avg_cores: f64,
    pub(super) rss_mb: f64,
    pub(super) bodies_max_single_ms: f64,
    pub(super) bodies_lpt_tail_ratio: f64,
    pub(super) fsyncs: u64,
    pub(super) inlines: u64,
    pub(super) phase_shares: Vec<PhaseShare>,
    pub(super) alerts: Vec<String>,
}

impl ProfileSummary {
    pub(super) fn top_phase_label(&self) -> String {
        match self.phase_shares.first() {
            Some(top) => format!("{}({:.0}%)", top.name, top.share_pct),
            None => "-".to_owned(),
        }
    }

    pub(super) fn alert_summary(&self) -> String {
        if self.alerts.is_empty() { "ok".to_owned() } else { self.alerts.join(" | ") }
    }

    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("wall_ms", json::of(&finite_or(self.wall_ms, 0.0))),
            ("cpu_ms", json::of(&finite_or(self.cpu_ms, 0.0))),
            ("avg_cores", json::of(&finite_or(self.avg_cores, 0.0))),
            ("rss_mb", json::of(&finite_or(self.rss_mb, 0.0))),
            ("bodies_max_single_ms", json::of(&finite_or(self.bodies_max_single_ms, 0.0))),
            ("bodies_lpt_tail_ratio", json::of(&finite_or(self.bodies_lpt_tail_ratio, 0.0))),
            ("fsyncs", json::of(&self.fsyncs)),
            ("inlines", json::of(&self.inlines)),
            ("phase_shares", json::list(self.phase_shares.iter().map(PhaseShare::snapshot))),
            ("alerts", json::list(self.alerts.iter().map(|a| json::text(a)))),
        ])
    }
}

/// Parses Blaze's profile output together with kernel `wait4` process accounting.
pub(super) fn parse_profile_summary(
    profile_text: &str,
    measured_wall_ms: f64,
    measured_cpu_ms: f64,
    measured_rss_bytes: u64,
    logical_cores: u32,
) -> ProfileSummary {
    let mut phases: BTreeMap<String, f64> = BTreeMap::new();
    let mut rss_mb = u64_to_f64(measured_rss_bytes) / (1024.0 * 1024.0);
    let mut bodies_max_single_ms = 0.0_f64;
    let mut bodies_lpt_tail_ratio = 0.0_f64;
    let mut fsyncs = 0_u64;
    let mut inlines = 0_u64;
    let mut parsed_avg_cores: Option<f64> = None;

    for raw_line in profile_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }

        // Main `phases` line with nanosecond segments separated by `·`.
        if let Some(rest) = line.strip_prefix("phases ") {
            let body = rest.split('(').next().unwrap_or(rest);
            for seg in body.split('·') {
                let s = seg.trim();
                if s.is_empty()
                    || s.starts_with("process start")
                    || s.starts_with("runtime start")
                    || s.starts_with("in main")
                {
                    continue;
                }
                let Some((name, ns)) = s.rsplit_once(' ') else { continue };
                let Ok(ns) = ns.trim().parse::<u64>() else { continue };
                let name = name.trim().replace(' ', "_");
                if ns > 0 && !name.is_empty() {
                    let ms = u64_to_f64(ns) / 1_000_000.0;
                    let slot = phases.entry(name).or_insert(0.0);
                    *slot = slot.max(ms);
                }
            }
        }

        // Sub-phase millisecond breakdowns (`build phases`, `lto phases`, `link phases`, `run phases`).
        if line.starts_with("build phases")
            || line.starts_with("lto phases")
            || line.starts_with("link phases")
            || line.starts_with("run phases")
        {
            for token in line.split_whitespace() {
                let clean = token.trim_matches(|c: char| matches!(c, '(' | ')' | ','));
                let Some((k, v)) = clean.split_once('=') else { continue };
                let (name, raw) = if let Some(raw) = v.strip_suffix("ms") {
                    (k, raw)
                } else if let Some(base) = k.strip_suffix("_ms") {
                    (base, v)
                } else {
                    continue;
                };
                let Ok(ms) = raw.parse::<f64>() else { continue };
                if ms.is_finite() && ms > 0.0 && !name.is_empty() {
                    let slot = phases.entry(name.to_owned()).or_insert(0.0);
                    *slot = slot.max(ms);
                }
            }
        }

        // LPT tail summary emitted by `engine_bodies`:
        // `bodies: lpt tail: bodies_max_single_ms=12.3 bodies_lpt_tail_ratio=0.45 (wall_over_ideal=...)`
        if let Some(v) = parse_kv_f64(line, "bodies_max_single_ms") {
            bodies_max_single_ms = bodies_max_single_ms.max(v);
        }
        if let Some(v) = parse_kv_f64(line, "bodies_lpt_tail_ratio") {
            bodies_lpt_tail_ratio = bodies_lpt_tail_ratio.max(v);
        }
        if let Some(v) = parse_kv_f64(line, "avg_cores") {
            parsed_avg_cores = Some(v);
        }
        if let Some(v) = parse_kv_u64(line, "fsyncs").or_else(|| parse_kv_u64(line, "fsync")) {
            fsyncs = fsyncs.max(v);
        }
        if let Some(v) = parse_kv_u64(line, "inlines").or_else(|| parse_kv_u64(line, "inline_count")) {
            inlines = inlines.max(v);
        }
        if let Some(mb) = line.split_once("most resident ")
            .and_then(|(_, after)| parse_size_to_mb(after))
        {
            rss_mb = rss_mb.max(mb);
        }
    }

    let phase_sum = phases.values().fold(0.0_f64, |sum, &ms| (sum + ms).min(f64::MAX));
    let wall_ms = if measured_wall_ms.is_finite() && measured_wall_ms > 0.0 {
        measured_wall_ms
    } else {
        phase_sum
    };
    let cpu_ms = finite_or(measured_cpu_ms, 0.0).max(0.0);
    let cores_cap = f64::from(logical_cores.max(1));
    let avg_cores = if let Some(v) = parsed_avg_cores.filter(|&v| v >= 0.0) {
        v.min(cores_cap)
    } else if wall_ms > 1e-6 && cpu_ms > 0.0 {
        (cpu_ms / wall_ms).clamp(0.0, cores_cap)
    } else {
        0.0
    };

    let denom = if wall_ms > 1e-6 { wall_ms } else { phase_sum.max(1e-6) };
    let mut phase_shares: Vec<PhaseShare> = phases
        .into_iter()
        .map(|(name, ms)| PhaseShare {
            name,
            wall_ms: ms,
            share_pct: (ms.min(denom) / denom) * 100.0,
        })
        .collect();
    phase_shares.sort_by(|a, b| b.wall_ms.total_cmp(&a.wall_ms).then_with(|| a.name.cmp(&b.name)));

    let mut alerts = Vec::new();
    if wall_ms >= 5.0 {
        for p in phase_shares.iter().take(3) {
            if p.share_pct > 50.0 {
                alerts.push(format!("🚨 >50% PHASE: {} ({:.1}%)", p.name, p.share_pct));
            }
        }
    }
    if bodies_lpt_tail_ratio > 0.50 {
        alerts.push(format!(
            "🚨 >50% LPT TAIL: {:.1}ms (ratio {:.2})",
            bodies_max_single_ms, bodies_lpt_tail_ratio
        ));
    }
    if wall_ms >= 200.0 && logical_cores >= 4 && avg_cores > 0.0 && avg_cores < 1.5 {
        alerts.push(format!("🚨 LOW PARALLELISM: avg_cores={avg_cores:.2}/{logical_cores}"));
    }

    ProfileSummary {
        wall_ms,
        cpu_ms,
        avg_cores,
        rss_mb,
        bodies_max_single_ms,
        bodies_lpt_tail_ratio,
        fsyncs,
        inlines,
        phase_shares,
        alerts,
    }
}

fn parse_kv_f64(line: &str, key: &str) -> Option<f64> {
    for token in line.split_whitespace() {
        let clean = token.trim_matches(|c: char| matches!(c, '(' | ')' | ',' | ';'));
        let Some((k, v)) = clean.split_once('=') else { continue };
        if k == key {
            if let Ok(parsed) = v.trim_end_matches("ms").parse::<f64>() {
                if parsed.is_finite() {
                    return Some(parsed);
                }
            }
        }
    }
    None
}

fn parse_kv_u64(line: &str, key: &str) -> Option<u64> {
    for token in line.split_whitespace() {
        let clean = token.trim_matches(|c: char| matches!(c, '(' | ')' | ',' | ';'));
        let Some((k, v)) = clean.split_once('=') else { continue };
        if k == key {
            if let Ok(parsed) = v.parse::<u64>() {
                return Some(parsed);
            }
        }
    }
    None
}

fn parse_size_to_mb(raw: &str) -> Option<f64> {
    let mut parts = raw.split_whitespace();
    let num: f64 = parts.next()?.parse().ok()?;
    if !num.is_finite() || num < 0.0 {
        return None;
    }
    let unit = parts.next().unwrap_or("B").trim_end_matches(|c: char| !c.is_ascii_alphabetic());
    let mb = match unit {
        "GiB" | "GB" => num * 1024.0,
        "MiB" | "MB" => num,
        "KiB" | "KB" => num / 1024.0,
        "B" => num / (1024.0 * 1024.0),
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

impl RungResult {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("rung", json::text(&self.rung)),
            ("label", json::text(&self.label)),
            ("kind", json::text(&self.kind)),
            ("profile", self.profile.snapshot()),
        ])
    }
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

fn validate_kpi_rows(rows: &str) -> Result<(), String> {
    let space = |ch: char| matches!(ch, ' ' | '\t' | '\n' | '\r');
    let mut body = rows.trim_start_matches(space);
    let mut row = 0_usize;
    while !body.is_empty() {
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
            let field = start.get(..start.len().saturating_sub(body.len()))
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
        let rest = body.trim_start_matches(space).strip_prefix(']').ok_or("expected end of KPI row")?;
        body = rest.trim_start_matches(space);
        if !body.is_empty() && rest.len() == body.len() {
            return Err("missing KPI row separator".to_owned());
        }
    }
    Ok(())
}

pub(super) fn append_kpi_tab_text(existing: &str, rows: &[KpiRow]) -> Result<String, String> {
    if rows.is_empty() {
        return Ok(existing.to_owned());
    }
    let mut formatted = String::new();
    for r in rows {
        if ![r.cold_ms, r.warm_ms, r.inc_ms, r.rss_mb, r.parallelism, r.brier_score]
            .iter().all(|x| x.is_finite())
            || [r.binary_bytes, r.fsyncs, r.inlines, r.ts_epoch_s]
                .iter().any(|&x| i64::try_from(x).is_err())
        {
            return Err(format!("invalid KPI measurement for {}", r.crate_name));
        }
        write!(
            formatted,
            "\n  [{} {} {:.2} {:.2} {:.2} {:.2} {} {} {} {:.2} {:.4} {} {} {} {} {}]",
            tab_atom(&r.revision_id),
            tab_atom(&r.crate_name),
            r.cold_ms,
            r.warm_ms,
            r.inc_ms,
            r.rss_mb,
            r.binary_bytes,
            r.fsyncs,
            r.inlines,
            r.parallelism,
            r.brier_score,
            r.cores,
            r.cpu_load_milli,
            tab_atom(&r.warm_vs_cold),
            tab_atom(&r.thermal),
            r.ts_epoch_s,
        )
        .map_err(|err| format!("format KPI row for {}: {err}", r.crate_name))?;
    }

    let space = |ch: char| matches!(ch, ' ' | '\t' | '\n' | '\r');
    let trimmed = existing.trim_end_matches(space);
    let mut out = if trimmed.is_empty() {
        format!("# Committed repo KPI baseline ledger (`tools/orc/kpis.tab`).\n{KPI_HEADER}")
    } else {
        let prefix = trimmed.strip_suffix(']').ok_or("missing closing KPI table bracket")?;
        let mut table = prefix.trim_start_matches(space);
        while table.starts_with('#') {
            table = table.split_once('\n').ok_or("missing KPI header")?.1.trim_start_matches(space);
        }
        let body = table.strip_prefix(KPI_HEADER).ok_or("unexpected KPI column schema")?;
        validate_kpi_rows(body)?;
        prefix.trim_end_matches(space).to_owned()
    };
    validate_kpi_rows(&formatted)?;
    if out.len().saturating_add(formatted.len()).saturating_add(2) > MAX_KPI_BYTES {
        return Err(format!("KPI table exceeds {MAX_KPI_BYTES} bytes"));
    }
    out.push_str(&formatted);
    out.push_str("]\n");
    Ok(out)
}

pub(super) fn record_kpis_to_file(path: &Path, rows: &[KpiRow]) -> Result<(), String> {
    if rows.is_empty() {
        return Ok(());
    }
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|err| format!("create {}: {err}", parent.display()))?;
    let _guard = super::lock::directory(parent)
        .map_err(|err| format!("lock {}: {err}", parent.display()))?;
    let existing = match fs::symlink_metadata(path) {
        Ok(meta) => {
            let max_bytes = MAX_KPI_BYTES.widen_to::<u64>();
            if !meta.is_file() || meta.len() > max_bytes {
                return Err(format!("{}: expected a regular KPI file of at most {MAX_KPI_BYTES} bytes", path.display()));
            }
            #[cfg(unix)]
            let file = super::lock::open_read(path);
            #[cfg(not(unix))]
            let file = fs::File::open(path);
            let file = file.map_err(|err| format!("open {}: {err}", path.display()))?;
            let opened = file.metadata()
                .map_err(|err| format!("inspect opened {}: {err}", path.display()))?;
            if !opened.is_file() || opened.len() != meta.len() {
                return Err(format!("{}: KPI file type or size changed during open", path.display()));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                if (opened.dev(), opened.ino()) != (meta.dev(), meta.ino()) {
                    return Err(format!("{}: KPI file replaced during open", path.display()));
                }
            }
            let mut text = String::new();
            file.take(max_bytes + 1).read_to_string(&mut text)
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
    super::atomic::write(path, next.as_bytes()).map_err(|err| format!("write {}: {err}", path.display()))
}

// ---------------------------------------------------------------------------
// `blaze-tab` Formatters
// ---------------------------------------------------------------------------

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
    if is_valid_bare_tab_ident(raw) {
        raw.to_owned()
    } else {
        tab_quoted(raw)
    }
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
            c if c < ' ' => check_format(write!(out, "\\u{:04x}", u32::from(c))),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

pub(super) fn format_ladder_tab(total_wall_ms: f64, rungs: &[RungResult]) -> String {
    let alert_count: usize = rungs.iter().map(|r| r.profile.alerts.len()).sum();
    let mut out = format!(
        "{{rungs: {} total_wall_ms: {:.1} alerts: {}}}\n\
         ladder: [[rung label kind wall_ms avg_cores rss_mb max_single_ms lpt_tail fsyncs top_phase alert];",
        rungs.len(),
        finite_or(total_wall_ms, 0.0),
        alert_count,
    );
    for r in rungs {
        let p = &r.profile;
        check_format(write!(
            out,
            "\n  [{} {} {} {:.1} {:.2} {:.1} {:.1} {:.2} {} {} {}]",
            tab_atom(&r.rung),
            tab_atom(&r.label),
            tab_atom(&r.kind),
            finite_or(p.wall_ms, 0.0),
            finite_or(p.avg_cores, 0.0),
            finite_or(p.rss_mb, 0.0),
            finite_or(p.bodies_max_single_ms, 0.0),
            finite_or(p.bodies_lpt_tail_ratio, 0.0),
            p.fsyncs,
            tab_atom(&p.top_phase_label()),
            tab_quoted(&p.alert_summary()),
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn format_scaling_tab(
    stressor: &str,
    measurements: &[(usize, ProfileSummary)],
    report: &ScalingReport,
) -> String {
    let alert = report.alert_text();
    let mut out = format!(
        "{{stressor: {} alpha: {:.3} ci95: [{:.3} {:.3}] best_class: {} r2: {:.4} aicc: {:.2} bic: {:.2} extrap_100k_ms: {:.1} outliers: {} alert: {}}}\n",
        tab_atom(stressor),
        finite_or(report.alpha_theil_sen, 0.0),
        finite_or(report.alpha_ci_low, 0.0),
        finite_or(report.alpha_ci_high, 0.0),
        tab_quoted(report.best_class.label()),
        finite_or(report.best_r_squared, 0.0),
        finite_or(report.best_aicc, 0.0),
        finite_or(report.best_bic, 0.0),
        finite_or(report.extrapolated_100k_ms, 0.0),
        report.outlier_count,
        tab_quoted(alert),
    );
    if let Some(warn) = &report.residual_warning {
        out.push_str("warning: ");
        out.push_str(&tab_quoted(warn));
        out.push('\n');
    }
    out.push_str("samples: [[n wall_ms avg_cores rss_mb max_single_ms lpt_tail top_phase];");
    for (n, prof) in measurements {
        check_format(write!(
            out,
            "\n  [{} {:.1} {:.2} {:.1} {:.1} {:.2} {}]",
            n,
            finite_or(prof.wall_ms, 0.0),
            finite_or(prof.avg_cores, 0.0),
            finite_or(prof.rss_mb, 0.0),
            finite_or(prof.bodies_max_single_ms, 0.0),
            finite_or(prof.bodies_lpt_tail_ratio, 0.0),
            tab_atom(&prof.top_phase_label()),
        ));
    }
    out.push_str("]\n");
    out.push_str("models: [[class k r2 aicc bic extrap_100k_ms];");
    for m in &report.candidates {
        check_format(write!(
            out,
            "\n  [{} {} {:.4} {:.2} {:.2} {:.1}]",
            tab_quoted(m.class.label()),
            m.k_params,
            finite_or(m.r_squared, 0.0),
            finite_or(m.aicc, 0.0),
            finite_or(m.bic, 0.0),
            finite_or(m.predict(100_000.0), 0.0),
        ));
    }
    out.push_str("]\n");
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
        .map_or_else(|| "inf".to_owned(), |c| format!("{c:.2}x"));
    let alert = report.alert_text();
    let mut out = format!(
        "{{stressor: {} size: {} serial_fraction: {:.4} amdahl_ceiling: {} eff_par: {:.2}x eff_pct: {:.1} serial_wall_share_pct: {:.1} r2: {:.4} alert: {}}}\n",
        tab_atom(stressor),
        size,
        finite_or(report.serial_fraction, 0.0),
        tab_atom(&ceiling),
        finite_or(report.effective_parallelism, 1.0),
        finite_or(report.parallel_efficiency * 100.0, 0.0),
        finite_or(report.serial_wall_share_at_max * 100.0, 0.0),
        finite_or(report.r_squared, 0.0),
        tab_quoted(alert),
    );
    out.push_str("cores: [[workers wall_ms speedup avg_cores rss_mb top_phase];");
    let t1_obs = measurements
        .iter()
        .find(|(c, _)| *c == 1)
        .map_or(report.t1_ms, |(_, p)| p.wall_ms)
        .max(1e-6);
    for (workers, prof) in measurements {
        let speedup = t1_obs / prof.wall_ms.max(1e-6);
        check_format(write!(
            out,
            "\n  [{} {:.1} {:.2} {:.2} {:.1} {}]",
            workers,
            finite_or(prof.wall_ms, 0.0),
            finite_or(speedup, 1.0),
            finite_or(prof.avg_cores, 0.0),
            finite_or(prof.rss_mb, 0.0),
            tab_atom(&prof.top_phase_label()),
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn format_ab_tab(
    stressor: &str,
    size: usize,
    baseline_label: &str,
    candidate_label: &str,
    report: &AbReport,
) -> String {
    let mut out = format!(
        "{{stressor: {} size: {} pairs: {} speedup_hl: {:.4}x ci95: [{:.4} {:.4}] mw_p: {:.4} wilcoxon_p: {:.4} bf10: {:.2} decision: {}}}\n",
        tab_atom(stressor),
        size,
        report.pairs,
        finite_or(report.speedup_hl, 1.0),
        finite_or(report.speedup_ci_low, 1.0),
        finite_or(report.speedup_ci_high, 1.0),
        finite_or(report.mann_whitney_p, 1.0),
        finite_or(report.wilcoxon_p, 1.0),
        finite_or(report.bf10, 1.0),
        tab_atom(report.decision.as_str()),
    );
    out.push_str("arms: [[arm label n min_ms p50_ms p95_ms p99_ms mad_ms outlier_pct bimodal];");
    for (arm, label, s) in [
        ("baseline", baseline_label, &report.baseline),
        ("candidate", candidate_label, &report.candidate),
    ] {
        check_format(write!(
            out,
            "\n  [{} {} {} {:.1} {:.1} {:.1} {:.1} {:.1} {:.1} {}]",
            arm,
            tab_atom(label),
            s.n,
            finite_or(s.min, 0.0),
            finite_or(s.p50, 0.0),
            finite_or(s.p95, 0.0),
            finite_or(s.p99, 0.0),
            finite_or(s.mad, 0.0),
            finite_or(s.outlier_fraction * 100.0, 0.0),
            s.bimodal_or_noisy,
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn format_selftest_tab(cases: &[SelftestCase]) -> String {
    let passed = cases.iter().filter(|c| c.passed).count();
    let mut out = format!(
        "{{passed: {} total: {} ok: {}}}\nselftest: [[case passed detail];",
        passed,
        cases.len(),
        passed == cases.len(),
    );
    for c in cases {
        check_format(write!(out, "\n  [{} {} {}]", tab_atom(c.name), c.passed, tab_quoted(&c.detail)));
    }
    out.push_str("]\n");
    out
}
