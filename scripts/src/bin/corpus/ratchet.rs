//! Compare the same revisions across runs and publish a deterministic fix queue.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use blaze_script::{Put, Value, json};

use super::{
    Args, CrateResult, Kind, SCRIPT,
    driver::{RunMetrics, build_ledger_entry},
    ledger::{CompilerLayer, CorpusLedger, FailKind, LedgerEntry, PassLayer, per_kloc},
    md_code, parse_report_rows, push_line,
    scheduler::BlastRadiusCluster,
    write_report,
};

/// Legacy checkpoints have no LOC or stage breakdown. Do not apply today's
/// envelope budgets retroactively to a recorded successful exit.
pub(crate) fn flat_entries(results: &[CrateResult], kind: Kind) -> BTreeMap<String, LedgerEntry> {
    let mut args = Args { kind, ..Args::default() };
    args.harness.promote = false;
    args.harness.budgets.max_ms_per_kloc = u64::MAX;
    args.harness.budgets.max_rss_mb_per_kloc = u64::MAX;
    results.iter().map(|row| {
        args.kind = row.checkpoint.as_ref().map_or(kind, |checkpoint| checkpoint.kind);
        let mut metrics = RunMetrics::default();
        // Older flat rows retain only the first diagnostic, which can still prove exhaustion.
        if row.fail_kind.is_none() && row.status == super::Status::CompileErr {
            metrics.diagnostics.clone_from(&row.first_error);
        }
        let mut entry = build_ledger_entry(row, &metrics, &args, "");
        if let Some(stages) = row.stages {
            entry.pass_layer = stages.pass_layer;
            entry.first_fail_layer = stages.first_fail_layer;
            entry.check_passed = stages.check_passed;
            entry.build_passed = stages.build_passed;
            entry.test_passed = stages.test_passed;
        }
        // Never substitute the current invocation's defaults for a recorded profile.
        if row.checkpoint.is_none() {
            entry.execution_profile.clear();
        }
        (entry.id(), entry)
    }).collect()
}

/// Append-only ledgers use last-write wins. Reports require unique rows.
pub(crate) fn load_baseline(path: &Path) -> Result<BTreeMap<String, LedgerEntry>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("read baseline {}: {e}", path.display()))?;
    let first = text.lines().find(|line| !line.trim().is_empty())
        .ok_or_else(|| format!("empty baseline {}", path.display()))?;
    if first.trim_end().ends_with('}')
        && json::parse(first).is_ok_and(|v| v.as_map().is_some_and(|m| m.get("crate_name").is_some()))
    {
        return CorpusLedger::parse_jsonl(path, &text);
    }
    let report = if path.extension().is_some_and(|ext| ext == "tab") {
        parse_blaze_tab(&text).map_err(|e| format!("baseline {}: {e}", path.display()))?
    } else {
        json::parse(&text).map_err(|e| format!("baseline {}: {e}", path.display()))?
    };
    let obj = report.as_map().ok_or_else(|| "baseline report must be an object".to_owned())?;
    if let Some(ledger) = obj.get("ledger") {
        let mut entries = BTreeMap::new();
        let rows = ledger.as_list().ok_or_else(|| "baseline ledger must be an array".to_owned())?;
        for (idx, row) in rows.iter().enumerate() {
            let entry = LedgerEntry::from_json_value(row)
                .map_err(|e| format!("baseline ledger[{idx}]: {e}"))?;
            if entries.insert(entry.id(), entry).is_some() {
                return Err(format!("duplicate crate in baseline ledger[{idx}]"));
            }
        }
        Ok(entries)
    } else {
        if obj.get("top_clusters").is_some() && obj.get("results").is_none() {
            return Err("ratchet summary has no per-crate baseline, use a ledger or full report".to_owned());
        }
        let kind = super::parse_report_kind(&report)?;
        Ok(flat_entries(&parse_report_rows(&report)?, kind))
    }
}

#[derive(Debug)]
pub(crate) struct CorrectnessRegression {
    pub(crate) crate_id: String,
    previous_layer: &'static str,
    failure: &'static str,
    first_error: String,
}

#[derive(Debug)]
pub(crate) struct PerfRssRegression {
    crate_id: String,
    prev_loc: u64,
    cur_loc: u64,
    // Keep raw counters until rendering so rounding never erases a regression.
    time: Option<(u64, u64)>,
    rss: Option<(u64, u64)>,
}

fn display_per_kloc(raw: u64, loc: u64) -> String {
    let lines = u128::from(loc.max(1));
    let hundredths = (u128::from(raw) * 100_000 + lines / 2) / lines;
    format!("{}.{:02}", hundredths / 100, hundredths % 100)
}

impl PerfRssRegression {
    fn normalized(&self) -> bool {
        self.prev_loc > 0 && self.cur_loc > 0
    }

    fn pair(&self, values: Option<(u64, u64)>) -> Value {
        let Some((before, after)) = values else { return Value::Null };
        if !self.normalized() {
            return json::object([("previous", json::of(&before)), ("current", json::of(&after))]);
        }
        json::object([
            ("previous", json::of(&per_kloc(before, self.prev_loc))),
            ("current", json::of(&per_kloc(after, self.cur_loc))),
            ("prev_raw", json::of(&before)),
            ("cur_raw", json::of(&after)),
            ("prev_per_kloc", json::text(&display_per_kloc(before, self.prev_loc))),
            ("cur_per_kloc", json::text(&display_per_kloc(after, self.cur_loc))),
        ])
    }

    fn compare(id: &str, prev: &LedgerEntry, cur: &LedgerEntry) -> Option<Self> {
        // Promotion totals include the earlier stages. For legacy rows without
        // profiles, require matching promotion evidence and completed stages.
        if prev.pass_layer != cur.pass_layer
            || prev.execution_profile != cur.execution_profile
            || (prev.execution_profile.is_empty()
                && prev.promotion_outcome.is_some() != cur.promotion_outcome.is_some())
        {
            return None;
        }
        // Normalize both measurements or neither. A missing LOC is not one line.
        let normalized = prev.loc > 0 && cur.loc > 0;
        let (old_loc, new_loc) = if normalized { (prev.loc, cur.loc) } else { (1, 1) };
        let increased = |old: u64, new: u64| {
            let current = u128::from(new) * u128::from(old_loc);
            let previous = u128::from(old) * u128::from(new_loc);
            // Exact comparison against floor(5*previous/4), even when the
            // threshold exceeds the largest possible current measurement.
            if current <= previous.saturating_add(previous / 4) {
                return None;
            }
            Some((old, new))
        };
        let time = increased(prev.elapsed_ms, cur.elapsed_ms);
        let rss = if prev.peak_rss_kb == 0 || cur.peak_rss_kb == 0 {
            None
        } else {
            increased(prev.peak_rss_kb, cur.peak_rss_kb)
        };
        (time.is_some() || rss.is_some()).then(|| Self {
            crate_id: id.to_owned(), prev_loc: prev.loc, cur_loc: cur.loc, time, rss,
        })
    }
}

#[cfg(test)]
#[test]
fn ratchet_pairs_only_comparable_samples() -> Result<(), String> {
    let mut prev = LedgerEntry::from_json_line(r#"{
        "crate_name":"lib","crate_version":"1","pass_layer":"l4","fail_kind":{"kind":"none"},
        "compiler_build_id":"old","loc":0,"elapsed_ms":40,"peak_rss_kb":0,
        "fuel_used":0,"fuel_exhausted":false,"first_error":"","signature":"ok"
    }"#)?;
    let mut cur = LedgerEntry { peak_rss_kb: 5000, ..prev.clone() };
    assert!(PerfRssRegression::compare("lib", &prev, &cur).is_none());
    cur.elapsed_ms = 51;
    let regression = PerfRssRegression::compare("lib", &prev, &cur)
        .ok_or("missing RSS should not suppress elapsed time")?;
    assert_eq!(regression.time, Some((40, 51)));
    assert_eq!(regression.rss, None);
    cur.promotion_outcome = Some(super::ledger::PromotionOutcome::PassedAll);
    assert!(PerfRssRegression::compare("lib", &prev, &cur).is_none());
    prev.execution_profile = "single".to_owned();
    cur.execution_profile = "promoted".to_owned();
    assert!(PerfRssRegression::compare("lib", &prev, &cur).is_none());
    prev.execution_profile.clone_from(&cur.execution_profile);
    prev.promotion_outcome = cur.promotion_outcome;
    prev.source_rev = Some("old".to_owned());
    cur.source_rev = Some("new".to_owned());
    let before = BTreeMap::from([(prev.id(), prev)]);
    let after = BTreeMap::from([(cur.id(), cur)]);
    let report = RatchetReport::compare(&before, &after);
    assert_eq!(report.passed, 1);
    assert!(report.perf_rss_regressions.is_empty());
    Ok(())
}

#[cfg(test)]
#[test]
fn sub_unit_regressions_keep_raw_counts_and_rates() -> Result<(), String> {
    let prev = LedgerEntry::from_json_line(r#"{
        "crate_name":"lib","crate_version":"1","pass_layer":"l4","fail_kind":{"kind":"none"},
        "compiler_build_id":"old","loc":30000,"elapsed_ms":10,"peak_rss_kb":20,
        "fuel_used":0,"fuel_exhausted":false,"first_error":"","signature":"ok"
    }"#)?;
    let cur = LedgerEntry { elapsed_ms: 14, peak_rss_kb: 28, ..prev.clone() };
    let report = RatchetReport::compare(
        &BTreeMap::from([(prev.id(), prev)]), &BTreeMap::from([(cur.id(), cur)]),
    );
    let markdown = report.markdown();
    assert!(markdown.contains("10 ms → 14 ms, 30000 → 30000 LOC (0.33 → 0.47 ms/KLOC)"));
    assert!(markdown.contains("20 KiB RSS → 28 KiB RSS"));
    let json = report.regressions_json();
    let row = json.get("perf_rss_regressions").and_then(|v| v.as_list())
        .and_then(|rows| rows.first()).ok_or("missing regression")?;
    assert_eq!(row.get("prev_loc"), Some(&json::of(&30_000_u64)));
    assert_eq!(row.get("cur_loc"), Some(&json::of(&30_000_u64)));
    let time = row.get("ms_per_kloc").ok_or("missing time regression")?;
    assert_eq!(time.get("prev_raw"), Some(&json::of(&10_u64)));
    assert_eq!(time.get("cur_raw"), Some(&json::of(&14_u64)));
    assert_eq!(time.get("prev_per_kloc"), Some(&json::text("0.33")));
    assert_eq!(time.get("cur_per_kloc"), Some(&json::text("0.47")));
    Ok(())
}

#[cfg(test)]
#[test]
fn missing_loc_on_either_side_compares_raw_time_and_rss() -> Result<(), String> {
    let mut prev = LedgerEntry::from_json_line(r#"{
        "crate_name":"lib","crate_version":"1","pass_layer":"l4","fail_kind":{"kind":"none"},
        "compiler_build_id":"old","loc":0,"elapsed_ms":40,"peak_rss_kb":4000,
        "fuel_used":0,"fuel_exhausted":false,"first_error":"","signature":"ok"
    }"#)?;
    for (old_loc, new_loc) in [(0, 30_000), (30_000, 0)] {
        prev.loc = old_loc;
        let mut cur = LedgerEntry {
            loc: new_loc, elapsed_ms: 50, peak_rss_kb: 5000, ..prev.clone()
        };
        assert!(PerfRssRegression::compare("lib", &prev, &cur).is_none());
        cur.elapsed_ms = 51;
        cur.peak_rss_kb = 5001;
        let regression = PerfRssRegression::compare("lib", &prev, &cur)
            .ok_or("missed raw regression")?;
        assert!(!regression.normalized());
        assert_eq!(regression.time, Some((40, 51)));
        assert_eq!(regression.rss, Some((4000, 5001)));
    }
    Ok(())
}

#[derive(Debug, Default)]
pub(crate) struct RatchetReport {
    pub(crate) eligible: usize,
    pub(crate) env_skip: usize,
    pub(crate) passed: usize,
    pub(crate) check_pass: usize,
    pub(crate) build_pass: usize,
    pub(crate) test_pass: usize,
    pub(crate) newly_fixed: Vec<String>,
    pub(crate) correctness_regressions: Vec<CorrectnessRegression>,
    pub(crate) perf_rss_regressions: Vec<PerfRssRegression>,
}

fn passed(entry: &LedgerEntry) -> bool {
    // A successful invocation can independently breach an absolute budget.
    entry.blocked_by.is_none() && entry.first_fail_layer.is_none() && matches!(
        entry.fail_kind,
        FailKind::None | FailKind::PerfAnomaly { .. } | FailKind::RssAnomaly { .. }
    )
}

/// Short successful runs and blocked dependents provide no evidence of
/// failure at later stages. Infrastructure and budget failures are separate.
fn direct_failure(entry: &LedgerEntry) -> Option<PassLayer> {
    if entry.blocked_by.is_some() || entry.root_failing_crate.is_some()
        || !entry.fail_kind.is_direct_failure() || entry.fail_kind.is_anomaly()
        || matches!(entry.fail_kind, FailKind::FetchError { .. })
    {
        return None;
    }
    entry.first_fail_layer.filter(|layer| *layer > entry.pass_layer)
}

impl RatchetReport {
    pub(crate) fn compare(
        previous: &BTreeMap<String, LedgerEntry>,
        current: &BTreeMap<String, LedgerEntry>,
    ) -> Self {
        let mut report = Self::default();
        for (id, cur) in current {
            if cur.compiler_layer == CompilerLayer::L8EnvSkip {
                report.env_skip += 1;
                continue;
            }
            let now_passed = passed(cur);
            report.eligible += 1;
            report.passed += usize::from(now_passed);
            report.check_pass += usize::from(cur.check_passed);
            report.build_pass += usize::from(cur.build_passed);
            report.test_pass += usize::from(cur.test_passed);
            let Some(prev) = previous.get(id) else {
                continue;
            };
            if prev.compiler_layer == CompilerLayer::L8EnvSkip
                || matches!((&prev.source_rev, &cur.source_rev), (Some(a), Some(b)) if a != b)
            {
                continue;
            }
            if direct_failure(cur).is_some_and(|stage| stage <= prev.pass_layer)
                && prev.blocked_by.is_none()
            {
                report.correctness_regressions.push(CorrectnessRegression {
                    crate_id: id.clone(),
                    previous_layer: prev.pass_layer.as_str(),
                    failure: cur.fail_kind.tag(),
                    first_error: cur.first_error.clone(),
                });
            } else if direct_failure(prev).is_some_and(|stage| stage <= cur.pass_layer)
                && cur.blocked_by.is_none()
            {
                report.newly_fixed.push(id.clone());
            } else if now_passed && passed(prev)
                && let Some(regression) = PerfRssRegression::compare(id, prev, cur)
            {
                report.perf_rss_regressions.push(regression);
            }
        }
        report
    }

    pub(crate) fn markdown(&self) -> String {
        if self.correctness_regressions.is_empty() && self.perf_rss_regressions.is_empty() {
            return String::new();
        }
        let mut out = String::from("## Regressions\n\n");
        for row in &self.correctness_regressions {
            push_line(&mut out, format_args!(
                "- {} PASS → FAIL ({} → {}) {}",
                md_code(&row.crate_id), row.previous_layer, row.failure,
                md_code(&super::collapse_whitespace(&row.first_error)),
            ));
        }
        for row in &self.perf_rss_regressions {
            for (unit, values) in [("ms", row.time), ("KiB RSS", row.rss)] {
                if let Some((before, after)) = values {
                    let rates = if row.normalized() {
                        format!(" ({} → {} {unit}/KLOC)",
                            display_per_kloc(before, row.prev_loc),
                            display_per_kloc(after, row.cur_loc))
                    } else {
                        String::new()
                    };
                    push_line(&mut out, format_args!(
                        "- {} {before} {unit} → {after} {unit}, {} → {} LOC{rates}",
                        md_code(&row.crate_id), row.prev_loc, row.cur_loc,
                    ));
                }
            }
        }
        out.push('\n');
        out
    }

    pub(crate) fn regressions_json(&self) -> Value {
        json::object([
            ("correctness_regressions", json::list(self.correctness_regressions.iter().map(|row| {
                json::object([
                    ("crate_id", json::text(&row.crate_id)),
                    ("previous_layer", json::text(row.previous_layer)),
                    ("failure", json::text(row.failure)),
                    ("first_error", json::text(&row.first_error)),
                ])
            }))),
            ("perf_rss_regressions", json::list(self.perf_rss_regressions.iter().map(|row| {
                json::object([
                    ("crate_id", json::text(&row.crate_id)),
                    ("prev_loc", json::of(&row.prev_loc)),
                    ("cur_loc", json::of(&row.cur_loc)),
                    (if row.normalized() { "ms_per_kloc" } else { "elapsed_ms" }, row.pair(row.time)),
                    (if row.normalized() { "rss_kb_per_kloc" } else { "peak_rss_kb" }, row.pair(row.rss)),
                ])
            }))),
            ("newly_fixed", json::of(&self.newly_fixed)),
        ])
    }

    pub(crate) fn summary(
        &self,
        digest: &str,
        version: &str,
        clusters: &[BlastRadiusCluster],
    ) -> Value {
        json::object([
            ("eligible", json::of(&self.eligible)),
            ("env_skip", json::of(&self.env_skip)),
            ("passed", json::of(&self.passed)),
            ("check_pass", json::of(&self.check_pass)),
            ("build_pass", json::of(&self.build_pass)),
            ("test_pass", json::of(&self.test_pass)),
            ("newly_fixed", json::of(&self.newly_fixed)),
            ("correctness_regressions", json::list(self.correctness_regressions.iter()
                .map(|row| json::text(&row.crate_id)))),
            ("perf_rss_regressions", json::list(self.perf_rss_regressions.iter()
                .map(|row| json::text(&row.crate_id)))),
            ("blaze_binary_digest", json::text(digest)),
            ("blaze_version", json::text(version.trim())),
            ("top_clusters", json::list(clusters.iter().take(10).map(|c| {
                json::object([
                    ("rank", json::of(&c.rank)),
                    ("cluster_id", json::text(&c.cluster_id)),
                    ("layer", json::text(c.compiler_layer.as_str())),
                    ("unique_crates_unblocked", json::of(&c.unique_crates_unblocked)),
                ])
            }))),
        ])
    }

    pub(crate) fn write_outputs(
        &self,
        args: &Args,
        root: &Path,
        digest: &str,
        version: &str,
        clusters: &[BlastRadiusCluster],
    ) -> Value {
        let summary = self.summary(digest, version, clusters);
        write_report(&args.harness.fix_queue_path(root), &render_fix_queue(clusters));
        write_report(&args.harness.clusters_tab_path(root), &render_clusters_tab(clusters));
        if let Some(path) = &args.harness.ratchet {
            let text = if path.extension().is_some_and(|ext| ext == "json") {
                json::to_string_pretty(&summary)
            } else {
                render_ratchet_tab(&summary)
            };
            write_report(path, &text);
        }
        summary
    }
}

pub(crate) fn render_fix_queue(clusters: &[BlastRadiusCluster]) -> String {
    json::to_string_pretty(&json::list(clusters.iter().map(|c| {
        json::object([
            ("cluster_id", json::text(&c.cluster_id)),
            ("rank", json::of(&c.rank)),
            ("layer", json::text(c.compiler_layer.as_str())),
            ("suspected_compiler_crate", json::text(&c.suspected_compiler_crate)),
            ("unique_crates_unblocked", json::of(&c.unique_crates_unblocked)),
            ("direct_failures", json::of(&c.direct_failures)),
            ("cascade_crates", json::of(&c.cascade_crates)),
            ("smallest_crate", json::text(&c.smallest_crate)),
            ("root_failing_crate", json::of(&c.root_failing_crate)),
            ("smallest_crate_loc", json::of(&c.smallest_crate_loc)),
            ("shrunk_repro_path", json::of(&c.repro_path)),
            ("normalized_signature", json::text(&c.signature)),
            ("verify_cmd", json::text(&c.verify_cmd)),
        ])
    })))
}

fn bare_atom(raw: &str) -> bool {
    raw.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && !matches!(raw, "null" | "true" | "false" | "inf" | "nan" | "_")
        && raw.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b':'))
}

fn tab_atom(raw: &str) -> String {
    if bare_atom(raw) {
        raw.to_owned()
    } else {
        tab_quoted(raw)
    }
}

fn tab_quoted(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len().saturating_add(2));
    out.push('"');
    for ch in raw.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(crate) fn render_clusters_tab(clusters: &[BlastRadiusCluster]) -> String {
    let mut out = String::from(
        "[[rank cluster_id layer suspected_crate unblocked direct cascade smallest_crate smallest_loc repro_path signature verify_cmd];\n",
    );
    for c in clusters {
        push_line(&mut out, format_args!(
            "  [{} {} {} {} {} {} {} {} {} {} {} {}]",
            c.rank, tab_atom(&c.cluster_id), tab_atom(c.compiler_layer.as_str()),
            tab_atom(&c.suspected_compiler_crate), c.unique_crates_unblocked,
            c.direct_failures.len(), c.cascade_crates.len(), tab_atom(&c.smallest_crate),
            c.smallest_crate_loc, tab_atom(c.repro_path.as_deref().unwrap_or("")),
            tab_atom(&c.signature), tab_atom(&c.verify_cmd),
        ));
    }
    out.push_str("]\n");
    out
}

pub(crate) fn render_ratchet_tab(summary: &Value) -> String {
    let mut out = String::from("{\n");
    let obj = summary.as_map().unwrap_or_else(|| super::fail(SCRIPT, "invalid ratchet summary"));
    for (key, value) in obj.iter() {
        out.push_str(&format!("  {key}: "));
        if let Some(values) = value.as_list() {
            out.push('[');
            if key == "top_clusters" {
                let fields = ["rank", "cluster_id", "layer", "unique_crates_unblocked"];
                out.push_str(&format!("[{}];\n", fields.join(" ")));
                for row in values {
                    let cells = fields.map(|field| {
                        let cell = row.get(field).unwrap_or_else(|| super::fail(SCRIPT, "missing cluster field"));
                        cell.as_str().map_or_else(|| json::to_string(cell), tab_atom)
                    });
                    push_line(&mut out, format_args!("    [{}]", cells.join(" ")));
                }
                out.push_str("  ");
            } else {
                for (i, item) in values.iter().enumerate() {
                    if i != 0 {
                        out.push(' ');
                    }
                    out.push_str(&tab_atom(item.as_str()
                        .unwrap_or_else(|| super::fail(SCRIPT, "expected ratchet crate ID"))));
                }
            }
            out.push(']');
        } else {
            out.push_str(&value.as_str().map_or_else(|| json::to_string(value), tab_atom));
        }
        out.push('\n');
    }
    out.push_str("}\n");
    out
}

/// Read the canonical TAB subset emitted by corpus. Like blaze-tab, decode
/// a table as a list of maps and refuse duplicate keys or ragged rows.
pub(crate) fn parse_blaze_tab(text: &str) -> Result<Value, String> {
    let mut input = TabReader(text);
    let value = input.value(0)?;
    if !input.0.trim().is_empty() {
        return Err("trailing TAB data".to_owned());
    }
    Ok(value)
}

#[cfg(test)]
#[test]
fn tab_requires_separators_between_values() {
    for bad in [r#"[[a b]; ["x""y"]]"#, "[[a]; [1][2]]", r#"{a: "x"b: 2}"#, r#"["x"[1]]"#] {
        assert!(parse_blaze_tab(bad).is_err(), "accepted missing TAB separator in {bad}");
    }
}

struct TabReader<'a>(&'a str);

impl<'a> TabReader<'a> {
    fn require_separator(&self, close: char) -> Result<(), String> {
        if self.0.starts_with(close) || self.0.starts_with([' ', '\n', '\t', '\r']) {
            Ok(())
        } else {
            Err(format!("expected TAB whitespace or {close}"))
        }
    }

    fn eat(&mut self, token: char) -> bool {
        self.0 = self.0.trim_start();
        if let Some(rest) = self.0.strip_prefix(token) {
            self.0 = rest;
            true
        } else {
            false
        }
    }

    fn key(&mut self) -> Result<&'a str, String> {
        let start = self.0.trim_start();
        self.0 = start.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || "_-./".contains(c));
        start.get(..start.len().saturating_sub(self.0.len()))
            .filter(|name| bare_atom(name)).ok_or_else(|| "invalid TAB key".to_owned())
    }

    fn table(&mut self, depth: u8) -> Result<Value, String> {
        let mut names = BTreeSet::new();
        let mut columns = Vec::new();
        while !self.eat(']') {
            let key = self.key()?;
            if !names.insert(key) {
                return Err(format!("duplicate TAB column {key}"));
            }
            columns.push(key);
        }
        if columns.is_empty() || !self.eat(';') {
            return Err("invalid TAB header".to_owned());
        }
        let mut rows = Vec::new();
        while !self.eat(']') {
            if !self.eat('[') {
                return Err("expected TAB row".to_owned());
            }
            let mut row = json::map();
            for key in &columns {
                row.put(key, self.value(depth)?);
                self.require_separator(']')?;
            }
            if !self.eat(']') {
                return Err("expected end of TAB row".to_owned());
            }
            rows.push(Value::Map(row));
            self.require_separator(']')?;
        }
        Ok(json::list(rows))
    }

    fn value(&mut self, depth: u8) -> Result<Value, String> {
        if depth >= 32 {
            return Err("excessive TAB nesting".to_owned());
        }
        if self.eat('{') {
            let mut obj = json::map();
            while !self.eat('}') {
                let key = self.key()?;
                if !self.eat(':') {
                    return Err(format!("expected colon after TAB key {key}"));
                }
                if obj.put(key, self.value(depth + 1)?).is_some() {
                    return Err(format!("duplicate TAB key {key}"));
                }
                self.require_separator('}')?;
            }
            return Ok(Value::Map(obj));
        }
        if self.eat('[') {
            if self.eat('[') {
                return self.table(depth + 1);
            }
            let mut list = Vec::new();
            while !self.eat(']') {
                list.push(self.value(depth + 1)?);
                self.require_separator(']')?;
            }
            return Ok(json::list(list));
        }
        let start = self.0;
        if let Some(quoted) = start.strip_prefix('"') {
            let mut chars = quoted.chars();
            loop {
                match chars.next() {
                    Some('"') => break,
                    Some('\\') => {
                        chars.next().ok_or("incomplete TAB escape")?;
                    }
                    Some(_) => {}
                    None => return Err("unterminated TAB string".to_owned()),
                }
            }
            self.0 = chars.as_str();
        } else {
            self.0 = start.trim_start_matches(|c: char| !c.is_whitespace() && !"[]{};\"".contains(c));
        }
        let token = start.get(..start.len().saturating_sub(self.0.len())).ok_or("invalid TAB token")?;
        if bare_atom(token) {
            return Ok(json::text(token));
        }
        json::parse(token).map_err(|e| format!("invalid TAB scalar: {e}"))
    }
}
