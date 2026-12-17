//! kb: code-anchored, git-tracked knowledge base CLI for agents and contributors.
//!
//! Manages three canonical JSONL tables under `agents/kb/`:
//! - `agents/kb/facts.jsonl` — architectural invariants, non-obvious gotchas, and verified howtos
//!   with SHA-256 `path_hashes` staleness anchoring (or `"scope": "host"` for machine-wide facts).
//! - `agents/kb/dead_ends.jsonl` — tried-and-reverted experiments ("negative knowledge"), with
//!   optional `path_hashes` that surface `[REVIEW: anchored file changed]` in `query`.
//! - `agents/kb/baselines.jsonl` — measured hardware-floor and Amdahl decompositions.
//!
//!     blaze run -q -p scripts --bin kb -- '{"command":"query","paths":["crates/blaze-cli"],"crates":["blaze-cli"]}'
//!     blaze run -q -p scripts --bin kb -- '{"command":"add","table":"facts","entry":{...}}'
//!     blaze run -q -p scripts --bin kb -- '{"command":"refresh","id":"..."}'
//!     blaze run -q -p scripts --bin kb -- '{"command":"check","max_stale":0}'
//!     blaze run -q -p scripts --bin kb -- '{"command":"prune","dry_run":true}'
//!     blaze run -q -p scripts --bin kb -- selftest

#![forbid(unsafe_code)]

const DOC: &str = r#"scripts/src/bin/kb.rs: code-anchored knowledge base CLI over agents/kb/*.jsonl.

    blaze run -q -p scripts --bin kb -- '{"command":"query", ...}'
    blaze run -q -p scripts --bin kb -- '{"command":"add", ...}'
    blaze run -q -p scripts --bin kb -- '{"command":"refresh", ...}'
    blaze run -q -p scripts --bin kb -- '{"command":"check", ...}'
    blaze run -q -p scripts --bin kb -- '{"command":"prune", ...}'
    blaze run -q -p scripts --bin kb -- selftest

Commands (one JSON object, unknown fields refused, Rule 42):

  query
    root           checkout root (default ".")
    paths          list of relative paths to match (exact +100, prefix/parent +60)
    crates         list of crate names to match (+50)
    symbols        list of symbol names to match (+40)
    text           optional identifier-aware BM25(k1=1.2, b=0.75) text query
    tables         subset of ["facts","dead_ends","baselines"] (default all three)
    include_stale  include stale facts (penalized x0.25) instead of omitting them (default false)
    budget_tokens  approximate token budget across returned hits (default 800)
    limit          max hits to return, 1..=1000 (default 8)
    format         "tab", "text", or "json" (default "tab")

  add
    root           checkout root (default ".")
    table          "facts", "dead_ends", or "baselines"
    entry          typed object matching the table schema (path_hashes auto-computed)
    overwrite      replace an existing entry with the same id (default false)

  refresh
    root           checkout root (default ".")
    id             single facts entry id to re-hash (mutually exclusive with ids)
    ids            list of facts entry ids to re-hash (mutually exclusive with id)
    commit         optional 7..=40 hex commit (default: git rev-parse --short=10 HEAD)
    date           optional YYYY-MM-DD date (default: UTC today)

  check
    root             checkout root (default ".")
    fail_on_stale    compat alias for max_stale: 0 (default false)
    max_stale        optional max allowed stale fact entries (default null)
    max_facts_bytes  optional max byte size of facts.jsonl (default 65536; null disables)
    strict_crates    validate crates against live workspace Cargo.toml (+ apps/Cargo.toml) members + "workspace" (default true)

  prune
    root           checkout root (default ".")
    drop_missing   drop facts with missing anchored files or unanchored non-host facts (default true)
    drop_changed   drop facts whose anchored file hashes changed (default false)
    drop_migrated  drop facts with non-hex / "migrated-annoyance" commit (default true)
    clean_crates   strip crate names not in live workspace members + "workspace" (default true)
    dry_run        report planned cleanup without modifying disk (default true)
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::{Path, PathBuf},
};

use blaze_script::{
    TempDir, Value, exit, expect, fail, git,
    input::{self, Fields, Input, InputError},
    json, os_error, py_round,
    pypath::{glob, join, normpath, relpath},
    toml::{self, Table as TomlTable, Value as TomlValue},
    utc_now,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/lock.rs"]
mod lock;

const SCRIPT: &str = "scripts/src/bin/kb.rs";
const KB_DIR: &str = "agents/kb";
const WORKSPACE_CRATE_SENTINEL: &str = "workspace";

const ALL_TABLES: [&str; 3] = ["facts", "dead_ends", "baselines"];
const FACT_KINDS: [&str; 3] = ["invariant", "gotcha", "howto"];
const FACT_SCOPES: [&str; 1] = ["host"];
const QUERY_FORMATS: [&str; 3] = ["tab", "text", "json"];
const COMMANDS: [&str; 5] = ["query", "add", "refresh", "check", "prune"];

const DEFAULT_QUERY_LIMIT: i64 = 8;
const MAX_QUERY_LIMIT: i64 = 1000;
const DEFAULT_BUDGET_TOKENS: i64 = 800;
const MAX_BUDGET_TOKENS: i64 = 100_000;
const DEFAULT_MAX_FACTS_BYTES: u64 = 65_536;
const MAX_FACT_SUMMARY_CHARS: usize = 160;
const MAX_FACT_DETAIL_CHARS: usize = 500;

const SCORE_EXACT_PATH: f64 = 100.0;
const SCORE_PREFIX_PATH: f64 = 60.0;
const SCORE_CRATE: f64 = 50.0;
const SCORE_SYMBOL: f64 = 40.0;
const BM25_K1: f64 = 1.2;
const BM25_B: f64 = 0.75;
const STALE_SCORE_MULTIPLIER: f64 = 0.25;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TableKind {
    Facts,
    DeadEnds,
    Baselines,
}

impl TableKind {
    fn from_name(name: &str) -> Option<TableKind> {
        match name {
            "facts" => Some(TableKind::Facts),
            "dead_ends" => Some(TableKind::DeadEnds),
            "baselines" => Some(TableKind::Baselines),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            TableKind::Facts => "facts",
            TableKind::DeadEnds => "dead_ends",
            TableKind::Baselines => "baselines",
        }
    }

    fn file_name(self) -> &'static str {
        match self {
            TableKind::Facts => "facts.jsonl",
            TableKind::DeadEnds => "dead_ends.jsonl",
            TableKind::Baselines => "baselines.jsonl",
        }
    }

    fn path_under(self, root: &Path) -> PathBuf {
        root.join(KB_DIR).join(self.file_name())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QueryFormat {
    Tab,
    Text,
    Json,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FactEntry {
    id: String,
    kind: String,
    crates: Vec<String>,
    paths: Vec<String>,
    symbols: Vec<String>,
    summary: String,
    detail: String,
    verified_commit: String,
    verified_date: String,
    path_hashes: BTreeMap<String, String>,
    scope: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct DeadEndEntry {
    id: String,
    crates: Vec<String>,
    paths: Vec<String>,
    symbols: Vec<String>,
    tried: String,
    measured_effect: String,
    root_cause: String,
    class: String,
    commit: String,
    date: String,
    path_hashes: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq)]
struct BreakdownItem {
    component: String,
    value: f64,
    unit: String,
}

#[derive(Debug, Clone, PartialEq)]
struct BaselineEntry {
    id: String,
    machine: String,
    cores: u64,
    commit: String,
    date: String,
    workload: String,
    wall_ms: f64,
    rss_mb: f64,
    breakdown: Vec<BreakdownItem>,
    floor_note: String,
}

#[derive(Debug, Clone)]
enum TableEntry {
    Fact(FactEntry),
    DeadEnd(DeadEndEntry),
    Baseline(BaselineEntry),
}

impl TableEntry {
    fn table(&self) -> TableKind {
        match self {
            TableEntry::Fact(_) => TableKind::Facts,
            TableEntry::DeadEnd(_) => TableKind::DeadEnds,
            TableEntry::Baseline(_) => TableKind::Baselines,
        }
    }

    fn id(&self) -> &str {
        match self {
            TableEntry::Fact(e) => &e.id,
            TableEntry::DeadEnd(e) => &e.id,
            TableEntry::Baseline(e) => &e.id,
        }
    }
}

#[derive(Debug, Clone)]
struct QueryArgs {
    root: String,
    paths: Vec<String>,
    crates: Vec<String>,
    symbols: Vec<String>,
    text: Option<String>,
    tables: Vec<TableKind>,
    include_stale: bool,
    budget_tokens: usize,
    limit: usize,
    format: QueryFormat,
}

#[derive(Debug, Clone)]
struct AddArgs {
    root: String,
    entry: TableEntry,
    overwrite: bool,
}

#[derive(Debug, Clone)]
struct RefreshArgs {
    root: String,
    id: Option<String>,
    ids: Vec<String>,
    commit: Option<String>,
    date: Option<String>,
}

#[derive(Debug, Clone)]
struct CheckArgs {
    root: String,
    fail_on_stale: bool,
    max_stale: Option<u64>,
    max_facts_bytes: Option<u64>,
    strict_crates: bool,
}

impl CheckArgs {
    fn effective_max_stale(&self) -> Option<u64> {
        if self.fail_on_stale { Some(0) } else { self.max_stale }
    }
}

#[derive(Debug, Clone)]
struct PruneArgs {
    root: String,
    drop_missing: bool,
    drop_changed: bool,
    drop_migrated: bool,
    clean_crates: bool,
    dry_run: bool,
}

#[derive(Debug, Clone)]
enum Command {
    Query(Box<QueryArgs>),
    Add(Box<AddArgs>),
    Refresh(RefreshArgs),
    Check(CheckArgs),
    Prune(PruneArgs),
}

// ---------------------------------------------------------------------------
// Input validation helpers
// ---------------------------------------------------------------------------

fn validate_non_empty(value: &str, field: &str) -> Result<(), InputError> {
    if value.trim().is_empty() {
        return Err(InputError(format!("{field} must not be empty")));
    }
    Ok(())
}

fn validate_id(id: &str, field: &str) -> Result<(), InputError> {
    if id.is_empty() || id.trim() != id || id.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(InputError(format!(
            "{field} must be a non-empty identifier without whitespace or control characters, got {id:?}"
        )));
    }
    Ok(())
}

fn is_commit_hex(commit: &str) -> bool {
    (7..=40).contains(&commit.len())
        && commit.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn validate_commit_hex(commit: &str, field: &str) -> Result<(), InputError> {
    if !is_commit_hex(commit) {
        return Err(InputError(format!(
            "{field} must be 7..=40 lowercase hex characters, got {commit:?}"
        )));
    }
    Ok(())
}

fn is_iso_date(date: &str) -> bool {
    let [a, b, c, d, b'-', m1, m2, b'-', d1, d2] = date.as_bytes() else {
        return false;
    };
    if ![a, b, c, d, m1, m2, d1, d2].iter().all(|digit| digit.is_ascii_digit()) {
        return false;
    }
    let month = (*m1 - b'0') * 10 + (*m2 - b'0');
    let day = (*d1 - b'0') * 10 + (*d2 - b'0');
    (1..=12).contains(&month) && (1..=31).contains(&day)
}

fn validate_date(date: &str, field: &str) -> Result<(), InputError> {
    if !is_iso_date(date) {
        return Err(InputError(format!("{field} must be YYYY-MM-DD, got {date:?}")));
    }
    Ok(())
}

fn is_sha256_hex(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn normalize_rel_path(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("path must not be empty".to_owned());
    }
    if trimmed.contains('\0') {
        return Err(format!("path {raw:?} contains NUL byte"));
    }
    if trimmed.starts_with('/') || trimmed.starts_with('\\') {
        return Err(format!("path {raw:?} must be relative to root, not absolute"));
    }
    let mut cleaned = trimmed;
    while let Some(rest) = cleaned.strip_prefix("./") {
        cleaned = rest;
    }
    cleaned = cleaned.trim_end_matches('/');
    if cleaned.is_empty() {
        return Err(format!("path {raw:?} resolves to root itself"));
    }
    if matches!(cleaned.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z', b':', ..]) {
        return Err(format!("path {raw:?} must not have a drive prefix"));
    }
    for seg in cleaned.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." || seg.contains('\\') {
            return Err(format!("path {raw:?} has invalid segment {seg:?}"));
        }
    }
    Ok(cleaned.to_owned())
}

fn normalize_string_list(items: &[String]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for item in items {
        let trimmed = item.trim();
        if !trimmed.is_empty() {
            set.insert(trimmed.to_owned());
        }
    }
    set.into_iter().collect()
}

fn normalize_path_list(items: &[String], field: &str) -> Result<Vec<String>, InputError> {
    let mut set = BTreeSet::new();
    for (idx, item) in items.iter().enumerate() {
        let norm = normalize_rel_path(item)
            .map_err(|msg| InputError(format!("{field}[{idx}]: {msg}")))?;
        set.insert(norm);
    }
    Ok(set.into_iter().collect())
}

fn parse_path_hashes_map(
    f: &Fields<'_>,
    name: &str,
    required: bool,
) -> Result<BTreeMap<String, String>, InputError> {
    let Some(val) = f.get(name) else {
        return if required {
            Err(InputError(format!("field {} is required", f.at(name))))
        } else {
            Ok(BTreeMap::new())
        };
    };
    let Value::Map(obj) = val else {
        return Err(InputError(format!(
            "{} must be a JSON object mapping path to sha256 hex",
            f.at(name)
        )));
    };
    let mut out = BTreeMap::new();
    for (k, v) in obj.iter() {
        let norm_key = normalize_rel_path(k)
            .map_err(|msg| InputError(format!("{}.{k}: {msg}", f.at(name))))?;
        let Some(hex) = v.as_str() else {
            return Err(InputError(format!("{}.{k} must be a sha256 hex string", f.at(name))));
        };
        if !is_sha256_hex(hex) {
            return Err(InputError(format!(
                "{}.{k} must be 64 lowercase hex characters, got {hex:?}",
                f.at(name)
            )));
        }
        out.insert(norm_key, hex.to_owned());
    }
    Ok(out)
}

fn parse_finite_f64(f: &Fields<'_>, name: &str, non_negative: bool) -> Result<f64, InputError> {
    let Some(val) = f.get(name) else {
        return Err(InputError(format!("field {} is required", f.at(name))));
    };
    if !matches!(val, Value::Int(_) | Value::Float(_)) {
        return Err(InputError(format!("{} must be a finite number", f.at(name))));
    }
    // An integer a float does not hold exactly (past 2^53) is refused, never rounded.
    let Some(v) = val.as_f64() else {
        return Err(InputError(format!("{} is out of f64 range", f.at(name))));
    };
    if !v.is_finite() {
        return Err(InputError(format!("{} must be finite", f.at(name))));
    }
    if non_negative && v < 0.0 {
        return Err(InputError(format!("{} must be >= 0, got {v}", f.at(name))));
    }
    Ok(v)
}

fn parse_positive_u64(f: &Fields<'_>, name: &str) -> Result<u64, InputError> {
    let Some(val) = f.get(name) else {
        return Err(InputError(format!("field {} is required", f.at(name))));
    };
    let Some(v) = val.as_u64() else {
        return Err(InputError(format!("{} must be a positive integer", f.at(name))));
    };
    if v == 0 {
        return Err(InputError(format!("{} must be >= 1, got 0", f.at(name))));
    }
    Ok(v)
}

fn parse_opt_u64(
    f: &Fields<'_>,
    name: &str,
    default: Option<u64>,
) -> Result<Option<u64>, InputError> {
    match f.get(name) {
        None => Ok(default),
        Some(Value::Null) => Ok(None),
        Some(val) => match val.as_u64() {
            Some(v) => Ok(Some(v)),
            None => Err(InputError(format!(
                "{} must be a non-negative integer or null",
                f.at(name)
            ))),
        },
    }
}

// ---------------------------------------------------------------------------
// Workspace crate discovery (from Cargo.toml + apps/Cargo.toml when present)
// ---------------------------------------------------------------------------

const APPS_WORKSPACE_DIR: &str = "apps";

fn read_toml_file(path: &Path) -> Result<TomlTable, String> {
    let shown = path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|e| os_error(&e, &shown))?;
    toml::parse(&text).map_err(|e| format!("{shown}: {}", e.display(&text)))
}

fn toml_strs(value: Option<&TomlValue>) -> Vec<&str> {
    value
        .and_then(TomlValue::as_list)
        .map(|items| items.iter().filter_map(TomlValue::as_str).collect())
        .unwrap_or_default()
}

fn load_workspace_crates_from(ws_dir: &Path, names: &mut BTreeSet<String>) -> Result<(), String> {
    let ws_manifest = ws_dir.join("Cargo.toml");
    let top = read_toml_file(&ws_manifest)?;
    let ws = top.get("workspace").and_then(TomlValue::as_map).filter(|ws| !ws.is_empty())
        .ok_or_else(|| format!("{} has no [workspace]", ws_manifest.display()))?;
    if let Some(name) = top.get("package").and_then(TomlValue::as_map).and_then(|pkg| pkg.get("name")).and_then(TomlValue::as_str)
    {
        names.insert(name.to_owned());
    }
    let ws_dir_s = ws_dir.to_string_lossy().into_owned();
    let excluded: BTreeSet<String> = toml_strs(ws.get("exclude")).into_iter().map(normpath).collect();
    for pattern in toml_strs(ws.get("members")) {
        let mut paths = glob(&normpath(&join(&ws_dir_s, pattern)));
        paths.sort();
        for path in paths {
            let rel = normpath(&relpath(&path, &ws_dir_s));
            let manifest = Path::new(&path).join("Cargo.toml");
            if excluded.contains(&rel) || !manifest.is_file() {
                continue;
            }
            let doc = read_toml_file(&manifest)?;
            if let Some(name) = doc.get("package").and_then(TomlValue::as_map).and_then(|pkg| pkg.get("name")).and_then(TomlValue::as_str)
            {
                names.insert(name.to_owned());
            }
        }
    }
    Ok(())
}

fn load_workspace_crates(root: &Path) -> Result<BTreeSet<String>, String> {
    let mut names = BTreeSet::new();
    load_workspace_crates_from(root, &mut names)?;
    let apps_dir = root.join(APPS_WORKSPACE_DIR);
    if apps_dir.join("Cargo.toml").is_file() {
        load_workspace_crates_from(&apps_dir, &mut names)?;
    }
    Ok(names)
}

fn is_valid_crate(name: &str, ws_crates: &BTreeSet<String>) -> bool {
    name == WORKSPACE_CRATE_SENTINEL || ws_crates.contains(name)
}

fn validate_fact_constraints(
    fact: &FactEntry,
    ws_crates: Option<&BTreeSet<String>>,
) -> Vec<String> {
    let mut errs = Vec::new();
    let summary_len = fact.summary.chars().count();
    if summary_len > MAX_FACT_SUMMARY_CHARS {
        errs.push(format!(
            "facts/{}: summary is {summary_len} chars (max {MAX_FACT_SUMMARY_CHARS})",
            fact.id
        ));
    }
    let detail_len = fact.detail.chars().count();
    if detail_len > MAX_FACT_DETAIL_CHARS {
        errs.push(format!(
            "facts/{}: detail is {detail_len} chars (max {MAX_FACT_DETAIL_CHARS})",
            fact.id
        ));
    }
    if fact.scope.as_deref() != Some("host") && fact.path_hashes.is_empty() {
        errs.push(format!(
            "facts/{}: non-host fact must have non-empty path_hashes (anchor at least one file, or set \"scope\": \"host\")",
            fact.id
        ));
    }
    if let Some(valid) = ws_crates {
        for c in &fact.crates {
            if !is_valid_crate(c, valid) {
                errs.push(format!(
                    "facts/{}: crate {c:?} is not a workspace package or \"{WORKSPACE_CRATE_SENTINEL}\"",
                    fact.id
                ));
            }
        }
    }
    errs
}

fn validate_dead_end_crates(
    de: &DeadEndEntry,
    ws_crates: &BTreeSet<String>,
) -> Vec<String> {
    let mut errs = Vec::new();
    for c in &de.crates {
        if !is_valid_crate(c, ws_crates) {
            errs.push(format!(
                "dead_ends/{}: crate {c:?} is not a workspace package or \"{WORKSPACE_CRATE_SENTINEL}\"",
                de.id
            ));
        }
    }
    errs
}

// ---------------------------------------------------------------------------
// Input parsing for entries and commands (Rule 42)
// ---------------------------------------------------------------------------

struct FactAddInput(FactEntry);
struct FactDiskInput(FactEntry);
struct FactLenientDiskInput(FactEntry);
struct DeadEndAddInput(DeadEndEntry);
struct DeadEndDiskInput(DeadEndEntry);
struct BaselineAddInput(BaselineEntry);
struct BaselineDiskInput(BaselineEntry);

const FACT_FIELDS: &[&str] = &[
    "id",
    "kind",
    "crates",
    "paths",
    "symbols",
    "summary",
    "detail",
    "verified_commit",
    "verified_date",
    "path_hashes",
    "scope",
];

const DEAD_END_FIELDS: &[&str] = &[
    "id",
    "crates",
    "paths",
    "symbols",
    "tried",
    "measured_effect",
    "root_cause",
    "class",
    "commit",
    "date",
    "path_hashes",
];

const BASELINE_FIELDS: &[&str] = &[
    "id",
    "machine",
    "cores",
    "commit",
    "date",
    "workload",
    "wall_ms",
    "rss_mb",
    "breakdown",
    "floor_note",
];

impl Input for BreakdownItem {
    const FIELDS: &'static [&'static str] = &["component", "value", "unit"];

    fn parse(f: &Fields<'_>) -> Result<BreakdownItem, InputError> {
        let component = f.str("component", None)?;
        validate_non_empty(&component, &f.at("component"))?;
        let value = parse_finite_f64(f, "value", false)?;
        let unit = f.str("unit", None)?;
        validate_non_empty(&unit, &f.at("unit"))?;
        Ok(BreakdownItem { component, value, unit })
    }
}

fn parse_fact_entry(
    f: &Fields<'_>,
    strict_disk: bool,
    lenient_prune: bool,
) -> Result<FactEntry, InputError> {
    let id = f.str("id", None)?;
    validate_id(&id, &f.at("id"))?;
    let kind = if lenient_prune {
        f.one_of("kind", &["invariant", "gotcha", "howto", "fact"], None)?
    } else {
        f.one_of("kind", &FACT_KINDS, None)?
    };
    let crates_raw = if strict_disk { f.strs_required("crates")? } else { f.strs("crates")? };
    let paths_raw = if strict_disk { f.strs_required("paths")? } else { f.strs("paths")? };
    let symbols_raw = if strict_disk { f.strs_required("symbols")? } else { f.strs("symbols")? };
    let summary = f.str("summary", None)?;
    validate_non_empty(&summary, &f.at("summary"))?;
    let detail = f.str("detail", None)?;
    let verified_commit = f.str("verified_commit", None)?;
    if lenient_prune {
        validate_non_empty(&verified_commit, &f.at("verified_commit"))?;
    } else {
        validate_commit_hex(&verified_commit, &f.at("verified_commit"))?;
    }
    let verified_date = f.str("verified_date", None)?;
    validate_date(&verified_date, &f.at("verified_date"))?;
    let path_hashes = parse_path_hashes_map(f, "path_hashes", strict_disk)?;
    let scope = f.one_of_or_null("scope", &FACT_SCOPES)?;

    Ok(FactEntry {
        id,
        kind,
        crates: normalize_string_list(&crates_raw),
        paths: normalize_path_list(&paths_raw, &f.at("paths"))?,
        symbols: normalize_string_list(&symbols_raw),
        summary,
        detail,
        verified_commit,
        verified_date,
        path_hashes,
        scope,
    })
}

impl Input for FactAddInput {
    const FIELDS: &'static [&'static str] = FACT_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<FactAddInput, InputError> {
        parse_fact_entry(f, false, false).map(FactAddInput)
    }
}

impl Input for FactDiskInput {
    const FIELDS: &'static [&'static str] = FACT_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<FactDiskInput, InputError> {
        parse_fact_entry(f, true, false).map(FactDiskInput)
    }
}

impl Input for FactLenientDiskInput {
    const FIELDS: &'static [&'static str] = FACT_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<FactLenientDiskInput, InputError> {
        parse_fact_entry(f, true, true).map(FactLenientDiskInput)
    }
}

fn parse_dead_end_entry(f: &Fields<'_>, strict_disk: bool) -> Result<DeadEndEntry, InputError> {
    let id = f.str("id", None)?;
    validate_id(&id, &f.at("id"))?;
    let crates_raw = if strict_disk { f.strs_required("crates")? } else { f.strs("crates")? };
    let paths_raw = if strict_disk { f.strs_required("paths")? } else { f.strs("paths")? };
    let symbols_raw = if strict_disk { f.strs_required("symbols")? } else { f.strs("symbols")? };
    let tried = f.str("tried", None)?;
    validate_non_empty(&tried, &f.at("tried"))?;
    let measured_effect = f.str("measured_effect", None)?;
    let root_cause = f.str("root_cause", None)?;
    let class = f.str("class", None)?;
    let commit = f.str("commit", None)?;
    validate_commit_hex(&commit, &f.at("commit"))?;
    let date = f.str("date", None)?;
    validate_date(&date, &f.at("date"))?;
    let path_hashes = parse_path_hashes_map(f, "path_hashes", false)?;

    Ok(DeadEndEntry {
        id,
        crates: normalize_string_list(&crates_raw),
        paths: normalize_path_list(&paths_raw, &f.at("paths"))?,
        symbols: normalize_string_list(&symbols_raw),
        tried,
        measured_effect,
        root_cause,
        class,
        commit,
        date,
        path_hashes,
    })
}

impl Input for DeadEndAddInput {
    const FIELDS: &'static [&'static str] = DEAD_END_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<DeadEndAddInput, InputError> {
        parse_dead_end_entry(f, false).map(DeadEndAddInput)
    }
}

impl Input for DeadEndDiskInput {
    const FIELDS: &'static [&'static str] = DEAD_END_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<DeadEndDiskInput, InputError> {
        parse_dead_end_entry(f, true).map(DeadEndDiskInput)
    }
}

fn parse_baseline_entry(f: &Fields<'_>, strict_disk: bool) -> Result<BaselineEntry, InputError> {
    let id = f.str("id", None)?;
    validate_id(&id, &f.at("id"))?;
    let machine = f.str("machine", None)?;
    validate_non_empty(&machine, &f.at("machine"))?;
    let cores = parse_positive_u64(f, "cores")?;
    let commit = f.str("commit", None)?;
    validate_non_empty(&commit, &f.at("commit"))?;
    let date = f.str("date", None)?;
    validate_date(&date, &f.at("date"))?;
    let workload = f.str("workload", None)?;
    validate_non_empty(&workload, &f.at("workload"))?;
    let wall_ms = parse_finite_f64(f, "wall_ms", true)?;
    let rss_mb = parse_finite_f64(f, "rss_mb", true)?;
    let breakdown = f.objects::<BreakdownItem>("breakdown", strict_disk)?;
    let floor_note = f.str("floor_note", None)?;

    Ok(BaselineEntry {
        id,
        machine,
        cores,
        commit,
        date,
        workload,
        wall_ms,
        rss_mb,
        breakdown,
        floor_note,
    })
}

impl Input for BaselineAddInput {
    const FIELDS: &'static [&'static str] = BASELINE_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<BaselineAddInput, InputError> {
        parse_baseline_entry(f, false).map(BaselineAddInput)
    }
}

impl Input for BaselineDiskInput {
    const FIELDS: &'static [&'static str] = BASELINE_FIELDS;

    fn parse(f: &Fields<'_>) -> Result<BaselineDiskInput, InputError> {
        parse_baseline_entry(f, true).map(BaselineDiskInput)
    }
}

impl Input for QueryArgs {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "root",
        "paths",
        "crates",
        "symbols",
        "text",
        "tables",
        "include_stale",
        "budget_tokens",
        "limit",
        "format",
    ];

    fn parse(f: &Fields<'_>) -> Result<QueryArgs, InputError> {
        let _ = f.one_of("command", &["query"], None)?;
        let root = f.str("root", Some("."))?;
        validate_non_empty(&root, &f.at("root"))?;
        let paths = f.strs("paths")?;
        let crates = f.strs("crates")?;
        let symbols = f.strs("symbols")?;
        let text = f.str_or_null("text")?;
        let table_names = f.ones_of("tables", &ALL_TABLES, &ALL_TABLES)?;
        if table_names.is_empty() {
            return Err(InputError(format!("{} must name at least one table", f.at("tables"))));
        }
        let mut tables = Vec::with_capacity(ALL_TABLES.len());
        for name in &table_names {
            let Some(kind) = TableKind::from_name(name) else {
                return Err(InputError(format!("unknown table {name:?}")));
            };
            if !tables.contains(&kind) {
                tables.push(kind);
            }
        }
        let include_stale = f.bool("include_stale", Some(false))?;
        let budget_raw = f.int("budget_tokens", Some(DEFAULT_BUDGET_TOKENS))?;
        if !(1..=MAX_BUDGET_TOKENS).contains(&budget_raw) {
            return Err(InputError(format!(
                "{} must be in 1..={MAX_BUDGET_TOKENS}, not {budget_raw}",
                f.at("budget_tokens")
            )));
        }
        let budget_tokens = usize::try_from(budget_raw)
            .map_err(|e| InputError(format!("{} out of range: {budget_raw}: {e}", f.at("budget_tokens"))))?;
        let limit_raw = f.int("limit", Some(DEFAULT_QUERY_LIMIT))?;
        if !(1..=MAX_QUERY_LIMIT).contains(&limit_raw) {
            return Err(InputError(format!(
                "{} must be in 1..={MAX_QUERY_LIMIT}, not {limit_raw}",
                f.at("limit")
            )));
        }
        let limit = usize::try_from(limit_raw)
            .map_err(|e| InputError(format!("{} out of range: {limit_raw}: {e}", f.at("limit"))))?;
        let format_str = f.one_of("format", &QUERY_FORMATS, Some("tab"))?;
        let format = match format_str.as_str() {
            "tab" => QueryFormat::Tab,
            "text" => QueryFormat::Text,
            "json" => QueryFormat::Json,
            other => return Err(InputError(format!("unknown format {other:?}"))),
        };
        Ok(QueryArgs {
            root,
            paths,
            crates,
            symbols,
            text,
            tables,
            include_stale,
            budget_tokens,
            limit,
            format,
        })
    }
}

impl Input for AddArgs {
    const FIELDS: &'static [&'static str] = &["command", "root", "table", "entry", "overwrite"];

    fn parse(f: &Fields<'_>) -> Result<AddArgs, InputError> {
        let _ = f.one_of("command", &["add"], None)?;
        let root = f.str("root", Some("."))?;
        validate_non_empty(&root, &f.at("root"))?;
        let table_str = f.one_of("table", &ALL_TABLES, None)?;
        let Some(table) = TableKind::from_name(&table_str) else {
            return Err(InputError(format!("unknown table {table_str:?}")));
        };
        let Some(entry_val) = f.get("entry") else {
            return Err(InputError(format!("field {} is required", f.at("entry"))));
        };
        let entry = match table {
            TableKind::Facts => {
                TableEntry::Fact(input::of::<FactAddInput>(entry_val, &f.at("entry"))?.0)
            }
            TableKind::DeadEnds => {
                TableEntry::DeadEnd(input::of::<DeadEndAddInput>(entry_val, &f.at("entry"))?.0)
            }
            TableKind::Baselines => {
                TableEntry::Baseline(input::of::<BaselineAddInput>(entry_val, &f.at("entry"))?.0)
            }
        };
        let overwrite = f.bool("overwrite", Some(false))?;
        Ok(AddArgs { root, entry, overwrite })
    }
}

impl Input for RefreshArgs {
    const FIELDS: &'static [&'static str] = &["command", "root", "id", "ids", "commit", "date"];

    fn parse(f: &Fields<'_>) -> Result<RefreshArgs, InputError> {
        let _ = f.one_of("command", &["refresh"], None)?;
        let root = f.str("root", Some("."))?;
        validate_non_empty(&root, &f.at("root"))?;
        let id = f.str_or_null("id")?;
        if let Some(ref single) = id {
            validate_id(single, &f.at("id"))?;
        }
        let ids_raw = f.strs("ids")?;
        let mut ids = Vec::new();
        let mut seen = BTreeSet::new();
        for (idx, item) in ids_raw.into_iter().enumerate() {
            validate_id(&item, &format!("{}[{idx}]", f.at("ids")))?;
            if seen.insert(item.clone()) {
                ids.push(item);
            }
        }
        if id.is_some() && !ids.is_empty() {
            return Err(InputError("specify either id or ids, not both".to_owned()));
        }
        if id.is_none() && ids.is_empty() {
            return Err(InputError("one of id or ids is required".to_owned()));
        }
        let commit = f.str_or_null("commit")?;
        if let Some(ref c) = commit {
            validate_commit_hex(c, &f.at("commit"))?;
        }
        let date = f.str_or_null("date")?;
        if let Some(ref d) = date {
            validate_date(d, &f.at("date"))?;
        }
        Ok(RefreshArgs { root, id, ids, commit, date })
    }
}

impl Input for CheckArgs {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "root",
        "fail_on_stale",
        "max_stale",
        "max_facts_bytes",
        "strict_crates",
    ];

    fn parse(f: &Fields<'_>) -> Result<CheckArgs, InputError> {
        let _ = f.one_of("command", &["check"], None)?;
        let root = f.str("root", Some("."))?;
        validate_non_empty(&root, &f.at("root"))?;
        let fail_on_stale = f.bool("fail_on_stale", Some(false))?;
        let max_stale = parse_opt_u64(f, "max_stale", None)?;
        let max_facts_bytes = parse_opt_u64(f, "max_facts_bytes", Some(DEFAULT_MAX_FACTS_BYTES))?;
        let strict_crates = f.bool("strict_crates", Some(true))?;
        Ok(CheckArgs { root, fail_on_stale, max_stale, max_facts_bytes, strict_crates })
    }
}

impl Input for PruneArgs {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "root",
        "drop_missing",
        "drop_changed",
        "drop_migrated",
        "clean_crates",
        "dry_run",
    ];

    fn parse(f: &Fields<'_>) -> Result<PruneArgs, InputError> {
        let _ = f.one_of("command", &["prune"], None)?;
        let root = f.str("root", Some("."))?;
        validate_non_empty(&root, &f.at("root"))?;
        let drop_missing = f.bool("drop_missing", Some(true))?;
        let drop_changed = f.bool("drop_changed", Some(false))?;
        let drop_migrated = f.bool("drop_migrated", Some(true))?;
        let clean_crates = f.bool("clean_crates", Some(true))?;
        let dry_run = f.bool("dry_run", Some(true))?;
        Ok(PruneArgs { root, drop_missing, drop_changed, drop_migrated, clean_crates, dry_run })
    }
}

fn parse_command_value(value: &Value) -> Result<Command, InputError> {
    let Value::Map(obj) = value else {
        return Err(InputError(format!(
            "the input is a JSON object, not {}",
            json::to_string(value)
        )));
    };
    let Some(cmd_val) = obj.get("command") else {
        return Err(InputError("field command is required".to_owned()));
    };
    let Some(cmd) = cmd_val.as_str() else {
        return Err(InputError(format!(
            "command must be a string, not {}",
            json::to_string(cmd_val)
        )));
    };
    match cmd {
        "query" => input::of::<QueryArgs>(value, "").map(|a| Command::Query(Box::new(a))),
        "add" => input::of::<AddArgs>(value, "").map(|a| Command::Add(Box::new(a))),
        "refresh" => input::of::<RefreshArgs>(value, "").map(Command::Refresh),
        "check" => input::of::<CheckArgs>(value, "").map(Command::Check),
        "prune" => input::of::<PruneArgs>(value, "").map(Command::Prune),
        _ => Err(InputError(format!(
            "command is one of {}, not {cmd:?}",
            COMMANDS.join(", ")
        ))),
    }
}

// ---------------------------------------------------------------------------
// Canonical JSON serialization (sorted keys, 1-line JSON, Rule 25)
// ---------------------------------------------------------------------------

fn string_array(items: &[String]) -> Value {
    json::of(items)
}

fn sorted_object(fields: BTreeMap<&str, Value>) -> Value {
    json::object(fields)
}

/// A float as the tables hold it. blaze-json writes it as Rust's `{:?}`, the bytes the old
/// writer (ryu) wrote for every float but `1e-5 <= |x| < 1e-4` (`1e-5` against `0.00001`).
fn finite_json_number(value: f64, label: &str) -> Result<Value, String> {
    if !value.is_finite() {
        return Err(format!("{label} is not representable in JSON: {value}"));
    }
    Ok(Value::Float(value))
}

fn fact_to_value(entry: &FactEntry) -> Value {
    let hashes = json::object(entry.path_hashes.iter().map(|(k, v)| (k, json::text(v))));
    let mut fields = BTreeMap::new();
    fields.insert("crates", string_array(&entry.crates));
    fields.insert("detail", json::text(&entry.detail));
    fields.insert("id", json::text(&entry.id));
    fields.insert("kind", json::text(&entry.kind));
    fields.insert("path_hashes", hashes);
    fields.insert("paths", string_array(&entry.paths));
    if let Some(ref scope) = entry.scope {
        fields.insert("scope", json::text(scope));
    }
    fields.insert("summary", json::text(&entry.summary));
    fields.insert("symbols", string_array(&entry.symbols));
    fields.insert("verified_commit", json::text(&entry.verified_commit));
    fields.insert("verified_date", json::text(&entry.verified_date));
    sorted_object(fields)
}

fn dead_end_to_value(entry: &DeadEndEntry) -> Value {
    let mut fields = BTreeMap::new();
    fields.insert("class", json::text(&entry.class));
    fields.insert("commit", json::text(&entry.commit));
    fields.insert("crates", string_array(&entry.crates));
    fields.insert("date", json::text(&entry.date));
    fields.insert("id", json::text(&entry.id));
    fields.insert("measured_effect", json::text(&entry.measured_effect));
    if !entry.path_hashes.is_empty() {
        let hashes = json::object(entry.path_hashes.iter().map(|(k, v)| (k, json::text(v))));
        fields.insert("path_hashes", hashes);
    }
    fields.insert("paths", string_array(&entry.paths));
    fields.insert("root_cause", json::text(&entry.root_cause));
    fields.insert("symbols", string_array(&entry.symbols));
    fields.insert("tried", json::text(&entry.tried));
    sorted_object(fields)
}

fn baseline_to_value(entry: &BaselineEntry) -> Result<Value, String> {
    let mut breakdown = Vec::new();
    for item in &entry.breakdown {
        let mut item_fields = BTreeMap::new();
        item_fields.insert("component", json::text(&item.component));
        item_fields.insert("unit", json::text(&item.unit));
        item_fields.insert("value", finite_json_number(item.value, "breakdown.value")?);
        breakdown.push(sorted_object(item_fields));
    }
    let mut fields = BTreeMap::new();
    fields.insert("breakdown", json::list(breakdown));
    fields.insert("commit", json::text(&entry.commit));
    fields.insert("cores", json::of(&entry.cores));
    fields.insert("date", json::text(&entry.date));
    fields.insert("floor_note", json::text(&entry.floor_note));
    fields.insert("id", json::text(&entry.id));
    fields.insert("machine", json::text(&entry.machine));
    fields.insert("rss_mb", finite_json_number(entry.rss_mb, "rss_mb")?);
    fields.insert("wall_ms", finite_json_number(entry.wall_ms, "wall_ms")?);
    fields.insert("workload", json::text(&entry.workload));
    Ok(sorted_object(fields))
}

fn entry_to_value(entry: &TableEntry) -> Result<Value, String> {
    match entry {
        TableEntry::Fact(e) => Ok(fact_to_value(e)),
        TableEntry::DeadEnd(e) => Ok(dead_end_to_value(e)),
        TableEntry::Baseline(e) => baseline_to_value(e),
    }
}

fn encode_jsonl_lines(values: &[Value]) -> String {
    let mut out = String::new();
    for val in values {
        out.push_str(&json::to_string(val));
        out.push('\n');
    }
    out
}

// ---------------------------------------------------------------------------
// SHA-256 content anchoring & staleness verification
// ---------------------------------------------------------------------------

fn sha256_hex(bytes: &[u8]) -> String {
    blaze_hex::Hex(&blaze_sha256::digest(bytes)).to_string()
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DiskHash {
    Missing,
    Hash(String),
}

fn resolve_anchor(root: &Path, relative: &str) -> Result<Option<PathBuf>, String> {
    let base = std::fs::canonicalize(root)
        .map_err(|e| format!("resolving KB root '{}': {e}", root.display()))?;
    let path = base.join(relative);
    match std::fs::canonicalize(&path) {
        Ok(full) if full.starts_with(&base) => Ok(Some(full)),
        Ok(full) => Err(format!(
            "anchor '{relative}' resolves to '{}' outside '{}'", full.display(), base.display()
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("resolving anchor '{}': {e}", path.display())),
    }
}

fn read_disk_hash_cached(
    root: &Path,
    rel_path: &str,
    cache: &mut BTreeMap<String, DiskHash>,
) -> DiskHash {
    if let Some(hit) = cache.get(rel_path) {
        return hit.clone();
    }
    let Some(full) = resolve_anchor(root, rel_path).unwrap_or_else(|e| fail(SCRIPT, &e)) else {
        cache.insert(rel_path.to_owned(), DiskHash::Missing);
        return DiskHash::Missing;
    };
    let state = match std::fs::metadata(&full) {
        Ok(meta) if meta.is_file() => match std::fs::read(&full) {
            Ok(bytes) => DiskHash::Hash(sha256_hex(&bytes)),
            Err(e) => fail(SCRIPT, &format!("reading {}: {e}", full.display())),
        },
        Ok(_) => DiskHash::Missing,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => DiskHash::Missing,
        Err(e) => fail(SCRIPT, &format!("inspecting {}: {e}", full.display())),
    };
    cache.insert(rel_path.to_owned(), state.clone());
    state
}

fn compute_path_hashes(
    root: &Path,
    paths: &[String],
) -> Result<BTreeMap<String, String>, String> {
    let mut hashes = BTreeMap::new();
    for rel in paths {
        let norm = normalize_rel_path(rel)?;
        let full = resolve_anchor(root, &norm)?.ok_or_else(|| {
            format!("anchored path '{norm}' does not exist under '{}'", root.display())
        })?;
        let meta = std::fs::metadata(&full).map_err(|e| {
            format!(
                "anchored path '{norm}' does not exist under '{}': {e}",
                root.display()
            )
        })?;
        if meta.is_file() {
            let bytes = std::fs::read(&full)
                .map_err(|e| format!("failed to read anchored file '{norm}': {e}"))?;
            hashes.insert(norm, sha256_hex(&bytes));
        } else if meta.is_dir() {
            // Directory anchors verify existence without hashing directory entries.
        } else {
            return Err(format!(
                "anchored path '{norm}' under '{}' is neither a regular file nor a directory",
                root.display()
            ));
        }
    }
    Ok(hashes)
}

fn fact_staleness_tags(
    root: &Path,
    fact: &FactEntry,
    cache: &mut BTreeMap<String, DiskHash>,
) -> Vec<String> {
    let mut tags = Vec::new();
    for (rel_path, expected) in &fact.path_hashes {
        match read_disk_hash_cached(root, rel_path, cache) {
            DiskHash::Missing => {
                tags.push(format!("[STALE: missing {rel_path}]"));
            }
            DiskHash::Hash(actual) if actual != *expected => {
                tags.push(format!(
                    "[STALE: changed {rel_path} since {}]",
                    fact.verified_commit
                ));
            }
            DiskHash::Hash(_) => {}
        }
    }
    tags
}

fn dead_end_review_tags(
    root: &Path,
    de: &DeadEndEntry,
    cache: &mut BTreeMap<String, DiskHash>,
) -> Vec<String> {
    let mut tags = Vec::new();
    for (rel_path, expected) in &de.path_hashes {
        match read_disk_hash_cached(root, rel_path, cache) {
            DiskHash::Missing => {
                tags.push(format!("[REVIEW: anchored file changed] (missing {rel_path})"));
            }
            DiskHash::Hash(actual) if actual != *expected => {
                tags.push(format!("[REVIEW: anchored file changed] ({rel_path})"));
            }
            DiskHash::Hash(_) => {}
        }
    }
    tags
}

// ---------------------------------------------------------------------------
// JSONL table I/O (atomic writes, strict validation)
// ---------------------------------------------------------------------------

fn write_atomic(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
    }
    atomic::write(path, content.as_bytes()).map_err(|err| format!("writing {}: {err}", path.display()))
}

struct LoadedTable<T> {
    entries: Vec<T>,
    errors: Vec<String>,
    existed: bool,
}

fn load_jsonl_table<T>(
    path: &Path,
    table_name: &str,
    parse_entry: impl Fn(&Value) -> Result<T, InputError>,
    id_of: impl Fn(&T) -> &str,
) -> LoadedTable<T> {
    let text = match std::fs::read_to_string(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return LoadedTable { entries: Vec::new(), errors: Vec::new(), existed: false };
        }
        Ok(t) => t,
        Err(err) => {
            return LoadedTable {
                entries: Vec::new(),
                errors: vec![format!("{table_name}: failed to read {}: {err}", path.display())],
                existed: true,
            };
        }
    };

    let mut entries = Vec::new();
    let mut errors = Vec::new();
    let mut seen_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut prev_id: Option<String> = None;

    for (idx, line) in text.lines().enumerate() {
        let line_no = idx + 1;
        if line.trim().is_empty() {
            errors.push(format!("{table_name}:{line_no}: empty line is not allowed in JSONL"));
            continue;
        }
        // Strict (blaze-json): a repeated key or an integer past u64 is refused here.
        let value = match json::parse(line) {
            Ok(v) => v,
            Err(err) => {
                errors.push(format!("{table_name}:{line_no}: invalid JSON: {err}"));
                continue;
            }
        };
        let entry = match parse_entry(&value) {
            Ok(e) => e,
            Err(InputError(msg)) => {
                errors.push(format!("{table_name}:{line_no}: schema error: {msg}"));
                continue;
            }
        };
        let id = id_of(&entry).to_owned();
        if let Some(first_line) = seen_ids.get(&id) {
            errors.push(format!(
                "{table_name}:{line_no}: duplicate id {id:?} (first seen at line {first_line})"
            ));
        } else {
            seen_ids.insert(id.clone(), line_no);
        }
        if let Some(prev) = prev_id.as_ref().filter(|prev| id.as_str() < prev.as_str())
        {
            errors.push(format!(
                "{table_name}:{line_no}: unsorted id {id:?} appears after {prev:?}"
            ));
        }
        prev_id = Some(id);
        entries.push(entry);
    }

    LoadedTable { entries, errors, existed: true }
}

fn load_facts(root: &Path) -> LoadedTable<FactEntry> {
    load_jsonl_table(
        &TableKind::Facts.path_under(root),
        "facts.jsonl",
        |v| input::of::<FactDiskInput>(v, "").map(|it| it.0),
        |e| &e.id,
    )
}

fn load_facts_lenient(root: &Path) -> LoadedTable<FactEntry> {
    load_jsonl_table(
        &TableKind::Facts.path_under(root),
        "facts.jsonl",
        |v| input::of::<FactLenientDiskInput>(v, "").map(|it| it.0),
        |e| &e.id,
    )
}

fn load_dead_ends(root: &Path) -> LoadedTable<DeadEndEntry> {
    load_jsonl_table(
        &TableKind::DeadEnds.path_under(root),
        "dead_ends.jsonl",
        |v| input::of::<DeadEndDiskInput>(v, "").map(|it| it.0),
        |e| &e.id,
    )
}

fn load_baselines(root: &Path) -> LoadedTable<BaselineEntry> {
    load_jsonl_table(
        &TableKind::Baselines.path_under(root),
        "baselines.jsonl",
        |v| input::of::<BaselineDiskInput>(v, "").map(|it| it.0),
        |e| &e.id,
    )
}

fn save_facts(root: &Path, entries: &mut [FactEntry]) -> Result<(), String> {
    entries.sort_by(|a, b| a.id.cmp(&b.id));
    let values: Vec<Value> = entries.iter().map(fact_to_value).collect();
    let content = encode_jsonl_lines(&values);
    write_atomic(&TableKind::Facts.path_under(root), &content)
}

fn save_dead_ends(root: &Path, entries: &mut [DeadEndEntry]) -> Result<(), String> {
    entries.sort_by(|a, b| a.id.cmp(&b.id));
    let values: Vec<Value> = entries.iter().map(dead_end_to_value).collect();
    let content = encode_jsonl_lines(&values);
    write_atomic(&TableKind::DeadEnds.path_under(root), &content)
}

fn save_baselines(root: &Path, entries: &mut [BaselineEntry]) -> Result<(), String> {
    entries.sort_by(|a, b| a.id.cmp(&b.id));
    let mut values = Vec::new();
    for entry in entries.iter() {
        values.push(baseline_to_value(entry)?);
    }
    let content = encode_jsonl_lines(&values);
    write_atomic(&TableKind::Baselines.path_under(root), &content)
}

// ---------------------------------------------------------------------------
// Query engine (ranking + identifier-aware BM25 + staleness + budgeting)
// ---------------------------------------------------------------------------

fn normalize_query_path(raw: &str) -> String {
    let mut s = raw.trim();
    while let Some(rest) = s.strip_prefix("./") {
        s = rest;
    }
    s.trim_end_matches('/').to_owned()
}

fn is_path_prefix(prefix: &str, full: &str) -> bool {
    !prefix.is_empty() && full.strip_prefix(prefix).is_some_and(|rest| rest.starts_with('/'))
}

fn normalize_crate_key(raw: &str) -> String {
    raw.trim().to_ascii_lowercase().replace('_', "-")
}

fn symbol_matches(query_sym_lower: &str, entry_sym: &str) -> bool {
    let entry_lower = entry_sym.to_ascii_lowercase();
    if entry_lower == query_sym_lower {
        return true;
    }
    let suffix = format!("::{query_sym_lower}");
    if entry_lower.ends_with(&suffix) {
        return true;
    }
    let reverse_suffix = format!("::{entry_lower}");
    if query_sym_lower.ends_with(&reverse_suffix) {
        return true;
    }
    entry_lower.contains(query_sym_lower)
}

fn push_camel_tokens(chunk: &str, out: &mut Vec<String>) {
    let mut chars = chunk.chars().peekable();
    let Some(mut prev) = chars.next() else { return };
    let mut part = String::new();
    part.push(prev.to_ascii_lowercase());
    let before = out.len();
    while let Some(curr) = chars.next() {
        let boundary = (prev.is_ascii_lowercase() && curr.is_ascii_uppercase())
            || (prev.is_ascii_digit() && curr.is_ascii_uppercase())
            || (prev.is_ascii_uppercase()
                && curr.is_ascii_uppercase()
                && chars.peek().is_some_and(|n| n.is_ascii_lowercase()));
        if boundary {
            out.push(std::mem::take(&mut part));
        }
        part.push(curr.to_ascii_lowercase());
        prev = curr;
    }
    let split = out.len() != before;
    out.push(part);
    if split {
        out.push(chunk.to_ascii_lowercase());
    }
}

fn tokenize_identifiers(text: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut chunk = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            chunk.push(ch);
        } else if !chunk.is_empty() {
            push_camel_tokens(&chunk, &mut tokens);
            chunk.clear();
        }
    }
    if !chunk.is_empty() {
        push_camel_tokens(&chunk, &mut tokens);
    }
    tokens
}

fn tokenize_query_text(text: Option<&str>) -> Vec<String> {
    let Some(raw) = text else { return Vec::new() };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for tok in tokenize_identifiers(raw) {
        if seen.insert(tok.clone()) {
            out.push(tok);
        }
    }
    out
}

fn entry_searchable_text(entry: &TableEntry) -> String {
    let mut buf = String::new();
    match entry {
        TableEntry::Fact(f) => {
            buf.push_str(&f.id);
            buf.push(' ');
            buf.push_str(&f.kind);
            buf.push(' ');
            buf.push_str(&f.summary);
            buf.push(' ');
            buf.push_str(&f.detail);
            for item in f.crates.iter().chain(f.paths.iter()).chain(f.symbols.iter()) {
                buf.push(' ');
                buf.push_str(item);
            }
        }
        TableEntry::DeadEnd(d) => {
            buf.push_str(&d.id);
            buf.push(' ');
            buf.push_str(&d.tried);
            buf.push(' ');
            buf.push_str(&d.measured_effect);
            buf.push(' ');
            buf.push_str(&d.root_cause);
            buf.push(' ');
            buf.push_str(&d.class);
            for item in d.crates.iter().chain(d.paths.iter()).chain(d.symbols.iter()) {
                buf.push(' ');
                buf.push_str(item);
            }
        }
        TableEntry::Baseline(b) => {
            buf.push_str(&b.id);
            buf.push(' ');
            buf.push_str(&b.machine);
            buf.push(' ');
            buf.push_str(&b.workload);
            buf.push(' ');
            buf.push_str(&b.floor_note);
            buf.push(' ');
            buf.push_str(&b.commit);
            for item in &b.breakdown {
                buf.push(' ');
                buf.push_str(&item.component);
            }
        }
    }
    buf
}

struct Bm25Doc {
    tf: BTreeMap<String, f64>,
    len: f64,
}

struct Bm25Corpus {
    docs: Vec<Bm25Doc>,
    df: BTreeMap<String, f64>,
    doc_count: f64,
    avgdl: f64,
}

impl Bm25Corpus {
    fn build(entries: &[TableEntry]) -> Result<Bm25Corpus, String> {
        // Both frequency counts are bounded by the corpus totals. Stop before
        // adding a unit would lose precision in the scoring representation.
        const MAX_EXACT_COUNT: f64 = 9_007_199_254_740_992.0;
        let mut docs = Vec::new();
        let mut df = BTreeMap::new();
        let mut doc_count = 0.0f64;
        let mut total_len = 0.0f64;
        for entry in entries {
            if doc_count == MAX_EXACT_COUNT {
                return Err("BM25 document count exceeds exact range".to_owned());
            }
            doc_count += 1.0;
            let text = entry_searchable_text(entry);
            let mut len = 0.0;
            let mut tf = BTreeMap::new();
            for tok in tokenize_identifiers(&text) {
                if total_len == MAX_EXACT_COUNT {
                    return Err("BM25 token count exceeds exact range".to_owned());
                }
                total_len += 1.0;
                len += 1.0;
                *tf.entry(tok).or_insert(0.0) += 1.0;
            }
            for term in tf.keys() {
                *df.entry(term.clone()).or_insert(0.0) += 1.0;
            }
            docs.push(Bm25Doc { tf, len });
        }
        let avgdl = if docs.is_empty() {
            1.0
        } else {
            (total_len / doc_count).max(1.0)
        };
        Ok(Bm25Corpus { docs, df, doc_count, avgdl })
    }

    fn score(&self, doc: &Bm25Doc, query_terms: &[String]) -> f64 {
        if query_terms.is_empty() || self.docs.is_empty() {
            return 0.0;
        }
        let n = self.doc_count;
        let dl = doc.len;
        let mut sum = 0.0f64;
        for term in query_terms {
            let Some(&tf) = doc.tf.get(term) else {
                continue;
            };
            let df_raw = self.df.get(term).copied().unwrap_or(0.0);
            let idf = ((n - df_raw + 0.5) / (df_raw + 0.5) + 1.0).ln();
            let num = tf * (BM25_K1 + 1.0);
            let denom = tf + BM25_K1 * (1.0 - BM25_B + BM25_B * (dl / self.avgdl));
            sum += idf * (num / denom);
        }
        sum
    }
}

fn score_path_list(query_paths: &[String], entry_paths: &[String]) -> f64 {
    let mut total = 0.0f64;
    for qp in query_paths {
        let mut best = 0.0f64;
        for ep in entry_paths {
            if qp == ep {
                best = best.max(SCORE_EXACT_PATH);
            } else if is_path_prefix(qp, ep) || is_path_prefix(ep, qp) {
                best = best.max(SCORE_PREFIX_PATH);
            }
        }
        total += best;
    }
    total
}

fn score_crate_list(query_crates: &[String], entry_crates: &[String]) -> f64 {
    let mut total = 0.0f64;
    for qc in query_crates {
        if entry_crates.iter().any(|ec| normalize_crate_key(ec) == *qc) {
            total += SCORE_CRATE;
        }
    }
    total
}

fn score_symbol_list(query_symbols: &[String], entry_symbols: &[String]) -> f64 {
    let mut total = 0.0f64;
    for qs in query_symbols {
        if entry_symbols.iter().any(|es| symbol_matches(qs, es)) {
            total += SCORE_SYMBOL;
        }
    }
    total
}

fn score_entry(
    entry: &TableEntry,
    doc: &Bm25Doc,
    corpus: &Bm25Corpus,
    query_paths: &[String],
    query_crates: &[String],
    query_symbols: &[String],
    query_tokens: &[String],
) -> f64 {
    let mut score = 0.0f64;
    match entry {
        TableEntry::Fact(f) => {
            score += score_path_list(query_paths, &f.paths);
            score += score_crate_list(query_crates, &f.crates);
            score += score_symbol_list(query_symbols, &f.symbols);
        }
        TableEntry::DeadEnd(d) => {
            score += score_path_list(query_paths, &d.paths);
            score += score_crate_list(query_crates, &d.crates);
            score += score_symbol_list(query_symbols, &d.symbols);
        }
        TableEntry::Baseline(b) => {
            let workload_norm = normalize_crate_key(&b.workload);
            for qc in query_crates {
                if workload_norm == *qc {
                    score += SCORE_CRATE;
                }
            }
        }
    }
    if !query_tokens.is_empty() {
        score += corpus.score(doc, query_tokens);
    }
    score
}

#[derive(Debug, Clone)]
struct QueryHit {
    score: f64,
    is_stale_fact: bool,
    stale: Vec<String>,
    entry: TableEntry,
}

#[derive(Debug, Clone)]
struct QueryResult {
    total_scanned: usize,
    total_matched: usize,
    truncated_by_budget: bool,
    budget_tokens: usize,
    hits: Vec<QueryHit>,
}

fn approx_tokens(text: &str) -> usize {
    text.len() / 4 + usize::from(text.len() % 4 != 0)
}

fn sanitize_tsv_cell(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\t' | '\n' | '\r' => out.push(' '),
            other => out.push(other),
        }
    }
    out
}

fn render_hit_tab(hit: &QueryHit) -> String {
    let table = hit.entry.table().as_str();
    let status = if hit.stale.is_empty() { "fresh".to_owned() } else { hit.stale.join("; ") };
    let score = format!("{:.2}", hit.score);
    match &hit.entry {
        TableEntry::Fact(f) => {
            let crates = if f.crates.is_empty() { "-".to_owned() } else { f.crates.join(",") };
            let paths = if f.paths.is_empty() { "-".to_owned() } else { f.paths.join(",") };
            format!(
                "{table}\t{}\t{}\t{score}\t{}\t{}\t{}\t{}\t{}\n",
                sanitize_tsv_cell(&f.kind),
                sanitize_tsv_cell(&f.id),
                sanitize_tsv_cell(&status),
                sanitize_tsv_cell(&crates),
                sanitize_tsv_cell(&paths),
                sanitize_tsv_cell(&f.summary),
                sanitize_tsv_cell(&f.detail),
            )
        }
        TableEntry::DeadEnd(d) => {
            let crates = if d.crates.is_empty() { "-".to_owned() } else { d.crates.join(",") };
            let paths = if d.paths.is_empty() { "-".to_owned() } else { d.paths.join(",") };
            let detail = format!("effect: {} | cause: {}", d.measured_effect, d.root_cause);
            format!(
                "{table}\tdead_end\t{}\t{score}\t{}\t{}\t{}\t{}\t{}\n",
                sanitize_tsv_cell(&d.id),
                sanitize_tsv_cell(&status),
                sanitize_tsv_cell(&crates),
                sanitize_tsv_cell(&paths),
                sanitize_tsv_cell(&d.tried),
                sanitize_tsv_cell(&detail),
            )
        }
        TableEntry::Baseline(b) => {
            let summary = format!(
                "{} | {} ({}c) | {:.2}ms | {:.2}MB",
                b.workload, b.machine, b.cores, b.wall_ms, b.rss_mb
            );
            format!(
                "{table}\tbaseline\t{}\t{score}\t{}\t{}\t-\t{}\t{}\n",
                sanitize_tsv_cell(&b.id),
                sanitize_tsv_cell(&status),
                sanitize_tsv_cell(&b.workload),
                sanitize_tsv_cell(&summary),
                sanitize_tsv_cell(&b.floor_note),
            )
        }
    }
}

fn push_fmt_line(out: &mut String, args: core::fmt::Arguments<'_>) {
    if out.write_fmt(args).is_ok() {
        out.push('\n');
    }
}

fn format_meta_line(crates: &[String], paths: &[String], symbols: &[String]) -> Option<String> {
    let mut parts = Vec::new();
    if !crates.is_empty() {
        parts.push(format!("crates: {}", crates.join(", ")));
    }
    if !paths.is_empty() {
        parts.push(format!("paths: {}", paths.join(", ")));
    }
    if !symbols.is_empty() {
        parts.push(format!("symbols: {}", symbols.join(", ")));
    }
    if parts.is_empty() { None } else { Some(parts.join(" | ")) }
}

fn render_hit_text(hit: &QueryHit) -> String {
    let mut out = String::new();
    out.push('\n');
    match &hit.entry {
        TableEntry::Fact(f) => {
            if hit.stale.is_empty() {
                push_fmt_line(
                    &mut out,
                    format_args!("[fact:{}] {} (score={:.2})", f.kind, f.id, hit.score),
                );
            } else {
                push_fmt_line(
                    &mut out,
                    format_args!(
                        "[fact:{}] {} (score={:.2}) {}",
                        f.kind,
                        f.id,
                        hit.score,
                        hit.stale.join(" ")
                    ),
                );
            }
            push_fmt_line(&mut out, format_args!("  summary: {}", f.summary));
            if !f.detail.is_empty() {
                push_fmt_line(&mut out, format_args!("  detail: {}", f.detail));
            }
            if let Some(meta) = format_meta_line(&f.crates, &f.paths, &f.symbols) {
                push_fmt_line(&mut out, format_args!("  {meta}"));
            }
            push_fmt_line(
                &mut out,
                format_args!("  verified: {} ({})", f.verified_commit, f.verified_date),
            );
        }
        TableEntry::DeadEnd(d) => {
            if hit.stale.is_empty() {
                push_fmt_line(
                    &mut out,
                    format_args!("[dead_end] {} (score={:.2})", d.id, hit.score),
                );
            } else {
                push_fmt_line(
                    &mut out,
                    format_args!(
                        "[dead_end] {} (score={:.2}) {}",
                        d.id,
                        hit.score,
                        hit.stale.join(" ")
                    ),
                );
            }
            push_fmt_line(&mut out, format_args!("  tried: {}", d.tried));
            if !d.measured_effect.is_empty() {
                push_fmt_line(&mut out, format_args!("  effect: {}", d.measured_effect));
            }
            if !d.root_cause.is_empty() {
                push_fmt_line(&mut out, format_args!("  cause: {}", d.root_cause));
            }
            if !d.class.is_empty() {
                push_fmt_line(&mut out, format_args!("  class: {}", d.class));
            }
            if let Some(meta) = format_meta_line(&d.crates, &d.paths, &d.symbols) {
                push_fmt_line(&mut out, format_args!("  {meta}"));
            }
            push_fmt_line(&mut out, format_args!("  commit: {} ({})", d.commit, d.date));
        }
        TableEntry::Baseline(b) => {
            push_fmt_line(
                &mut out,
                format_args!("[baseline] {} (score={:.2})", b.id, hit.score),
            );
            push_fmt_line(
                &mut out,
                format_args!(
                    "  workload: {} | machine: {} ({} cores) | wall: {:.2} ms | rss: {:.2} MB",
                    b.workload, b.machine, b.cores, b.wall_ms, b.rss_mb
                ),
            );
            if !b.breakdown.is_empty() {
                let parts: Vec<String> = b
                    .breakdown
                    .iter()
                    .map(|item| format!("{}={}{}", item.component, item.value, item.unit))
                    .collect();
                push_fmt_line(&mut out, format_args!("  breakdown: {}", parts.join(", ")));
            }
            if !b.floor_note.is_empty() {
                push_fmt_line(&mut out, format_args!("  floor_note: {}", b.floor_note));
            }
            push_fmt_line(&mut out, format_args!("  commit: {} ({})", b.commit, b.date));
        }
    }
    out
}

fn estimate_hit_tokens(hit: &QueryHit, format: QueryFormat) -> usize {
    match format {
        QueryFormat::Tab => approx_tokens(&render_hit_tab(hit)),
        QueryFormat::Text => approx_tokens(&render_hit_text(hit)),
        QueryFormat::Json => {
            let rendered = entry_to_value(&hit.entry)
                .map(|v| json::to_string(&v))
                .unwrap_or_default();
            approx_tokens(&rendered)
        }
    }
}

fn run_query(args: &QueryArgs) -> Result<QueryResult, String> {
    let root = Path::new(&args.root);
    let mut candidates: Vec<TableEntry> = Vec::new();
    let mut load_errors: Vec<String> = Vec::new();

    for &table in &args.tables {
        match table {
            TableKind::Facts => {
                let loaded = load_facts(root);
                load_errors.extend(loaded.errors);
                candidates.extend(loaded.entries.into_iter().map(TableEntry::Fact));
            }
            TableKind::DeadEnds => {
                let loaded = load_dead_ends(root);
                load_errors.extend(loaded.errors);
                candidates.extend(loaded.entries.into_iter().map(TableEntry::DeadEnd));
            }
            TableKind::Baselines => {
                let loaded = load_baselines(root);
                load_errors.extend(loaded.errors);
                candidates.extend(loaded.entries.into_iter().map(TableEntry::Baseline));
            }
        }
    }
    if !load_errors.is_empty() {
        return Err(format!("corrupt KB table(s):\n  {}", load_errors.join("\n  ")));
    }

    let total_scanned = candidates.len();
    let query_paths: Vec<String> = args
        .paths
        .iter()
        .map(|p| normalize_query_path(p))
        .filter(|p| !p.is_empty())
        .collect();
    let query_crates: Vec<String> = args
        .crates
        .iter()
        .map(|c| normalize_crate_key(c))
        .filter(|c| !c.is_empty())
        .collect();
    let query_symbols: Vec<String> = args
        .symbols
        .iter()
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let query_tokens = tokenize_query_text(args.text.as_deref());

    let has_filters = !query_paths.is_empty()
        || !query_crates.is_empty()
        || !query_symbols.is_empty()
        || !query_tokens.is_empty();

    let corpus = Bm25Corpus::build(&candidates)?;
    let mut hash_cache: BTreeMap<String, DiskHash> = BTreeMap::new();
    let mut filtered_hits: Vec<QueryHit> = Vec::new();

    for (entry, doc) in candidates.into_iter().zip(&corpus.docs) {
        let base_score = if has_filters {
            score_entry(
                &entry,
                doc,
                &corpus,
                &query_paths,
                &query_crates,
                &query_symbols,
                &query_tokens,
            )
        } else {
            0.0
        };
        if has_filters && base_score <= 0.0 {
            continue;
        }
        let (stale, is_stale_fact, mult) = match &entry {
            TableEntry::Fact(f) => {
                let tags = fact_staleness_tags(root, f, &mut hash_cache);
                if !tags.is_empty() {
                    if !args.include_stale {
                        continue;
                    }
                    (tags, true, STALE_SCORE_MULTIPLIER)
                } else {
                    (tags, false, 1.0)
                }
            }
            TableEntry::DeadEnd(d) => {
                let tags = dead_end_review_tags(root, d, &mut hash_cache);
                (tags, false, 1.0)
            }
            TableEntry::Baseline(_) => (Vec::new(), false, 1.0),
        };
        let score = py_round(base_score * mult, 4);
        filtered_hits.push(QueryHit { score, is_stale_fact, stale, entry });
    }

    filtered_hits.sort_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.is_stale_fact.cmp(&b.is_stale_fact))
            .then_with(|| a.entry.table().cmp(&b.entry.table()))
            .then_with(|| a.entry.id().cmp(b.entry.id()))
    });

    let total_matched = filtered_hits.len();
    filtered_hits.truncate(args.limit);

    let mut kept = Vec::with_capacity(filtered_hits.len());
    let mut used_tokens = 0usize;
    let mut truncated_by_budget = false;
    for hit in filtered_hits {
        let tok = estimate_hit_tokens(&hit, args.format);
        let next = used_tokens.checked_add(tok).ok_or("query token count overflow")?;
        if kept.is_empty() || next <= args.budget_tokens {
            used_tokens = next;
            kept.push(hit);
        } else {
            truncated_by_budget = true;
            break;
        }
    }

    Ok(QueryResult {
        total_scanned,
        total_matched,
        truncated_by_budget,
        budget_tokens: args.budget_tokens,
        hits: kept,
    })
}

fn render_query_tab(result: &QueryResult) -> String {
    let mut out = String::from("table\tkind\tid\tscore\tstatus\tcrates\tpaths\tsummary\tdetail\n");
    for hit in &result.hits {
        out.push_str(&render_hit_tab(hit));
    }
    if result.hits.is_empty() {
        push_fmt_line(
            &mut out,
            format_args!("# kb: 0 matches (scanned {} entries)", result.total_scanned),
        );
    } else if result.truncated_by_budget {
        push_fmt_line(
            &mut out,
            format_args!(
                "# kb: showing {} of {} match(es) (budget_tokens={})",
                result.hits.len(),
                result.total_matched,
                result.budget_tokens
            ),
        );
    }
    out
}

fn render_query_text(result: &QueryResult) -> String {
    let mut out = String::new();
    if result.hits.is_empty() {
        push_fmt_line(
            &mut out,
            format_args!("kb: 0 matches (scanned {} entries)", result.total_scanned),
        );
        return out;
    }
    push_fmt_line(
        &mut out,
        format_args!(
            "kb: showing {} of {} match(es) (scanned {} entries)",
            result.hits.len(),
            result.total_matched,
            result.total_scanned
        ),
    );
    for hit in &result.hits {
        out.push_str(&render_hit_text(hit));
    }
    out
}

fn render_query_json(result: &QueryResult) -> Result<String, String> {
    let mut hits_json = Vec::with_capacity(result.hits.len());
    for hit in &result.hits {
        let mut hit_fields = BTreeMap::new();
        hit_fields.insert("entry", entry_to_value(&hit.entry)?);
        hit_fields.insert("score", finite_json_number(hit.score, "score")?);
        hit_fields.insert("stale", string_array(&hit.stale));
        hit_fields.insert("table", json::text(hit.entry.table().as_str()));
        hits_json.push(sorted_object(hit_fields));
    }
    let mut top = BTreeMap::new();
    top.insert("budget_tokens", json::of(&result.budget_tokens));
    top.insert("hits", json::list(hits_json));
    top.insert("total_matched", json::of(&result.total_matched));
    top.insert("total_scanned", json::of(&result.total_scanned));
    top.insert("truncated_by_budget", json::of(&result.truncated_by_budget));
    let mut rendered = json::to_string_pretty(&sorted_object(top));
    rendered.push('\n');
    Ok(rendered)
}

// ---------------------------------------------------------------------------
// add / refresh / check / prune commands
// ---------------------------------------------------------------------------

fn run_add(args: &AddArgs) -> Result<String, String> {
    let root = Path::new(&args.root);
    std::fs::create_dir_all(root).map_err(|e| format!("creating {}: {e}", root.display()))?;
    let _guard = lock::directory(root).map_err(|e| format!("locking {}: {e}", root.display()))?;
    let ws_crates = if root.join("Cargo.toml").is_file() {
        Some(load_workspace_crates(root)?)
    } else {
        None
    };

    match &args.entry {
        TableEntry::Fact(fact_in) => {
            let mut fact = fact_in.clone();
            let computed = compute_path_hashes(root, &fact.paths)?;
            for (k, v) in computed {
                fact.path_hashes.insert(k, v);
            }
            let errs = validate_fact_constraints(&fact, ws_crates.as_ref());
            if !errs.is_empty() {
                return Err(format!("refused fact:\n  {}", errs.join("\n  ")));
            }
            let loaded = load_facts(root);
            if !loaded.errors.is_empty() {
                return Err(format!(
                    "cannot add to corrupt facts.jsonl:\n  {}",
                    loaded.errors.join("\n  ")
                ));
            }
            let mut entries = loaded.entries;
            let fact_id = fact.id.clone();
            let hash_count = fact.path_hashes.len();
            let action = upsert_by_id(&mut entries, fact, args.overwrite, "facts", |e| &e.id)?;
            save_facts(root, &mut entries)?;
            Ok(format!(
                "kb: {action} facts/{fact_id} (path_hashes: {hash_count}, total: {})\n",
                entries.len()
            ))
        }
        TableEntry::DeadEnd(de_in) => {
            let mut de = de_in.clone();
            let computed = compute_path_hashes(root, &de.paths)?;
            for (k, v) in computed {
                de.path_hashes.insert(k, v);
            }
            if let Some(ref valid) = ws_crates {
                let errs = validate_dead_end_crates(&de, valid);
                if !errs.is_empty() {
                    return Err(format!("refused dead_end:\n  {}", errs.join("\n  ")));
                }
            }
            let loaded = load_dead_ends(root);
            if !loaded.errors.is_empty() {
                return Err(format!(
                    "cannot add to corrupt dead_ends.jsonl:\n  {}",
                    loaded.errors.join("\n  ")
                ));
            }
            let mut entries = loaded.entries;
            let de_id = de.id.clone();
            let hash_count = de.path_hashes.len();
            let action = upsert_by_id(&mut entries, de, args.overwrite, "dead_ends", |e| &e.id)?;
            save_dead_ends(root, &mut entries)?;
            Ok(format!(
                "kb: {action} dead_ends/{de_id} (path_hashes: {hash_count}, total: {})\n",
                entries.len()
            ))
        }
        TableEntry::Baseline(bl) => {
            let loaded = load_baselines(root);
            if !loaded.errors.is_empty() {
                return Err(format!(
                    "cannot add to corrupt baselines.jsonl:\n  {}",
                    loaded.errors.join("\n  ")
                ));
            }
            let mut entries = loaded.entries;
            let action =
                upsert_by_id(&mut entries, bl.clone(), args.overwrite, "baselines", |e| &e.id)?;
            save_baselines(root, &mut entries)?;
            Ok(format!(
                "kb: {action} baselines/{} (total: {})\n",
                bl.id,
                entries.len()
            ))
        }
    }
}

fn upsert_by_id<T>(
    entries: &mut Vec<T>,
    item: T,
    overwrite: bool,
    table_name: &str,
    id_of: impl Fn(&T) -> &str,
) -> Result<&'static str, String> {
    let target_id = id_of(&item).to_owned();
    if let Some(existing) = entries.iter_mut().find(|e| id_of(e) == target_id) {
        if !overwrite {
            return Err(format!(
                "duplicate id {target_id:?} already exists in {table_name}.jsonl (pass \"overwrite\": true to replace)"
            ));
        }
        *existing = item;
        Ok("updated")
    } else {
        entries.push(item);
        Ok("added")
    }
}

fn resolve_refresh_commit(root: &Path, explicit: Option<&str>) -> Result<String, String> {
    if let Some(commit) = explicit {
        return Ok(commit.to_owned());
    }
    let out = git(root, &["rev-parse", "--short=10", "HEAD"]).map_err(|e| {
        format!("cannot determine HEAD commit ({e}); pass \"commit\" explicitly")
    })?;
    let trimmed = out.trim();
    if !is_commit_hex(trimmed) {
        return Err(format!(
            "git rev-parse --short=10 HEAD returned non-hex {trimmed:?}; pass \"commit\" explicitly"
        ));
    }
    Ok(trimmed.to_owned())
}

fn resolve_refresh_date(explicit: Option<&str>) -> String {
    match explicit {
        Some(d) => d.to_owned(),
        None => utc_now().split('T').next().unwrap_or("1970-01-01").to_owned(),
    }
}

fn run_refresh(args: &RefreshArgs) -> Result<String, String> {
    let root = Path::new(&args.root);
    let _guard = lock::directory(root).map_err(|e| format!("locking {}: {e}", root.display()))?;
    let target_ids: Vec<String> = match &args.id {
        Some(single) => vec![single.clone()],
        None => args.ids.clone(),
    };
    let loaded = load_facts(root);
    if !loaded.existed {
        return Err(format!(
            "cannot refresh {}: {} does not exist",
            target_ids.join(", "),
            TableKind::Facts.path_under(root).display()
        ));
    }
    if !loaded.errors.is_empty() {
        return Err(format!(
            "cannot refresh corrupt facts.jsonl:\n  {}",
            loaded.errors.join("\n  ")
        ));
    }
    let verified_commit = resolve_refresh_commit(root, args.commit.as_deref())?;
    let verified_date = resolve_refresh_date(args.date.as_deref());

    let mut entries = loaded.entries;
    for target in &target_ids {
        if !entries.iter().any(|e| e.id == *target) {
            return Err(format!("facts entry {target:?} not found in facts.jsonl"));
        }
    }

    let mut total_hashes = 0usize;
    for target in &target_ids {
        let Some(entry) = entries.iter_mut().find(|e| e.id == *target) else {
            return Err(format!("facts entry {target:?} not found in facts.jsonl"));
        };
        let refreshed_hashes = compute_path_hashes(root, &entry.paths)?;
        if entry.scope.as_deref() != Some("host") && refreshed_hashes.is_empty() {
            return Err(format!(
                "facts/{target}: refresh produced empty path_hashes for non-host entry"
            ));
        }
        total_hashes = total_hashes.checked_add(refreshed_hashes.len())
            .ok_or("refresh path hash count overflow")?;
        entry.path_hashes = refreshed_hashes;
        entry.verified_commit = verified_commit.clone();
        entry.verified_date = verified_date.clone();
    }

    save_facts(root, &mut entries)?;
    if let [target] = target_ids.as_slice() {
        Ok(format!(
            "kb: refreshed facts/{target} (path_hashes: {total_hashes}, verified: {verified_commit} {verified_date})\n"
        ))
    } else {
        Ok(format!(
            "kb: refreshed {} facts [{}] (path_hashes: {total_hashes}, verified: {verified_commit} {verified_date})\n",
            target_ids.len(),
            target_ids.join(", ")
        ))
    }
}

#[derive(Debug, Clone)]
struct CheckReport {
    facts_count: usize,
    facts_bytes: u64,
    dead_ends_count: usize,
    baselines_count: usize,
    stale_facts_count: u64,
    errors: Vec<String>,
    stale_warnings: Vec<String>,
}

impl CheckReport {
    fn passed(&self, args: &CheckArgs) -> bool {
        if !self.errors.is_empty() {
            return false;
        }
        match args.effective_max_stale() {
            Some(max_stale) => self.stale_facts_count <= max_stale,
            None => true,
        }
    }

    fn render(&self, args: &CheckArgs) -> String {
        let mut out = String::new();
        push_fmt_line(
            &mut out,
            format_args!(
                "kb check: facts={} ({} bytes), dead_ends={}, baselines={}, errors={}, stale={}",
                self.facts_count,
                self.facts_bytes,
                self.dead_ends_count,
                self.baselines_count,
                self.errors.len(),
                self.stale_facts_count
            ),
        );
        for warn in &self.stale_warnings {
            push_fmt_line(&mut out, format_args!("  stale: {warn}"));
        }
        if let Some(max_stale) = args.effective_max_stale().filter(|&max| self.stale_facts_count > max)
        {
            push_fmt_line(
                &mut out,
                format_args!(
                    "  error: stale facts ({}) exceed max_stale ({max_stale})",
                    self.stale_facts_count
                ),
            );
        }
        for err in &self.errors {
            push_fmt_line(&mut out, format_args!("  error: {err}"));
        }
        out
    }
}

fn run_check(args: &CheckArgs) -> CheckReport {
    let root = Path::new(&args.root);
    let kb_dir = root.join(KB_DIR);
    if !kb_dir.is_dir() {
        return CheckReport {
            facts_count: 0,
            facts_bytes: 0,
            dead_ends_count: 0,
            baselines_count: 0,
            stale_facts_count: 0,
            errors: vec![format!("KB directory does not exist: {}", kb_dir.display())],
            stale_warnings: Vec::new(),
        };
    }

    let facts_path = TableKind::Facts.path_under(root);
    let mut errors = Vec::new();
    let facts_bytes = match std::fs::metadata(&facts_path) {
        Ok(meta) => meta.len(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
        Err(e) => {
            errors.push(format!("inspecting '{}': {e}", facts_path.display()));
            0
        }
    };

    let facts = load_facts(root);
    let dead_ends = load_dead_ends(root);
    let baselines = load_baselines(root);

    errors.extend(facts.errors);
    errors.extend(dead_ends.errors);
    errors.extend(baselines.errors);

    if let Some(max_bytes) = args.max_facts_bytes.filter(|&max| facts_bytes > max)
    {
        errors.push(format!(
            "facts.jsonl is {facts_bytes} bytes, exceeding max_facts_bytes={max_bytes}"
        ));
    }

    let ws_crates = if args.strict_crates {
        match load_workspace_crates(root) {
            Ok(crates) => Some(crates),
            Err(err) => {
                errors.push(format!("strict_crates failed to load workspace crates: {err}"));
                None
            }
        }
    } else {
        None
    };

    let mut hash_cache = BTreeMap::new();
    let mut stale_warnings = Vec::new();
    let mut stale_facts_count = 0u64;
    for fact in &facts.entries {
        errors.extend(validate_fact_constraints(fact, ws_crates.as_ref()));
        let tags = fact_staleness_tags(root, fact, &mut hash_cache);
        if !tags.is_empty() {
            stale_facts_count += 1;
            for tag in tags {
                stale_warnings.push(format!("{}: {tag}", fact.id));
            }
        }
    }

    if let Some(ref valid) = ws_crates {
        for de in &dead_ends.entries {
            errors.extend(validate_dead_end_crates(de, valid));
        }
    }

    CheckReport {
        facts_count: facts.entries.len(),
        facts_bytes,
        dead_ends_count: dead_ends.entries.len(),
        baselines_count: baselines.entries.len(),
        stale_facts_count,
        errors,
        stale_warnings,
    }
}

#[derive(Debug, Clone)]
struct PruneReport {
    dry_run: bool,
    before_count: usize,
    after_count: usize,
    dropped_migrated: usize,
    dropped_missing: usize,
    dropped_changed: usize,
    crates_cleaned_entries: usize,
    crates_removed_count: usize,
    dropped: Vec<(String, &'static str)>,
}

impl PruneReport {
    fn render(&self) -> String {
        let mode = if self.dry_run { " [dry-run]" } else { "" };
        let mut out = String::new();
        push_fmt_line(
            &mut out,
            format_args!(
                "kb prune{mode}: before={}, after={}, dropped_migrated={}, dropped_missing={}, dropped_changed={}, crates_cleaned_entries={}, crates_removed={}",
                self.before_count,
                self.after_count,
                self.dropped_migrated,
                self.dropped_missing,
                self.dropped_changed,
                self.crates_cleaned_entries,
                self.crates_removed_count
            ),
        );
        for (id, reason) in &self.dropped {
            push_fmt_line(&mut out, format_args!("  drop ({reason}): {id}"));
        }
        out
    }
}

fn run_prune(args: &PruneArgs) -> Result<PruneReport, String> {
    let root = Path::new(&args.root);
    let _guard = lock::directory(root).map_err(|e| format!("locking {}: {e}", root.display()))?;
    let loaded = load_facts_lenient(root);
    if !loaded.existed {
        return Err(format!(
            "cannot prune: {} does not exist",
            TableKind::Facts.path_under(root).display()
        ));
    }
    if !loaded.errors.is_empty() {
        return Err(format!(
            "cannot prune corrupt facts.jsonl:\n  {}",
            loaded.errors.join("\n  ")
        ));
    }
    let ws_crates = if args.clean_crates {
        Some(load_workspace_crates(root)?)
    } else {
        None
    };

    let before_count = loaded.entries.len();
    let mut hash_cache = BTreeMap::new();
    let mut kept = Vec::new();
    let mut dropped = Vec::new();
    let mut dropped_migrated = 0usize;
    let mut dropped_missing = 0usize;
    let mut dropped_changed = 0usize;
    let mut crates_cleaned_entries = 0usize;
    let mut crates_removed_count = 0usize;

    for mut fact in loaded.entries {
        if args.drop_migrated
            && (fact.verified_commit == "migrated-annoyance"
                || !is_commit_hex(&fact.verified_commit))
        {
            dropped_migrated += 1;
            dropped.push((fact.id, "migrated"));
            continue;
        }

        let mut has_missing =
            fact.scope.as_deref() != Some("host") && fact.path_hashes.is_empty();
        let mut has_changed = false;
        for (rel_path, expected) in &fact.path_hashes {
            match read_disk_hash_cached(root, rel_path, &mut hash_cache) {
                DiskHash::Missing => has_missing = true,
                DiskHash::Hash(actual) if actual != *expected => has_changed = true,
                DiskHash::Hash(_) => {}
            }
        }

        if args.drop_missing && has_missing {
            dropped_missing += 1;
            dropped.push((fact.id, "missing"));
            continue;
        }
        if args.drop_changed && has_changed {
            dropped_changed += 1;
            dropped.push((fact.id, "changed"));
            continue;
        }

        if let Some(ref valid) = ws_crates {
            let before_crates = fact.crates.len();
            fact.crates.retain(|c| is_valid_crate(c, valid));
            let removed = before_crates - fact.crates.len();
            if removed > 0 {
                crates_cleaned_entries += 1;
                crates_removed_count = crates_removed_count.checked_add(removed)
                    .ok_or("prune removed crate count overflow")?;
            }
        }
        kept.push(fact);
    }

    dropped.sort_by(|a, b| a.0.cmp(&b.0));
    let after_count = kept.len();
    if !args.dry_run {
        save_facts(root, &mut kept)?;
    }

    Ok(PruneReport {
        dry_run: args.dry_run,
        before_count,
        after_count,
        dropped_migrated,
        dropped_missing,
        dropped_changed,
        crates_cleaned_entries,
        crates_removed_count,
        dropped,
    })
}

// ---------------------------------------------------------------------------
// Output helpers
// ---------------------------------------------------------------------------

fn write_stdout(text: &str) {
    use std::io::Write as _;
    let mut out = std::io::stdout().lock();
    if let Err(err) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        fail(SCRIPT, &format!("stdout write failed: {err}"));
    }
}

fn write_stderr(text: &str) {
    use std::io::Write as _;
    let mut err = std::io::stderr().lock();
    if err.write_all(text.as_bytes()).and_then(|()| err.flush()).is_err() { exit(1); }
}

// ---------------------------------------------------------------------------
// Selftest
// ---------------------------------------------------------------------------

fn selftest_write(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap_or_else(|err| fail(SCRIPT, &format!("selftest create_dir_all {}: {err}", parent.display())));
    }
    if let Err(err) = std::fs::write(path, content.as_bytes()) {
        fail(SCRIPT, &format!("selftest write {}: {err}", path.display()));
    }
}

fn selftest_seed_workspace(root: &Path) {
    selftest_write(
        &root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    for pkg in ["blaze-cli", "blaze-cas", "blaze-lir", "other-crate"] {
        selftest_write(
            &root.join(format!("crates/{pkg}/Cargo.toml")),
            &format!("[package]\nname = \"{pkg}\"\nversion = \"0.0.0\"\n"),
        );
    }
}

fn parse_cmd_ok(val: &Value) -> Command {
    match parse_command_value(val) {
        Ok(cmd) => cmd,
        Err(InputError(msg)) => fail(SCRIPT, &format!("selftest parse failed unexpectedly: {msg}")),
    }
}

fn parse_add_ok(val: &Value) -> AddArgs {
    match parse_cmd_ok(val) {
        Command::Add(a) => *a,
        Command::Query(_) | Command::Refresh(_) | Command::Check(_) | Command::Prune(_) => {
            fail(SCRIPT, "selftest expected Add command")
        }
    }
}

fn parse_query_ok(val: &Value) -> QueryArgs {
    match parse_cmd_ok(val) {
        Command::Query(q) => *q,
        Command::Add(_) | Command::Refresh(_) | Command::Check(_) | Command::Prune(_) => {
            fail(SCRIPT, "selftest expected Query command")
        }
    }
}

fn parse_refresh_ok(val: &Value) -> RefreshArgs {
    match parse_cmd_ok(val) {
        Command::Refresh(r) => r,
        Command::Query(_) | Command::Add(_) | Command::Check(_) | Command::Prune(_) => {
            fail(SCRIPT, "selftest expected Refresh command")
        }
    }
}

fn parse_prune_ok(val: &Value) -> PruneArgs {
    match parse_cmd_ok(val) {
        Command::Prune(p) => p,
        Command::Query(_) | Command::Add(_) | Command::Refresh(_) | Command::Check(_) => {
            fail(SCRIPT, "selftest expected Prune command")
        }
    }
}

fn selftest() {
    let tmp = TempDir::new("kb-selftest-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let root = tmp.path();
    let root_str = root.to_string_lossy().into_owned();

    // Seed synthetic Cargo workspace and files for SHA-256 anchoring.
    selftest_seed_workspace(root);
    let cli_main = root.join("crates/blaze-cli/src/main.rs");
    let cas_lib = root.join("crates/blaze-cas/src/lib.rs");
    let lir_dce = root.join("crates/blaze-lir/src/dce.rs");
    selftest_write(&cli_main, "fn main() { /* v1 */ }\n");
    selftest_write(&cas_lib, "pub fn open_store() {}\n");
    selftest_write(&lir_dce, "pub enum ValFixup {}\n");

    // 0. Deleted legacy command `migrate_annoyances` is refused (Rule 24).
    expect(
        SCRIPT,
        parse_command_value(&json!({"command": "migrate_annoyances", "root": root_str})).is_err(),
        "migrate_annoyances must be deleted and refused",
    );

    // 1. Tightened FactEntry schema refusals: vague "fact" kind, non-hex commit, unknown field,
    //    bad scope, summary > 160, detail > 500, unanchored non-host, invalid crate.
    expect(
        SCRIPT,
        parse_command_value(&json!({
            "command": "add",
            "root": root_str,
            "table": "facts",
            "entry": {
                "id": "bad-kind",
                "kind": "fact",
                "paths": ["crates/blaze-cli/src/main.rs"],
                "summary": "Vague kind rejected",
                "detail": "d",
                "verified_commit": "abc1234",
                "verified_date": "2026-11-30"
            }
        }))
        .is_err(),
        "vague kind \"fact\" must be refused",
    );

    expect(
        SCRIPT,
        parse_command_value(&json!({
            "command": "add",
            "root": root_str,
            "table": "facts",
            "entry": {
                "id": "bad-commit",
                "kind": "gotcha",
                "paths": ["crates/blaze-cli/src/main.rs"],
                "summary": "Non-hex commit rejected",
                "detail": "d",
                "verified_commit": "migrated-annoyance",
                "verified_date": "2026-11-30"
            }
        }))
        .is_err(),
        "verified_commit \"migrated-annoyance\" must be refused",
    );

    expect(
        SCRIPT,
        parse_command_value(&json!({
            "command": "add",
            "root": root_str,
            "table": "facts",
            "entry": {
                "id": "bad-unknown",
                "kind": "invariant",
                "summary": "x",
                "detail": "y",
                "verified_commit": "abc1234",
                "verified_date": "2026-11-30",
                "unexpected_key": 1
            }
        }))
        .is_err(),
        "unknown field inside entry must be refused",
    );

    let add_unanchored = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "unanchored-non-host",
            "kind": "gotcha",
            "crates": ["blaze-cli"],
            "paths": [],
            "summary": "Unanchored non-host entry must fail",
            "detail": "Needs file anchor or scope host",
            "verified_commit": "abc1234",
            "verified_date": "2026-11-30"
        }
    }));
    expect(
        SCRIPT,
        run_add(&add_unanchored).is_err(),
        "non-host fact with empty path_hashes must be refused",
    );

    let add_bad_crate = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "bad-crate-fact",
            "kind": "gotcha",
            "crates": ["nonexistent-crate"],
            "paths": ["crates/blaze-cli/src/main.rs"],
            "summary": "Invalid crate refused",
            "detail": "Not in workspace Cargo.toml",
            "verified_commit": "abc1234",
            "verified_date": "2026-11-30"
        }
    }));
    expect(
        SCRIPT,
        run_add(&add_bad_crate).is_err(),
        "unknown crate must be refused against live workspace",
    );

    let long_summary = "x".repeat(MAX_FACT_SUMMARY_CHARS + 1);
    let add_long_summary = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "too-long-summary",
            "kind": "gotcha",
            "crates": ["workspace"],
            "paths": ["crates/blaze-cli/src/main.rs"],
            "summary": long_summary,
            "detail": "ok",
            "verified_commit": "abc1234",
            "verified_date": "2026-11-30"
        }
    }));
    expect(SCRIPT, run_add(&add_long_summary).is_err(), "summary > 160 chars must be refused");

    let long_detail = "d".repeat(MAX_FACT_DETAIL_CHARS + 1);
    let add_long_detail = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "too-long-detail",
            "kind": "gotcha",
            "crates": ["workspace"],
            "paths": ["crates/blaze-cli/src/main.rs"],
            "summary": "ok summary",
            "detail": long_detail,
            "verified_commit": "abc1234",
            "verified_date": "2026-11-30"
        }
    }));
    expect(SCRIPT, run_add(&add_long_detail).is_err(), "detail > 500 chars must be refused");

    // 2. Valid adds: anchored invariant, anchored gotcha, host-scoped gotcha, dead_end with anchor, baseline.
    let add_z = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "z-lir-valfixup",
            "kind": "invariant",
            "crates": ["blaze-lir"],
            "paths": ["crates/blaze-lir/src/dce.rs"],
            "symbols": ["ValFixup"],
            "summary": "Non-RPO LIR passes record ValFixup for forward value refs",
            "detail": "copy_remapped_with_fixups records ValFixup when val_map[old] == NONE and patches after.",
            "verified_commit": "aaa1111",
            "verified_date": "2026-11-30"
        }
    }));
    let res = run_add(&add_z).unwrap_or_else(|e| fail(SCRIPT, &format!("add z failed: {e}")));
    expect(SCRIPT, res.contains("added facts/z-lir-valfixup"), "add z reports added");

    let add_a = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "a-cli-entry",
            "kind": "gotcha",
            "crates": ["blaze-cli"],
            "paths": ["crates/blaze-cli/src/main.rs"],
            "symbols": ["Engine::check"],
            "summary": "CLI entrypoint uses exact startup clock",
            "detail": "Avoid calling malloc_zone_statistics twice on no-op check.",
            "verified_commit": "bbb2222",
            "verified_date": "2026-11-30"
        }
    }));
    let _msg = run_add(&add_a).unwrap_or_else(|e| fail(SCRIPT, &format!("add a failed: {e}")));

    let add_host = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "facts",
        "entry": {
            "id": "h-macos-apfs",
            "kind": "howto",
            "crates": ["workspace"],
            "paths": [],
            "symbols": [],
            "scope": "host",
            "summary": "Use /bin/cp -Rc on macOS for APFS clones",
            "detail": "Homebrew GNU cp rejects -c; invoke BSD /bin/cp -Rc explicitly.",
            "verified_commit": "ccc3333",
            "verified_date": "2026-11-30"
        }
    }));
    let _msg = run_add(&add_host).unwrap_or_else(|e| fail(SCRIPT, &format!("add host failed: {e}")));

    // Verify canonical sort by id and sorted keys in JSONL.
    let facts_raw = std::fs::read_to_string(TableKind::Facts.path_under(root))
        .unwrap_or_else(|e| fail(SCRIPT, &format!("read facts.jsonl: {e}")));
    let fact_lines: Vec<&str> = facts_raw.lines().collect();
    let [first, second, third] = fact_lines.as_slice() else {
        fail(SCRIPT, "selftest expected three lines in facts.jsonl");
    };
    expect(
        SCRIPT,
        first.contains("\"id\":\"a-cli-entry\"")
            && second.contains("\"id\":\"h-macos-apfs\"")
            && third.contains("\"id\":\"z-lir-valfixup\""),
        "facts.jsonl is canonically sorted by id",
    );
    expect(SCRIPT, first.starts_with("{\"crates\":"), "facts.jsonl writes sorted keys");

    // Duplicate ID refused by default, overwrite works.
    expect(SCRIPT, run_add(&add_a).is_err(), "duplicate id refused when overwrite=false");
    let mut add_a_overwrite = add_a.clone();
    add_a_overwrite.overwrite = true;
    let upd = run_add(&add_a_overwrite)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("overwrite failed: {e}")));
    expect(SCRIPT, upd.contains("updated facts/a-cli-entry"), "overwrite reports updated");

    // DeadEnd with file anchor + dir anchor + crate-only + symbol-only.
    let add_de_file = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "dead_ends",
        "entry": {
            "id": "de-cas-anchor",
            "crates": ["blaze-cas"],
            "paths": ["crates/blaze-cas/src/lib.rs"],
            "symbols": ["open_store"],
            "tried": "Eagerly mapping all bloom filters on open",
            "measured_effect": "+0.9 ms startup",
            "root_cause": "Unnecessary mmap faults",
            "class": "eager-mmap",
            "commit": "ddd4444",
            "date": "2026-11-30"
        }
    }));
    let _msg = run_add(&add_de_file).unwrap_or_else(|e| fail(SCRIPT, &format!("add de file: {e}")));

    let add_de_prefix = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "dead_ends",
        "entry": {
            "id": "de-prefix-match",
            "crates": ["blaze-cli"],
            "paths": ["crates/blaze-cli"],
            "symbols": ["run_noop"],
            "tried": "Caching mmap handles across runs",
            "measured_effect": "+0.4 ms slower on warm check",
            "root_cause": "Extra lock contention on startup",
            "class": "premature-cache",
            "commit": "ddd4444",
            "date": "2026-11-30"
        }
    }));
    let _msg =
        run_add(&add_de_prefix).unwrap_or_else(|e| fail(SCRIPT, &format!("add de prefix: {e}")));

    let add_crate_only = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "dead_ends",
        "entry": {
            "id": "de-crate-only",
            "crates": ["blaze-cli"],
            "paths": [],
            "symbols": [],
            "tried": "Eagerly spawning worker pool on noop",
            "measured_effect": "+1.2 ms startup",
            "root_cause": "Thread creation dominates 4ms budget",
            "class": "startup-overhead",
            "commit": "eee5555",
            "date": "2026-11-30"
        }
    }));
    let _msg = run_add(&add_crate_only)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("add crate_only dead_end: {e}")));

    let add_sym_only = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "dead_ends",
        "entry": {
            "id": "de-symbol-only",
            "crates": ["other-crate"],
            "paths": [],
            "symbols": ["special_probe_sym"],
            "tried": "Binary search in tiny table",
            "measured_effect": "No speedup",
            "root_cause": "Branch misprediction",
            "class": "micro-opt",
            "commit": "fff6666",
            "date": "2026-11-30"
        }
    }));
    let _msg = run_add(&add_sym_only)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("add sym_only dead_end: {e}")));

    let add_bl = parse_add_ok(&json!({
        "command": "add",
        "root": root_str,
        "table": "baselines",
        "entry": {
            "id": "macos-arm64-noop-aaa1111",
            "machine": "macos-aarch64",
            "cores": 18,
            "commit": "aaa1111",
            "date": "2026-11-30",
            "workload": "noop_startup",
            "wall_ms": 4.69,
            "rss_mb": 7.9,
            "breakdown": [
                {"component": "dyld", "value": 1.81, "unit": "ms"},
                {"component": "store_open", "value": 0.62, "unit": "ms"}
            ],
            "floor_note": "startup floor keyword marker"
        }
    }));
    let _msg = run_add(&add_bl).unwrap_or_else(|e| fail(SCRIPT, &format!("add baseline: {e}")));

    // 3. Query ranking: exact path (+100) > prefix (+60) > crate (+50) > symbol (+40) > BM25.
    let q_rank = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "paths": ["crates/blaze-cli/src/main.rs"],
        "crates": ["blaze-cli"],
        "symbols": ["special_probe_sym"],
        "text": "marker"
    }));
    expect(SCRIPT, q_rank.format == QueryFormat::Tab, "default query format is tab");
    expect(SCRIPT, !q_rank.include_stale, "default include_stale is false");
    expect(SCRIPT, q_rank.limit == 8, "default query limit is 8");
    expect(SCRIPT, q_rank.budget_tokens == 800, "default budget_tokens is 800");

    let q_res = run_query(&q_rank).unwrap_or_else(|e| fail(SCRIPT, &format!("query failed: {e}")));
    let ids: Vec<&str> = q_res.hits.iter().map(|h| h.entry.id()).collect();
    expect(
        SCRIPT,
        ids == [
            "a-cli-entry",              // exact path (100) + crate (50) = 150
            "de-prefix-match",          // prefix path (60) + crate (50) = 110
            "de-crate-only",            // crate (50)
            "de-symbol-only",           // symbol (40)
            "macos-arm64-noop-aaa1111", // BM25(marker) > 0
        ],
        &format!("unexpected ranking order: {ids:?}"),
    );
    let q_tab = render_query_tab(&q_res);
    expect(
        SCRIPT,
        q_tab.starts_with("table\tkind\tid\tscore\tstatus\tcrates\tpaths\tsummary\tdetail\n")
            && q_tab.contains("\ta-cli-entry\t"),
        "tab format renders clean TSV table",
    );
    let q_json = render_query_json(&q_res)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("render_query_json failed: {e}")));
    expect(SCRIPT, json::parse(&q_json).is_ok(), "query json output parses cleanly");

    // Identifier-aware BM25 matches CamelCase `ValFixup` when queried as `val_fixup` or `fixup`.
    let q_bm25 = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "text": "val_fixup"
    }));
    let bm25_res =
        run_query(&q_bm25).unwrap_or_else(|e| fail(SCRIPT, &format!("bm25 query failed: {e}")));
    expect(
        SCRIPT,
        bm25_res.hits.first().is_some_and(|h| h.entry.id() == "z-lir-valfixup" && h.score > 0.0),
        "identifier-aware BM25 matches ValFixup via snake_case query",
    );

    // Budget tokens truncates hits cleanly when tight.
    let q_budget = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "crates": ["blaze-cli"],
        "budget_tokens": 10
    }));
    let budget_res =
        run_query(&q_budget).unwrap_or_else(|e| fail(SCRIPT, &format!("budget query failed: {e}")));
    expect(
        SCRIPT,
        budget_res.hits.len() == 1 && budget_res.truncated_by_budget,
        "tight budget_tokens truncates to 1 hit and sets truncated_by_budget",
    );

    // 4. DeadEnd review warning when anchored file changes.
    selftest_write(&cas_lib, "pub fn open_store() { /* changed */ }\n");
    let q_de = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "paths": ["crates/blaze-cas/src/lib.rs"],
        "tables": ["dead_ends"]
    }));
    let de_res = run_query(&q_de).unwrap_or_else(|e| fail(SCRIPT, &format!("query de: {e}")));
    expect(
        SCRIPT,
        matches!(de_res.hits.as_slice(), [hit] if hit.stale.iter().any(|t| t.contains("[REVIEW: anchored file changed]"))),
        &format!("dead_end must surface [REVIEW: anchored file changed], got {:?}", de_res.hits),
    );

    // 5. Staleness exclusion, x0.25 penalty, batch refresh, and check ratchets.
    let check_strict = CheckArgs {
        root: root_str.clone(),
        fail_on_stale: true,
        max_stale: None,
        max_facts_bytes: Some(DEFAULT_MAX_FACTS_BYTES),
        strict_crates: true,
    };
    let chk_fresh = run_check(&check_strict);
    expect(
        SCRIPT,
        chk_fresh.passed(&check_strict) && chk_fresh.stale_facts_count == 0,
        &format!("fresh KB should pass strict check: {}", chk_fresh.render(&check_strict)),
    );

    // Edit anchored file -> excluded by default (`include_stale: false`), penalized x0.25 when true.
    selftest_write(&cli_main, "fn main() { /* v2 modified */ }\n");
    let q_stale_default = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "paths": ["crates/blaze-cli/src/main.rs"],
        "tables": ["facts"]
    }));
    let res_default = run_query(&q_stale_default)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("query stale default: {e}")));
    expect(
        SCRIPT,
        res_default.hits.is_empty(),
        "stale fact omitted by default when include_stale=false",
    );

    let q_stale_on = parse_query_ok(&json!({
        "command": "query",
        "root": root_str,
        "paths": ["crates/blaze-cli/src/main.rs"],
        "tables": ["facts"],
        "include_stale": true
    }));
    let res_stale_on = run_query(&q_stale_on)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("query stale on: {e}")));
    expect(
        SCRIPT,
        matches!(res_stale_on.hits.as_slice(), [hit] if (hit.score - 25.0).abs() < 0.01),
        &format!("stale fact score must be penalized x0.25 (25.0), got {:?}", res_stale_on.hits),
    );

    // Check ratchets: fail_on_stale vs max_stale: Some(1) vs max_facts_bytes.
    let chk_stale = run_check(&check_strict);
    expect(SCRIPT, !chk_stale.passed(&check_strict), "fail_on_stale fails on 1 stale fact");
    let check_allow_1 = CheckArgs {
        root: root_str.clone(),
        fail_on_stale: false,
        max_stale: Some(1),
        max_facts_bytes: Some(DEFAULT_MAX_FACTS_BYTES),
        strict_crates: true,
    };
    expect(SCRIPT, chk_stale.passed(&check_allow_1), "max_stale: 1 passes on 1 stale fact");
    let check_tiny_bytes = CheckArgs {
        root: root_str.clone(),
        fail_on_stale: false,
        max_stale: None,
        max_facts_bytes: Some(16),
        strict_crates: true,
    };
    let chk_bytes = run_check(&check_tiny_bytes);
    expect(
        SCRIPT,
        !chk_bytes.passed(&check_tiny_bytes)
            && chk_bytes.errors.iter().any(|e| e.contains("max_facts_bytes")),
        "max_facts_bytes ratchet fails when exceeded",
    );

    // Refresh validation: id and ids mutually exclusive; batch refresh updates multiple entries.
    expect(
        SCRIPT,
        parse_command_value(&json!({
            "command": "refresh",
            "root": root_str,
            "id": "a-cli-entry",
            "ids": ["z-lir-valfixup"]
        }))
        .is_err(),
        "refresh must refuse both id and ids",
    );
    expect(
        SCRIPT,
        parse_command_value(&json!({"command": "refresh", "root": root_str})).is_err(),
        "refresh must require id or ids",
    );
    let refresh_batch = parse_refresh_ok(&json!({
        "command": "refresh",
        "root": root_str,
        "ids": ["a-cli-entry", "z-lir-valfixup"],
        "commit": "999ffff"
    }));
    let ref_out = run_refresh(&refresh_batch)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("batch refresh failed: {e}")));
    expect(SCRIPT, ref_out.contains("refreshed 2 facts"), "batch refresh reports count");
    let chk_after_refresh = run_check(&check_strict);
    expect(
        SCRIPT,
        chk_after_refresh.passed(&check_strict) && chk_after_refresh.stale_facts_count == 0,
        "check is fresh after batch refresh",
    );

    // 6. Prune command (dry_run + apply) on legacy facts fixture.
    let prune_tmp =
        TempDir::new("kb-selftest-prune-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let prune_root = prune_tmp.path();
    let prune_root_str = prune_root.to_string_lossy().into_owned();
    selftest_seed_workspace(prune_root);
    let p_keep = prune_root.join("crates/blaze-cli/src/keep.rs");
    let p_chg = prune_root.join("crates/blaze-cas/src/chg.rs");
    selftest_write(&p_keep, "pub fn keep() {}\n");
    selftest_write(&p_chg, "pub fn chg_v1() {}\n");
    let keep_hash = sha256_hex(b"pub fn keep() {}\n");
    let chg_hash_old = sha256_hex(b"pub fn chg_v0() {}\n");
    let miss_hash = sha256_hex(b"deleted");
    let legacy_jsonl = [
        format!(
            "{{\"crates\":[\"blaze-cli\",\"bogus-crate\"],\"detail\":\"d\",\"id\":\"1-keep-clean\",\"kind\":\"invariant\",\"path_hashes\":{{\"crates/blaze-cli/src/keep.rs\":\"{keep_hash}\"}},\"paths\":[\"crates/blaze-cli/src/keep.rs\"],\"summary\":\"Fresh entry with bad crate\",\"symbols\":[],\"verified_commit\":\"aaa1111\",\"verified_date\":\"2026-11-30\"}}"
        ),
        format!(
            "{{\"crates\":[\"blaze-cas\"],\"detail\":\"d\",\"id\":\"2-changed\",\"kind\":\"gotcha\",\"path_hashes\":{{\"crates/blaze-cas/src/chg.rs\":\"{chg_hash_old}\"}},\"paths\":[\"crates/blaze-cas/src/chg.rs\"],\"summary\":\"Changed file\",\"symbols\":[],\"verified_commit\":\"aaa1111\",\"verified_date\":\"2026-11-30\"}}"
        ),
        format!(
            "{{\"crates\":[\"blaze-cli\"],\"detail\":\"d\",\"id\":\"3-missing\",\"kind\":\"gotcha\",\"path_hashes\":{{\"crates/blaze-cli/src/gone.rs\":\"{miss_hash}\"}},\"paths\":[\"crates/blaze-cli/src/gone.rs\"],\"summary\":\"Missing file\",\"symbols\":[],\"verified_commit\":\"aaa1111\",\"verified_date\":\"2026-11-30\"}}"
        ),
        format!(
            "{{\"crates\":[\"blaze-cli\"],\"detail\":\"d\",\"id\":\"4-migrated\",\"kind\":\"fact\",\"path_hashes\":{{\"crates/blaze-cli/src/keep.rs\":\"{keep_hash}\"}},\"paths\":[\"crates/blaze-cli/src/keep.rs\"],\"summary\":\"Legacy migrated\",\"symbols\":[],\"verified_commit\":\"migrated-annoyance\",\"verified_date\":\"2026-11-12\"}}"
        ),
        "{\"crates\":[\"workspace\"],\"detail\":\"d\",\"id\":\"5-host\",\"kind\":\"howto\",\"path_hashes\":{},\"paths\":[],\"scope\":\"host\",\"summary\":\"Host fact\",\"symbols\":[],\"verified_commit\":\"aaa1111\",\"verified_date\":\"2026-11-30\"}".to_owned(),
    ]
    .join("\n")
        + "\n";
    selftest_write(&TableKind::Facts.path_under(prune_root), &legacy_jsonl);

    let prune_dry = parse_prune_ok(&json!({"command": "prune", "root": prune_root_str}));
    expect(SCRIPT, prune_dry.dry_run, "prune defaults to dry_run=true");
    let dry_rep =
        run_prune(&prune_dry).unwrap_or_else(|e| fail(SCRIPT, &format!("prune dry failed: {e}")));
    expect(
        SCRIPT,
        dry_rep.before_count == 5
            && dry_rep.after_count == 3
            && dry_rep.dropped_migrated == 1
            && dry_rep.dropped_missing == 1
            && dry_rep.dropped_changed == 0
            && dry_rep.crates_cleaned_entries == 1
            && dry_rep.crates_removed_count == 1,
        &format!("unexpected dry prune report: {}", dry_rep.render()),
    );
    let still_raw = std::fs::read_to_string(TableKind::Facts.path_under(prune_root))
        .unwrap_or_else(|e| fail(SCRIPT, &format!("read after dry prune: {e}")));
    expect(SCRIPT, still_raw.lines().count() == 5, "dry_run must not modify disk");

    let prune_apply = parse_prune_ok(&json!({
        "command": "prune",
        "root": prune_root_str,
        "drop_changed": true,
        "dry_run": false
    }));
    let apply_rep = run_prune(&prune_apply)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("prune apply failed: {e}")));
    expect(
        SCRIPT,
        apply_rep.after_count == 2 && apply_rep.dropped_changed == 1,
        &format!("unexpected apply prune report: {}", apply_rep.render()),
    );
    let pruned_check_args = CheckArgs {
        root: prune_root_str,
        fail_on_stale: true,
        max_stale: None,
        max_facts_bytes: Some(DEFAULT_MAX_FACTS_BYTES),
        strict_crates: true,
    };
    let pruned_chk = run_check(&pruned_check_args);
    expect(
        SCRIPT,
        pruned_chk.passed(&pruned_check_args) && pruned_chk.facts_count == 2,
        &format!("pruned KB must pass strict check: {}", pruned_chk.render(&pruned_check_args)),
    );

    // 7. Dual-workspace (`Cargo.toml` + `apps/Cargo.toml`) crate union for strict_crates: true.
    let dual_tmp =
        TempDir::new("kb-selftest-dual-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let dual_root = dual_tmp.path();
    let dual_root_str = dual_root.to_string_lossy().into_owned();
    selftest_write(
        &dual_root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"crates/harness\", \"crates/w2-ui\", \"crates/parked\"]\n",
    );
    selftest_write(
        &dual_root.join("apps/Cargo.toml"),
        "[workspace]\nmembers = [\"../crates/w2-ui\", \"../crates/harness/harness\", \"demo-app\"]\nexclude = [\"../crates/harness\"]\n",
    );
    selftest_write(
        &dual_root.join("crates/blaze-cli/Cargo.toml"),
        "[package]\nname = \"blaze-cli\"\nversion = \"0.0.0\"\n",
    );
    selftest_write(
        &dual_root.join("crates/w2-ui/Cargo.toml"),
        "[package]\nname = \"w2-ui\"\nversion = \"0.0.0\"\n",
    );
    selftest_write(
        &dual_root.join("crates/harness/harness/Cargo.toml"),
        "[package]\nname = \"harness\"\nversion = \"0.0.0\"\n",
    );
    selftest_write(
        &dual_root.join("apps/demo-app/Cargo.toml"),
        "[package]\nname = \"demo-app\"\nversion = \"0.0.0\"\n",
    );
    selftest_write(
        &dual_root.join("crates/parked/Cargo.toml"),
        "[package]\nname = \"parked\"\nversion = \"0.0.0\"\n",
    );
    selftest_write(
        &dual_root.join("crates/harness/harness/src/main.rs"),
        "fn main() {}\n",
    );
    let dual_crates = load_workspace_crates(dual_root)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("dual load_workspace_crates failed: {e}")));
    expect(
        SCRIPT,
        dual_crates.contains("blaze-cli")
            && dual_crates.contains("w2-ui")
            && dual_crates.contains("harness")
            && dual_crates.contains("demo-app")
            && !dual_crates.contains("parked"),
        &format!("dual-workspace crate union mismatch: {dual_crates:?}"),
    );
    let add_harness = parse_add_ok(&json!({
        "command": "add",
        "root": dual_root_str,
        "table": "facts",
        "entry": {
            "id": "dual-harness-fact",
            "kind": "invariant",
            "crates": ["harness", "w2-ui", "demo-app"],
            "paths": ["crates/harness/harness/src/main.rs"],
            "summary": "W2 crates stay valid under dual-workspace strict_crates",
            "detail": "load_workspace_crates unions Cargo.toml and apps/Cargo.toml.",
            "verified_commit": "abc1234",
            "verified_date": "2026-12-01"
        }
    }));
    let _msg = run_add(&add_harness)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("dual add harness fact failed: {e}")));
    let dual_check_args = CheckArgs {
        root: dual_root_str.clone(),
        fail_on_stale: true,
        max_stale: None,
        max_facts_bytes: Some(DEFAULT_MAX_FACTS_BYTES),
        strict_crates: true,
    };
    let dual_chk = run_check(&dual_check_args);
    expect(
        SCRIPT,
        dual_chk.passed(&dual_check_args),
        &format!("dual-workspace strict check must pass: {}", dual_chk.render(&dual_check_args)),
    );
    let add_parked = parse_add_ok(&json!({
        "command": "add",
        "root": dual_root_str,
        "table": "facts",
        "entry": {
            "id": "dual-parked-refused",
            "kind": "gotcha",
            "crates": ["parked"],
            "paths": ["crates/harness/harness/src/main.rs"],
            "summary": "Excluded crate still refused",
            "detail": "Parked crate is excluded from both W1 and W2.",
            "verified_commit": "abc1234",
            "verified_date": "2026-12-01"
        }
    }));
    expect(
        SCRIPT,
        run_add(&add_parked).is_err(),
        "crate excluded from both workspaces must still be refused",
    );

    // 8. Nested hierarchical workspace globs (`crates/blaze/*/*`, `crates/std/*`, `../crates/apps/*/*`).
    let nested_tmp = TempDir::new("kb-nested-ws-selftest-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let nested_root = nested_tmp.path();
    selftest_write(
        &nested_root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/blaze/*/*\", \"crates/std/*\"]\n",
    );
    selftest_write(
        &nested_root.join("apps/Cargo.toml"),
        "[workspace]\nmembers = [\"../crates/apps/*/*\", \"../crates/poc/*\"]\nexclude = [\"../crates/apps/harness/vendor\"]\n",
    );
    selftest_write(
        &nested_root.join("crates/blaze/front/blaze-scope/Cargo.toml"),
        "[package]\nname = \"blaze-scope\"\n",
    );
    selftest_write(
        &nested_root.join("crates/std/blaze-std/Cargo.toml"),
        "[package]\nname = \"blaze-std\"\n",
    );
    selftest_write(
        &nested_root.join("crates/apps/harness/harness/Cargo.toml"),
        "[package]\nname = \"harness\"\n",
    );
    selftest_write(
        &nested_root.join("crates/apps/harness/vendor/Cargo.toml"),
        "[package]\nname = \"vendor-excluded\"\n",
    );
    selftest_write(
        &nested_root.join("crates/poc/blaze-cad/Cargo.toml"),
        "[package]\nname = \"blaze-cad\"\n",
    );
    let nested_crates = load_workspace_crates(nested_root).unwrap_or_else(|e| fail(SCRIPT, &e));
    expect(
        SCRIPT,
        nested_crates == BTreeSet::from(["blaze-cad".to_owned(), "blaze-scope".to_owned(), "blaze-std".to_owned(), "harness".to_owned()]),
        &format!("nested 3- and 4-level workspace crates mismatch: {nested_crates:?}"),
    );

    drop(nested_tmp);
    drop(dual_tmp);
    drop(prune_tmp);
    drop(tmp);
    write_stdout(&format!("{SCRIPT} selftest: ok\n"));
}

// ---------------------------------------------------------------------------
// Entrypoint
// ---------------------------------------------------------------------------

fn main_with(cmd: &Command) {
    match cmd {
        Command::Query(args) => {
            let result = match run_query(args) {
                Ok(r) => r,
                Err(err) => fail(SCRIPT, &err),
            };
            let out = match args.format {
                QueryFormat::Tab => render_query_tab(&result),
                QueryFormat::Text => render_query_text(&result),
                QueryFormat::Json => match render_query_json(&result) {
                    Ok(s) => s,
                    Err(err) => fail(SCRIPT, &err),
                },
            };
            write_stdout(&out);
        }
        Command::Add(args) => match run_add(args) {
            Ok(msg) => write_stdout(&msg),
            Err(err) => fail(SCRIPT, &err),
        },
        Command::Refresh(args) => match run_refresh(args) {
            Ok(msg) => write_stdout(&msg),
            Err(err) => fail(SCRIPT, &err),
        },
        Command::Check(args) => {
            let report = run_check(args);
            let text = report.render(args);
            if report.passed(args) {
                write_stdout(&text);
            } else {
                write_stderr(&text);
                exit(1);
            }
        }
        Command::Prune(args) => match run_prune(args) {
            Ok(report) => write_stdout(&report.render()),
            Err(err) => fail(SCRIPT, &err),
        },
    }
}

pub(crate) fn run_cli(args: &[String]) {
    match args {
        [one] if one == "selftest" => selftest(),
        [one] => {
            let value = match input::read(one) {
                Ok(v) => v,
                Err(InputError(msg)) => fail(SCRIPT, &msg),
            };
            let cmd = match parse_command_value(&value) {
                Ok(c) => c,
                Err(InputError(msg)) => fail(SCRIPT, &msg),
            };
            main_with(&cmd);
        }
        _ => {
            write_stderr(&format!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}"));
            exit(1);
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))))
        .collect();
    run_cli(&args);
}
