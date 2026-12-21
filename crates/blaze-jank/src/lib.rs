//! Local structural review queue for Rust and Blaze repositories.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

mod audit;
mod targets;
pub use audit::AuditTelemetry;
pub use targets::JankOriginCandidate;
mod features;
mod graph;
mod identity;
#[path = "store/history.rs"]
mod history;
mod json;
mod model;
mod origin;
mod proc;
mod selftest;
mod store;
mod syntax;
mod types;
pub use syntax::findings::{FailureClass, SourceFinding, findings_worklist_json, scan_source};
use syntax::modules::{Modules, test_only};

use std::{
    env, fs,
    io::{self, Read as _, Write as _},
    path::{Path, PathBuf},
    process::ExitCode,
};

use json::{Fields, Value, list, object, of, text};
use model::Model;
use types::{Index, Rating, Slice, SliceKind};

const HELP: &str = r#"blaze-jank JSON | - (stdin) | @file | selftest | --help
Pass one JSON object. All commands accept "state_dir" and "pretty".
State defaults to BLAZE_JANK_STATE_DIR or ~/.cache/blaze/jank. Use one directory per repo.

{"command":"index","root":".","paths":[],"exclude_prefixes":["library/","vendor/"],"include_vendor":false,"jobs":4}
{"command":"worklist","root":"."}
{"command":"bootstrap-git","root":".","max_commits":50}
{"command":"clusters","threshold":0.78,"max_clusters":128}
{"command":"next","limit":10,"top_m":256}
{"command":"siblings","id":"<slice id>","limit":10}
{"command":"siblings","location":"crates/example/src/lib.rs:10"}
{"command":"rate","id":"<slice id>","verdict":"bug","class":"state","reason":"flag survives failure"}
{"command":"export-dataset"}
{"command":"partition","max_bundle_loc":400}
{"command":"origins","alpha":0.25,"iters":30,"limit":10}
{"command":"chokepoints","limit":10}
{"command":"sheaf-check","limit":10}
{"command":"cover","budget":8,"max_workers":4}
{"command":"selftest"}

Index paths select files or directory prefixes relative to root. Empty selects all .rs/.bl.
Worklist emits blaze-2026.11 source findings directly from the repository without a cache.
By default library/ and vendor/ are skipped unless include_vendor is true, exclude_prefixes is set, or a path selects them.
Rate accepts bug and not_bug. Git labels are heuristic. Run export-dataset to add
manual examples to dataset.jsonl before reindexing. Partition emits local bundles and cross-crate pairs.
Origins follows directed edges upstream with restart probability alpha in (0,1].
Chokepoints finds common dominators and cycle breaks. Sheaf-check compares
invariants across shared fields, matched enums and near clones. Cover selects
file-disjoint interventions within the cost budget and worker count. Each
intervention costs one unit per file plus one for each additional 100 lines
after the first 100 (rounded up). Coverage measures weighted symptom mass.
Section masks use bits 0..3 for flag write, error reset, lock and exhaustive match.
Energy sums differing bits over unordered member pairs. h1_nonzero reports
cycles in the complete domain graph with identity restrictions and no filled
faces. Use positive energy to identify inconsistent signatures.
Selftest runs entirely in a temporary directory and needs Git on PATH.
"#;

fn state_dir(fields: &Fields<'_>) -> Result<PathBuf, String> {
    if let Some(path) = fields.str_or_null("state_dir")? {
        if path.is_empty() {
            return Err("empty state_dir".into());
        }
        return Ok(path.into());
    }
    if let Some(path) = env::var_os("BLAZE_JANK_STATE_DIR").filter(|v| !v.is_empty()) {
        return Ok(path.into());
    }
    let home = env::var_os("HOME").ok_or("set HOME or BLAZE_JANK_STATE_DIR")?;
    Ok(PathBuf::from(home).join(".cache/blaze/jank"))
}

fn number(fields: &Fields<'_>, key: &str, default: usize, max: usize) -> Result<usize, String> {
    let n = fields.int(key, Some(i64::try_from(default).map_err(|_| "default out of range")?))?;
    let n = usize::try_from(n).map_err(|_| format!("{key} must be in 1..={max}"))?;
    if !(1..=max).contains(&n) {
        return Err(format!("{key} must be in 1..={max}"));
    }
    Ok(n)
}

// Only the package name is needed. Workspace-only manifests do not
// introduce a new crate, and projects without a manifest use their path.
fn package(dir: &Path) -> io::Result<Option<String>> {
    let manifest = match fs::read_to_string(dir.join("Cargo.toml")) {
        Ok(s) => s,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    Ok(package_name(&manifest))
}

fn package_name(manifest: &str) -> Option<String> {
    let mut package = false;
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or_default().trim();
        if line.starts_with('[') {
            package = line == "[package]";
        } else if package
            && let Some((key, value)) = line.split_once('=')
            && key.trim() == "name"
        {
            return Some(value.trim().trim_matches(['"', '\'']).to_owned());
        }
    }
    None
}

fn discover(
    root: &Path,
    dir: &Path,
    parent: Option<&str>,
    paths: &[String],
    exclude_prefixes: &[String],
    files: &mut Vec<(String, String)>,
) -> io::Result<()> {
    let name = package(dir)?;
    let krate = name.as_deref().or(parent);
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let relative = path.strip_prefix(root).map_err(io::Error::other)?;
        if exclude_prefixes.iter().any(|ex| relative.starts_with(ex)) {
            continue;
        }
        let file_type = entry.file_type()?;
        let selected = paths.is_empty() || paths.iter().any(|p| relative.starts_with(p));
        if file_type.is_dir() {
            if matches!(
                entry.file_name().to_str(),
                Some(".git" | "target" | "node_modules" | ".blaze")
            ) {
                continue;
            }
            if selected || paths.iter().any(|p| Path::new(p).starts_with(relative)) {
                discover(root, &path, krate, paths, exclude_prefixes, files)?;
            }
        } else if selected
            && file_type.is_file()
            && matches!(path.extension().and_then(|x| x.to_str()), Some("rs" | "bl"))
        {
            let rel = relative
                .to_str()
                .ok_or_else(|| io::Error::other("non-UTF8 source path"))?;
            let fallback = rel
                .strip_prefix("crates/")
                .unwrap_or(rel)
                .split_once('/')
                .map_or("root", |(part, _)| part);
            files.push((krate.unwrap_or(fallback).into(), rel.into()));
        }
    }
    Ok(())
}

/// Read each source once and resolve the snapshot before returning findings.
pub fn scan_repo(root: &Path) -> Result<Vec<SourceFinding>, String> {
    let mut files = Vec::new();
    discover(root, root, None, &[], &["vendor".into(), "library".into()], &mut files)
        .map_err(|e| format!("{}: {e}", root.display()))?;
    files.sort_unstable_by(|a, b| a.1.cmp(&b.1));
    let mut modules = Vec::new();
    let mut findings = Vec::new();
    for (_, path) in files {
        let source = fs::read_to_string(root.join(&path)).map_err(|e| format!("{path}: {e}"))?;
        let (rows, declarations) = syntax::scan_file(&path, &source)?;
        modules.push((path, declarations));
        findings.extend(rows);
    }
    let excluded = test_only(modules.iter().map(|(path, deps)| (path.as_str(), deps)));
    findings.retain(|row| !excluded.contains(&row.path) || row.visible_in_test());
    Ok(findings)
}

fn normalize_relative(items: &[String]) -> Result<Vec<String>, String> {
    items
        .iter()
        .map(|p| {
            let trimmed = p.trim_end_matches('/');
            let path = Path::new(trimmed);
            if trimmed.is_empty()
                || path.is_absolute()
                || path
                    .components()
                    .any(|c| c == std::path::Component::ParentDir)
            {
                return Err(format!("expected a nonempty path relative to root: {p:?}"));
            }
            let clean = path.strip_prefix(".").unwrap_or(path);
            let s = clean.to_string_lossy().into_owned();
            if s.is_empty() {
                return Err(format!("expected a nonempty path relative to root: {p:?}"));
            }
            Ok(s)
        })
        .collect()
}

fn build_index(
    root: &Path,
    paths: &[String],
    exclude_prefixes: &[String],
    explicit_excludes: bool,
    jobs: usize,
    audit: bool,
) -> Result<(Index, Vec<u8>, usize, Vec<SourceFinding>), String> {
    let paths = normalize_relative(paths)?;
    let mut exclude_prefixes = normalize_relative(exclude_prefixes)?;
    if !explicit_excludes {
        exclude_prefixes.retain(|ex| !paths.iter().any(|p| Path::new(p).starts_with(ex)));
    }
    let mut files = Vec::new();
    discover(root, root, None, &paths, &exclude_prefixes, &mut files)
        .map_err(|e| format!("{}: {e}", root.display()))?;
    files.sort_unstable();
    for path in &paths {
        if !files
            .iter()
            .any(|(_, file)| Path::new(file).starts_with(path))
        {
            return Err(format!("no Rust or Blaze sources under {path}"));
        }
    }
    let batch = proc::fan_out(jobs, &files, |(krate, path)| {
        let source = fs::read_to_string(root.join(path)).map_err(|e| format!("{path}: {e}"))?;
        if audit {
            syntax::parse_for_audit(krate, path, &source)
        } else {
            Ok((syntax::parse(krate, path, &source), Vec::new(), Modules::default()))
        }
    })
    .into_iter()
    .collect::<Result<Vec<_>, _>>()?;
    let (parsed, findings) = split_batch(batch);
    let (index, code) = graph::build(parsed)?;
    Ok((index, code, files.len(), findings))
}

fn split_batch(
    mut batch: Vec<(types::Parsed, Vec<SourceFinding>, Modules)>,
) -> (Vec<types::Parsed>, Vec<SourceFinding>) {
    let excluded = test_only(batch.iter().map(|(file, _, deps)| (file.path.as_str(), deps)));
    batch.sort_unstable_by(|a, b| a.0.path.cmp(&b.0.path));
    let mut findings = Vec::new();
    let parsed = batch.into_iter().filter_map(|(file, mut rows, _)| {
        if excluded.contains(&file.path) {
            findings.extend(rows.into_iter().filter(SourceFinding::visible_in_test));
            return None;
        }
        findings.append(&mut rows);
        Some(file)
    }).collect();
    (parsed, findings)
}

/// JSON arrays with the same row schema as the standalone blaze-jank commands.
pub struct Audit {
    pub origins: String,
    pub chokepoints: String,
    pub fas_cycle_breakers: String,
    pub findings: Vec<SourceFinding>,
}

/// Rank the top ten findings without reading a ratings ledger or writing a cache.
pub fn audit_crate(root: &Path) -> Result<Audit, String> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(32));
    let excludes = ["library/".into(), "vendor/".into()];
    let (index, _, _, findings) = build_index(root, &[], &excludes, false, jobs, true)?;
    rank(&index, findings)
}

/// Audit the exact source snapshot supplied to the proof engine. Include
/// Cargo.toml files for package resolution and pass paths relative to the root.
pub fn audit_sources(files: &[(&str, &str)]) -> Result<Audit, String> {
    let mut packages = std::collections::BTreeMap::new();
    for &(path, source) in files {
        let path = Path::new(path);
        if path.ends_with("Cargo.toml") && let Some(name) = package_name(source)
            && let Some(dir) = path.parent()
        {
            packages.insert(dir, name);
        }
    }
    let mut inputs = Vec::new();
    for &(rel, source) in files {
        let path = Path::new(rel);
        if !matches!(path.extension().and_then(|s| s.to_str()), Some("rs" | "bl")) {
            continue;
        }
        let name = path.ancestors().skip(1)
            .find_map(|dir| packages.get(dir).map(String::as_str))
            .unwrap_or_else(|| rel.strip_prefix("crates/").unwrap_or(rel)
                .split_once('/').map_or("root", |(part, _)| part));
        inputs.push((name, rel, source));
    }
    inputs.sort_unstable_by_key(|&(name, rel, _)| (name, rel));
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(32));
    let batch = proc::fan_out(jobs, &inputs, |&(name, rel, source)| {
        syntax::parse_for_audit(name, rel, source)
    }).into_iter().collect::<Result<Vec<_>, _>>()?;
    let (parsed, findings) = split_batch(batch);
    let (index, _) = graph::build(parsed)?;
    rank(&index, findings)
}

fn rank(index: &Index, findings: Vec<SourceFinding>) -> Result<Audit, String> {
    let ev = origin::compute_evidence(index, &Model::new(&[]), &[]);
    let origins = origin::origins_with_evidence(index, &ev, 0.25, 30, 10);
    let points = origin::chokepoints_with_evidence(index, &ev, 10);
    fn rows(value: &Value, key: &str) -> Result<String, String> {
        value.get(key).map(json::to_string).ok_or_else(|| format!("missing blaze-jank {key}"))
    }
    Ok(Audit {
        origins: rows(&origins, "origins")?,
        chokepoints: rows(&points, "chokepoints")?,
        fas_cycle_breakers: rows(&points, "fas_cycle_breakers")?,
        findings,
    })
}

fn index_repo(
    root: &Path,
    dir: &Path,
    paths: &[String],
    exclude_prefixes: &[String],
    explicit_excludes: bool,
    jobs: usize,
) -> Result<Value, String> {
    let (index, code, count, _) =
        build_index(root, paths, exclude_prefixes, explicit_excludes, jobs, false)?;
    store::save_index(dir, &index, &code)?;
    let functions = index
        .slices
        .iter()
        .filter(|s| s.kind == SliceKind::Fn)
        .count();
    Ok(object([
        ("files", of(&count)),
        ("functions", of(&functions)),
        ("coupled_bundles", of(&(index.slices.len() - functions))),
        ("slices", of(&index.slices.len())),
        ("edges", of(&index.edges.len())),
        ("dir_edges", of(&index.dir_edges.len())),
        ("sheaf_domains", of(&index.sheaf_domains.len())),
        ("seams", of(&index.seams.len())),
    ]))
}

fn describe_code(slice: &Slice, score: f32, code: &str) -> Value {
    let kind = match slice.kind {
        SliceKind::Fn => "fn",
        SliceKind::CoupledBundle => "coupled_bundle",
    };
    let motifs = features::MOTIF_NAMES
        .iter()
        .zip(&slice.counts)
        .filter(|(_, count)| **count != 0)
        .map(|(name, count)| (*name, of(count)));
    object([
        ("id", text(&slice.id)),
        ("kind", text(kind)),
        ("score", of(&score)),
        ("crate", text(&slice.krate)),
        ("module", text(&slice.module)),
        ("path", text(&slice.path)),
        ("name", text(&slice.name)),
        ("line_start", of(&slice.line_start)),
        ("line_end", of(&slice.line_end)),
        ("motifs", object(motifs)),
        ("members", list(slice.members.iter().map(of))),
        ("code", text(code)),
    ])
}

fn rate(dir: &Path, index: &Index, fields: &Fields<'_>) -> Result<Value, String> {
    let id = fields.str("id", None)?;
    let slice = index
        .slices
        .iter()
        .find(|s| s.id == id)
        .ok_or("unknown slice id")?;
    let verdict = fields.one_of("verdict", &["bug", "not_bug"], None)?;
    let rating = Rating {
        id: id.clone(),
        bug: verdict == "bug",
        class: fields.str("class", Some("unspecified"))?,
        note: fields.str_or_null("reason")?.unwrap_or_default(),
        source: "manual".into(),
        time: proc::utc_now(),
        vector: slice.vector,
    };
    let written = store::record(dir, &[(slice, &rating, None)])?;
    Ok(object([
        ("id", text(&id)),
        ("verdict", text(&verdict)),
        ("written", of(&written)),
    ]))
}

fn decode_request(request: &Value) -> Result<(&str, Fields<'_>, bool), String> {
    let command = request
        .get("command")
        .and_then(Value::as_str)
        .ok_or("expected string command")?;
    let extra: &[&str] = match command {
        "index" => &[
            "root",
            "paths",
            "exclude_prefixes",
            "include_vendor",
            "jobs",
        ],
        "worklist" => &["root"],
        "bootstrap-git" => &["root", "max_commits"],
        "clusters" => &["threshold", "max_clusters"],
        "next" => &["limit", "top_m"],
        "siblings" => &["id", "location", "limit"],
        "rate" => &["id", "verdict", "class", "reason"],
        "partition" => &["max_bundle_loc"],
        "origins" => &["alpha", "iters", "limit"],
        "chokepoints" | "sheaf-check" => &["limit"],
        "cover" => &["budget", "max_workers"],
        "selftest" | "export-dataset" => &[],
        other => return Err(format!("unknown command {other:?}")),
    };
    let mut allowed = vec!["command", "state_dir", "pretty"];
    allowed.extend_from_slice(extra);
    let fields = Fields::new(request, &allowed)?;
    let pretty = fields.bool("pretty", Some(false))?;
    Ok((command, fields, pretty))
}

fn load_or_compute_evidence(
    dir: &Path,
    index: &Index,
    index_digest: u64,
) -> Result<origin::Evidence, String> {
    let ledger_digest = store::ledger_fingerprint(dir)?;
    if let Some(cached) = store::load_evidence(dir, index_digest, ledger_digest, index.slices.len())
    {
        return Ok(cached);
    }
    let ledger = store::ledger(dir)?;
    let model = Model::new(&ledger);
    let ev = origin::compute_evidence(index, &model, &ledger);
    drop(store::save_evidence(dir, index_digest, ledger_digest, &ev));
    Ok(ev)
}

fn execute(request: &Value) -> Result<(Value, bool), String> {
    let (command, fields, pretty) = decode_request(request)?;
    if command == "worklist" {
        let root = PathBuf::from(fields.str("root", Some("."))?);
        return Ok((syntax::findings::worklist(&scan_repo(&root)?), pretty));
    }
    if command == "selftest" {
        if fields.str_or_null("state_dir")?.as_deref() == Some("") {
            return Err("empty state_dir".into());
        }
        selftest::run()?;
        return Ok((object([("ok", of(&true))]), pretty));
    }
    let dir = state_dir(&fields)?;
    let value = if command == "index" || command == "bootstrap-git" {
        let root = PathBuf::from(fields.str("root", Some("."))?);
        if command == "index" {
            let cpus = std::thread::available_parallelism().map_or(1, |n| n.get().min(32));
            let include_vendor = fields.bool("include_vendor", Some(false))?;
            let explicit_excludes = fields.get("exclude_prefixes").is_some();
            let exclude_prefixes = if explicit_excludes {
                fields.strs("exclude_prefixes")?
            } else if include_vendor {
                Vec::new()
            } else {
                vec!["library/".into(), "vendor/".into()]
            };
            index_repo(
                &root,
                &dir,
                &fields.strs("paths")?,
                &exclude_prefixes,
                explicit_excludes,
                number(&fields, "jobs", cpus, 256)?,
            )?
        } else {
            let n =
                history::bootstrap_git(&root, &dir, number(&fields, "max_commits", 50, 10000)?)?;
            object([("written", of(&n))])
        }
    } else {
        let (index, index_digest) = store::load_index_with_digest(&dir)?;
        if command == "rate" {
            rate(&dir, &index, &fields)?
        } else if command == "export-dataset" {
            let (written, skipped) = store::export_dataset(&dir, &index)?;
            object([("written", of(&written)), ("skipped", of(&skipped))])
        } else if command == "sheaf-check" {
            origin::sheaf_check(&index, number(&fields, "limit", 10, 4096)?)
        } else if command == "origins" {
            let limit = number(&fields, "limit", 10, 4096)?;
            let alpha = fields.float("alpha", Some(0.25))?;
            if !(0.0 < alpha && alpha <= 1.0) {
                return Err("alpha must be in (0,1]".into());
            }
            let iters = number(&fields, "iters", 30, 10_000)?;
            let ev = load_or_compute_evidence(&dir, &index, index_digest)?;
            origin::origins_with_evidence(&index, &ev, alpha, iters, limit)
        } else if command == "chokepoints" {
            let limit = number(&fields, "limit", 10, 4096)?;
            let ev = load_or_compute_evidence(&dir, &index, index_digest)?;
            origin::chokepoints_with_evidence(&index, &ev, limit)
        } else if command == "cover" {
            let budget = number(&fields, "budget", 8, 1_000_000)?;
            let max_workers = number(&fields, "max_workers", 4, 4096)?;
            let ev = load_or_compute_evidence(&dir, &index, index_digest)?;
            origin::cover_with_evidence(&index, ev, budget, max_workers)
        } else {
            let ledger = store::ledger(&dir)?;
            query(&dir, command, &fields, &index, &Model::new(&ledger))?
        }
    };
    Ok((value, pretty))
}

fn query(
    dir: &Path,
    command: &str,
    fields: &Fields<'_>,
    index: &Index,
    model: &Model<'_>,
) -> Result<Value, String> {
    if command == "clusters" {
        let threshold = fields.float("threshold", Some(0.78))?;
        if !(0.0..=1.0).contains(&threshold) {
            return Err("threshold must be in [0,1]".into());
        }
        let rows = model.clusters(
            index,
            features::score_f32(threshold),
            number(fields, "max_clusters", 128, 4096)?,
        );
        return Ok(object([(
            "clusters",
            list(rows.into_iter().map(|c| {
                object([
                    ("cluster_id", of(&c.cluster_id)),
                    ("size", of(&c.size)),
                    ("bug_score", of(&c.bug_score)),
                    ("bug_count", of(&c.bug_count)),
                    ("not_bug_count", of(&c.not_bug_count)),
                    ("top_motifs", list(c.top_motifs.into_iter().map(text))),
                    (
                        "nearest_confirmed_bug",
                        c.nearest_confirmed_bug.as_deref().map_or(Value::Null, text),
                    ),
                    ("representatives", list(c.representatives.iter().map(of))),
                ])
            })),
        )]));
    }
    if command == "partition" {
        let bundles = model.partition(index, number(fields, "max_bundle_loc", 400, 1_000_000)?);
        // Stable risk ordering keeps each slice's fragments consecutive.
        // Split once per oversized slice instead of rescanning every prefix.
        let mut reader = store::CodeReader::open(dir, index)?;
        let mut last = None;
        let mut source = String::new();
        let mut line_spans: Vec<(usize, usize)> = Vec::new();
        let mut result = Vec::with_capacity(bundles.len());
        for b in bundles {
            let mut members = Vec::with_capacity(b.members.len());
            for i in b.members {
                let s = index.slices.get(i).ok_or("invalid slice index")?;
                if let Some(lines) = &b.range {
                    if last != Some(i) {
                        source = reader.read(s)?;
                        line_spans.clear();
                        let mut start = 0;
                        for part in source.split_inclusive('\n') {
                            let line = part.strip_suffix("\r\n")
                                .or_else(|| part.strip_suffix('\n')).unwrap_or(part);
                            line_spans.push((start, start + line.len()));
                            start += part.len();
                        }
                        last = Some(i);
                    }
                    let slice = line_spans
                        .get(lines.clone())
                        .ok_or("code.bin line count mismatch")?;
                    let mut code = String::new();
                    for (idx, &(start, end)) in slice.iter().enumerate() {
                        if idx > 0 {
                            code.push('\n');
                        }
                        code.push_str(source.get(start..end).ok_or("invalid code span")?);
                    }
                    members.push(describe_code(s, b.risk, &code));
                } else {
                    members.push(describe_code(s, model.score(s), &reader.read(s)?));
                }
            }
            result.push(object([
                ("seam", of(&b.seam)),
                ("loc", of(&b.loc)),
                ("risk", of(&b.risk)),
                (
                    "excerpt_line_start",
                    of(&b.range.map(|range| range.start + 1)),
                ),
                ("members", Value::List(members)),
            ]));
        }
        return Ok(object([("bundles", Value::List(result))]));
    }
    let limit = number(fields, "limit", 10, 4096)?;
    let rows = if command == "next" {
        let top = number(fields, "top_m", 256.max(limit), 65536)?;
        if top < limit {
            return Err("top_m must be at least limit".into());
        }
        model.next(index, limit, top)
    } else {
        if fields.get("id").is_some() == fields.get("location").is_some() {
            return Err("provide exactly one of id or location".into());
        }
        if fields.get("id").is_some() {
            model.siblings(index, &fields.str("id", None)?, limit)?
        } else {
            model.siblings_at(index, &fields.str("location", None)?, limit)?
        }
    };
    let mut reader = store::CodeReader::open(dir, index)?;
    let mut result = Vec::with_capacity(rows.len());
    for (i, score) in rows {
        let slice = index.slices.get(i).ok_or("invalid slice index")?;
        result.push(describe_code(slice, score, &reader.read(slice)?));
    }
    Ok(object([("slices", Value::List(result))]))
}

fn cli() -> Result<String, String> {
    let mut args = env::args_os().skip(1);
    let arg = args
        .next()
        .unwrap_or_else(|| "--help".into())
        .into_string()
        .map_err(|_| "expected a UTF-8 argument")?;
    if args.next().is_some() {
        return Err("expected a single JSON argument, - or @file".into());
    }
    if matches!(arg.as_str(), "--help" | "-h") {
        return Ok(HELP.into());
    }
    let raw = if arg == "-" {
        let mut s = String::new();
        io::stdin()
            .lock()
            .read_to_string(&mut s)
            .map_err(|e| e.to_string())?;
        s
    } else if let Some(file) = arg.strip_prefix('@') {
        fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?
    } else if arg == "selftest" {
        r#"{"command":"selftest"}"#.into()
    } else {
        arg
    };
    let (result, pretty) = execute(&json::parse(&raw)?)?;
    Ok(if pretty {
        json::to_string_pretty(&result)
    } else {
        json::to_string(&result)
    })
}

pub fn run_cli() -> ExitCode {
    match cli() {
        Ok(output) => {
            if writeln!(io::stdout().lock(), "{output}").is_ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(error) => {
            let message = json::to_string(&object([("error", text(&error))]));
            drop(writeln!(io::stderr().lock(), "{message}"));
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn external_test_modules_are_excluded_across_scan_and_audit() {
        assert_eq!(check_external_modules(), Ok(()));
    }

    fn check_external_modules() -> Result<(), String> {
        use std::fs;
        let sources = [
            ("src/lib.rs", r#"
                #[cfg(test)] mod tests;
                #[path = "fixtures/other.rs"] #[cfg(test)] pub(crate) mod other;
                #[cfg(test)] mod support;
                #[cfg(test)] #[path = "shared.rs"] mod alias;
                mod shared;
                mod engine;
            "#),
            ("src/tests.rs", "use super::*; fn a() { panic!() }"),
            ("src/fixtures/other.rs", "fn b() { todo!() }"),
            ("src/support/mod.rs", "mod child; fn c() { panic!() }"),
            ("src/support/child.rs", "fn d() { x.unwrap(); todo!() }"),
            ("src/engine.rs", "#[cfg(test)] mod hidden;"),
            ("src/engine/hidden.rs", "fn e() { unimplemented!() }"),
            ("src/shared.rs", "fn live() { panic!() }"),
        ];
        let expected = super::audit_sources(&sources)?.findings;
        assert!(matches!(expected.as_slice(), [live, child, tests]
            if live.path == "src/shared.rs" && child.item_target == "x.unwrap()"
            && tests.item_target == "use super::*;"));
        let root = std::env::temp_dir().join(format!("blaze-jank-modules-{}", std::process::id()));
        let message = |e: std::io::Error| e.to_string();
        fs::create_dir(&root).map_err(message)?;
        let result = (|| -> Result<_, String> {
            for (path, source) in sources {
                let file = root.join(path);
                fs::create_dir_all(file.parent().ok_or("missing parent")?).map_err(message)?;
                fs::write(file, source).map_err(message)?;
            }
            Ok((super::scan_repo(&root)?, super::audit_crate(&root)?.findings))
        })();
        fs::remove_dir_all(&root).map_err(message)?;
        let (scan, audit) = result?;
        assert_eq!(scan, expected);
        assert_eq!(audit, expected);
        Ok(())
    }

    #[test]
    fn the_selftest_holds() {
        assert_eq!(check_selftest(), Ok(()));
    }

    fn check_selftest() -> Result<(), String> {
        let request = super::json::parse(r#"{"command":"selftest"}"#)?;
        let (result, pretty) = super::execute(&request)?;
        assert!(!pretty);
        assert_eq!(super::json::to_string(&result), r#"{"ok":true}"#);
        Ok(())
    }
}
