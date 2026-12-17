//! gate: runs tools/gate.txt, the one list of the tree's checks, for local runs and for
//! blaze.yaml's `ci` job alike, after checking that blaze.yaml runs no unlisted check beside it.
//! `DOC` below is what its usage error prints.
//!
//!     blaze run -q -p scripts --bin gate -- '{"command": "run", "scripts": "target/debug"}'
//!     blaze run -q -p scripts --bin gate -- '{"command": "check"}'
//!     blaze run -q -p scripts --bin gate -- '{"command": "stage1_subset"}'
//!     blaze run -q -p scripts --bin gate -- selftest
//!
//! Why (2026-11-20): local checks and CI's steps were two lists, and a gate that runs different
//! things in two places is two gates. Now both name this runner and tools/gate.txt; the check
//! below refuses any script, Python, bun or cargo check added beside the list in blaze.yaml.

#![forbid(unsafe_code)]

/// What the usage error prints.
const DOC: &str = r#"gate: runs tools/gate.txt, the one list of the tree's checks.

    blaze run -q -p scripts --bin gate -- '{"command": "run", "scripts": "<dir>", "base": "<sha>"}'
    blaze run -q -p scripts --bin gate -- '{"command": "check"}'
    blaze run -q -p scripts --bin gate -- '{"command": "stage1_subset"}'
    blaze run -q -p scripts --bin gate -- selftest

    command   run    `check`, then every row of tools/gate.txt in order, each under its timeout:
                     one line a row (`ok` or `FAIL`, its name, its seconds; a failure's last lines
                     after it); exits 1 naming each row that failed
              check  stage1_subset passes, the list parses, blaze.yaml's `ci` job runs this runner exactly once and no
                     other step runs an unlisted check (script, Python, bun, cargo) outside
                     `CI_ONLY_STEPS`, and no job calls a script outside `CI_ONLY_SCRIPTS`
              stage1_subset  check only the Stage-1 graph, manifests and production syntax for mblaze
    scripts   the built scripts' directory, `$BLAZE_SCRIPTS` in each row (required by `run`)
    base      a commit (hex): added as `"base"` to each `base` row's JSON (null)
    root      the checkout (".")
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    io::Read,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_script::{
    fail,
    input::{self, Fields, Input, InputError},
    run_within,
    toml::{self, Value},
};

const SCRIPT: &str = "gate";
/// The list, from the root.
const LIST: &str = "tools/gate.txt";
const WORKFLOW: &str = ".github/workflows/blaze.yaml";
const STAGE1_GRAPH: &str = "tools/mblaze/tests/stage1_graph.txt";
const BOOTSTRAP: &str = "blaze-bootstrap";
const STAGE1_BLAZE_2026_11_ALLOWLIST: [&str; 19] = [
    "blaze-bpg2", "blaze-cfg-layout", "blaze-code", "blaze-codesign", "blaze-dwarf",
    "blaze-enc-a64", "blaze-enc-x64", "blaze-exttsp", "blaze-glob", "blaze-icf",
    "blaze-id", "blaze-impls", "blaze-portable-pgo", "blaze-tier", "blaze-toolchain",
    "blaze-unit-graph", "blaze-unwind", "blaze-zstd", "edition",
];
/// The job of the workflow that runs the list.
const JOB: &str = "ci";
/// What a row's separator is: ` | ` (a command may hold more; only the first three split).
const SEP: &str = " | ";
/// The longest a row may run (rule 69: sized to the row, never unbounded).
const MOST_SECONDS: u64 = 3600;
/// How many of a failure's last lines are printed under it.
const TAIL: usize = 12;

/// The steps of the `ci` job allowed to perform CI-only work outside the gate list, each with why.
const CI_ONLY_STEPS: [(&str, &str); 1] = [
    ("compute affected workspace crates", "produces GitHub Actions outputs used by the later test step"),
];

/// The scripts `blaze.yaml` may call directly, each with why it is not a row of `tools/gate.txt`.
const CI_ONLY_SCRIPTS: [(&str, &str); 2] = [
    ("gate", "the runner itself, called by the `ci` job's gate step"),
    ("changed", "calculates affected workspace crates for GitHub Actions outputs used by the later test step"),
];

/// Why a gate input is refused (rule 19: each names the file and line).
#[derive(Debug, Clone, PartialEq, Eq)]
enum GateError {
    /// A file could not be read.
    Unread { path: PathBuf, why: String },
    Stage1 { path: PathBuf, line: usize, why: String },
    /// A row that is not `name | seconds | base | command`.
    Row { line: usize, what: &'static str },
    Seconds { line: usize, value: String, cause: std::num::ParseIntError },
    /// Two rows of one name.
    TwoRows { line: usize, name: String },
    /// The list has no row.
    Empty,
    /// The base is not a commit's hex name, so it cannot be put in a command.
    Base { base: String },
    /// The workflow has no `ci` job.
    NoJob,
    /// A step of the `ci` job runs an unlisted check beside the runner.
    Step { line: usize, what: &'static str, text: String },
    /// A job calls a script that is neither the runner nor a named CI-only one.
    Script { line: usize, script: String },
    /// The `ci` job runs the runner in no step, or in two.
    GateSteps { count: usize },
}

impl fmt::Display for GateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GateError::Unread { path, why } => write!(f, "{}:1: {why}", path.display()),
            GateError::Stage1 { path, line, why } => write!(f, "{}:{line}: Stage-1 subset: {why}", path.display()),
            GateError::Seconds { line, value, cause } => write!(f, "{LIST}:{line}: invalid seconds {value:?}: {cause}"),
            GateError::Row { line, what } => write!(f, "{LIST}:{line}: {what} (a row is `name | seconds | base | command`)"),
            GateError::TwoRows { line, name } => write!(f, "{LIST}:{line}: a second row named {name:?}"),
            GateError::Empty => write!(f, "{LIST} has no row"),
            GateError::Base { base } => write!(f, "base {base:?} is not a commit's hex name"),
            GateError::NoJob => write!(f, "{WORKFLOW} has no `{JOB}:` job"),
            GateError::Step { line, what, text } => {
                write!(f, "{WORKFLOW}:{line}: a step of the `{JOB}` job {what}: {text}; make it a row of {LIST}, or a row of CI_ONLY_STEPS (scripts/src/bin/gate.rs) saying why it cannot be one")
            }
            GateError::Script { line, script } => {
                write!(f, "{WORKFLOW}:{line}: calls the script {script:?} outside the gate; make it a row of {LIST}, or a row of CI_ONLY_SCRIPTS (scripts/src/bin/gate.rs) saying why it cannot be one")
            }
            GateError::GateSteps { count } => write!(f, "{WORKFLOW}: the `{JOB}` job runs the gate in {count} steps, not one"),
        }
    }
}

/// One check of the list.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Row {
    name: String,
    seconds: u64,
    /// Whether a run's base is added to its JSON.
    base: bool,
    command: String,
    line: usize,
}

/// The rows of the list's `text`, in order.
fn parse_list(text: &str) -> Result<Vec<Row>, GateError> {
    let mut rows: Vec<Row> = Vec::new();
    let mut names = BTreeSet::new();
    for (at, raw) in text.lines().enumerate() {
        let line = at + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let mut cols = raw.splitn(4, SEP);
        let (Some(name), Some(seconds), Some(base), Some(command)) = (cols.next(), cols.next(), cols.next(), cols.next()) else {
            return Err(GateError::Row { line, what: "fewer than four columns" });
        };
        let (name, command) = (name.trim(), command.trim());
        if name.is_empty() || command.is_empty() {
            return Err(GateError::Row { line, what: "an empty name or command" });
        }
        let seconds: u64 = seconds.trim().parse().map_err(|cause| GateError::Seconds { line, value: seconds.to_owned(), cause })?;
        if seconds == 0 || seconds > MOST_SECONDS {
            return Err(GateError::Row { line, what: "seconds not within 1 to 3600" });
        }
        let base = match base.trim() {
            "base" => true,
            "-" => false,
            _ => return Err(GateError::Row { line, what: "a base column that is neither `base` nor `-`" }),
        };
        if base && !command.ends_with("}'") {
            return Err(GateError::Row { line, what: "a `base` row whose last word is no JSON object in single quotes" });
        }
        if !names.insert(name) {
            return Err(GateError::TwoRows { line, name: name.to_owned() });
        }
        rows.push(Row { name: name.to_owned(), seconds, base, command: command.to_owned(), line });
    }
    if rows.is_empty() {
        return Err(GateError::Empty);
    }
    Ok(rows)
}

/// `row`'s command as run: `$BLAZE_SCRIPTS` set to `scripts`, and `base` added to its JSON.
fn command_of(row: &Row, scripts: &str, base: Option<&str>) -> Result<String, GateError> {
    let mut command = row.command.clone();
    if let (true, Some(base)) = (row.base, base) {
        if base.len() < 7 || base.len() > 64 || !base.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(GateError::Base { base: base.to_owned() });
        }
        let prefix = command.strip_suffix("}'").ok_or(GateError::Row {
            line: row.line,
            what: "a `base` row whose last word is no JSON object in single quotes",
        })?;
        command.truncate(prefix.len());
        if !command.trim_end().ends_with('{') {
            command.push_str(", ");
        }
        command.push_str(&format!("\"base\": \"{base}\"}}'"));
    }
    // The directory in single quotes, each `'` closed, escaped and reopened.
    let quoted = scripts.replace('\'', r"'\''");
    Ok(format!("BLAZE_SCRIPTS='{quoted}'; export BLAZE_SCRIPTS; {command}"))
}

/// Whether `text` starts a check: a script, Python, bun or cargo.
fn runs_a_check(text: &str) -> Option<&'static str> {
    if text.contains("BLAZE_SCRIPTS/") || text.contains("$bin/") {
        return Some("calls a script");
    }
    if text.contains("uv run") || text.contains("python") {
        return Some("runs Python");
    }
    if text.split_whitespace().any(|word| word == "bun" || word == "bunx") {
        return Some("runs bun");
    }
    if text.split_whitespace().any(|word| word == "cargo") {
        return Some("runs cargo");
    }
    None
}

/// Whether `text` is a call of the runner's `run`.
fn is_gate_run(text: &str) -> bool {
    text.replace("\\\n", "").lines().any(|line| {
        line.trim_start().strip_prefix("\"$BLAZE_SCRIPTS/gate\"").is_some_and(|args| {
            args.starts_with(char::is_whitespace) && args.contains(r#"\"command\": \"run\""#)
        })
    })
}

/// A step of a job: its first line, its name and its run text (empty for a `uses:` step).
struct Step {
    line: usize,
    name: Option<String>,
    run: String,
}

/// The indentation of `line`.
fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The value of `key:` on `line` (after an optional `- `), when the line holds it.
fn key_value<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let body = line.trim_start();
    let body = body.strip_prefix("- ").unwrap_or(body);
    body.strip_prefix(key)?.strip_prefix(':').map(str::trim)
}

/// The steps of job `job` of the workflow's `lines`: its lines from its `  job:` to the next job.
fn steps_of(lines: &[&str], job: &str) -> Result<Vec<Step>, GateError> {
    let head = format!("  {job}:");
    let start = lines.iter().position(|line| line.trim_end() == head).ok_or(GateError::NoJob)?;
    let end = lines
        .iter()
        .enumerate()
        .skip(start + 1)
        .find(|(_, line)| indent(line) == 2 && !line.trim_start().starts_with('#') && line.trim_end().ends_with(':'))
        .map_or(lines.len(), |(at, _)| at);
    let mut steps: Vec<Step> = Vec::new();
    let mut job_lines = lines.iter().copied().enumerate().take(end).skip(start + 1).peekable();
    while let Some((at, line)) = job_lines.next() {
        if indent(line) == 6 && line.trim_start().starts_with("- ") {
            steps.push(Step { line: at + 1, name: None, run: String::new() });
        }
        let Some(step) = steps.last_mut() else {
            continue;
        };
        if indent(line) <= 8 && !line.trim_start().starts_with('#') {
            if let Some(name) = key_value(line, "name") {
                step.name = Some(name.trim_matches(['\'', '"']).to_owned());
            }
            if let Some(value) = key_value(line, "run") {
                let key_indent = indent(line) + if line.trim_start().starts_with("- ") { 2 } else { 0 };
                if matches!(value, "|" | ">" | "|-" | ">-" | "|+" | ">+") {
                    let mut body = Vec::new();
                    while let Some((_, body_line)) = job_lines.next_if(|(_, next)| next.trim().is_empty() || indent(next) > key_indent) {
                        body.push(body_line.trim());
                    }
                    step.run = body.join(if value.starts_with('>') { " " } else { "\n" });
                    continue;
                }
                step.run = match value.strip_prefix('\'').and_then(|it| it.strip_suffix('\'')) {
                    Some(quoted) => quoted.replace("''", "'"),
                    None => value.to_owned(),
                };
            }
        }
    }
    Ok(steps)
}

/// The workflow's `text`: the `ci` job runs the runner in one step, no other step runs an
/// unlisted check (script, Python, bun, cargo) outside `CI_ONLY_STEPS`, and no job calls another
/// script outside `CI_ONLY_SCRIPTS`.
fn check_workflow(text: &str) -> Result<(), GateError> {
    let lines: Vec<&str> = text.lines().collect();
    let mut gate_steps = 0;
    for step in steps_of(&lines, JOB)? {
        if step.run.is_empty() {
            continue;
        }
        if is_gate_run(&step.run) {
            gate_steps += 1;
            continue;
        }
        if step.name.as_deref().is_some_and(|name| CI_ONLY_STEPS.iter().any(|(it, _)| *it == name)) {
            continue;
        }
        if let Some(what) = runs_a_check(&step.run) {
            let first = step.run.lines().next().unwrap_or_default().to_owned();
            return Err(GateError::Step { line: step.line, what, text: first });
        }
    }
    if gate_steps != 1 {
        return Err(GateError::GateSteps { count: gate_steps });
    }
    for (at, line) in lines.iter().enumerate() {
        let mut rest = *line;
        while let Some((_, after)) = rest.split_once("$BLAZE_SCRIPTS/") {
            rest = after;
            let script: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-').collect();
            if !CI_ONLY_SCRIPTS.iter().any(|(it, _)| *it == script) {
                return Err(GateError::Script { line: at + 1, script });
            }
        }
    }
    Ok(())
}

fn unread(path: &Path, cause: std::io::Error) -> GateError {
    GateError::Unread { path: path.to_owned(), why: cause.to_string() }
}

fn read(path: &Path) -> Result<String, GateError> {
    std::fs::read_to_string(path).map_err(|e| unread(path, e))
}

fn read_regular(path: &Path) -> Result<String, GateError> {
    let mut file = std::fs::File::open(path).map_err(|e| unread(path, e))?;
    if !file.metadata().map_err(|e| unread(path, e))?.is_file() {
        return Err(stage1_error(path, 1, "expected a regular file"));
    }
    let mut text = String::new();
    file.read_to_string(&mut text).map_err(|e| unread(path, e))?;
    Ok(text)
}

fn stage1_error(path: &Path, line: usize, why: impl Into<String>) -> GateError {
    GateError::Stage1 { path: path.to_owned(), line, why: why.into() }
}

type Stage1Graph<'a> = BTreeMap<&'a str, (usize, BTreeSet<&'a str>)>;

fn parse_stage1_graph(text: &str) -> Result<Stage1Graph<'_>, GateError> {
    let path = Path::new(STAGE1_GRAPH);
    let mut graph = BTreeMap::new();
    for (at, row) in text.lines().enumerate() {
        let mut names = row.split_whitespace();
        let pkg = names.next().ok_or_else(|| stage1_error(path, at + 1, "empty graph row"))?;
        let validate = |name: &str| {
            if !name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')) {
                return Err(stage1_error(path, at + 1, format!("invalid crate name {name:?}")));
            }
            Ok(())
        };
        validate(pkg)?;
        let mut edges = BTreeSet::new();
        for dep in names {
            validate(dep)?;
            if !edges.insert(dep) {
                return Err(stage1_error(path, at + 1, format!("duplicate edge {pkg} -> {dep}")));
            }
        }
        if graph.insert(pkg, (at + 1, edges)).is_some() {
            return Err(stage1_error(path, at + 1, format!("duplicate package {pkg}")));
        }
    }
    if graph.is_empty() {
        return Err(stage1_error(path, 1, "empty graph"));
    }
    if !graph.contains_key(BOOTSTRAP) {
        return Err(stage1_error(path, 1, format!("missing {BOOTSTRAP} row")));
    }
    for (pkg, (line, edges)) in &graph {
        for &dep in edges {
            if !graph.contains_key(dep) {
                return Err(stage1_error(path, *line, format!("missing row for {pkg} -> {dep}")));
            }
        }
    }
    let mut pending = vec![(BOOTSTRAP, false)];
    let mut active = BTreeSet::new();
    let mut reached = BTreeSet::new();
    while let Some((pkg, leaving)) = pending.pop() {
        if leaving {
            active.remove(pkg);
            reached.insert(pkg);
        } else if !reached.contains(pkg) && let Some((line, edges)) = graph.get(pkg) {
            if !active.insert(pkg) {
                return Err(stage1_error(path, *line, format!("dependency cycle through {pkg}")));
            }
            pending.push((pkg, true));
            pending.extend(edges.iter().map(|&dep| (dep, false)));
        }
    }
    for (&pkg, (line, _)) in &graph {
        if !reached.contains(pkg) {
            return Err(stage1_error(path, *line, format!("{pkg} is unreachable from {BOOTSTRAP}")));
        }
    }
    Ok(graph)
}

const STAGE1_BLAZE_DEFAULT: &str = "blaze-2026.11";

fn stage1_edition_error(pkg: &str, edition: &str) -> Option<String> {
    (edition.starts_with("blaze-")
        && (edition != STAGE1_BLAZE_DEFAULT || !STAGE1_BLAZE_2026_11_ALLOWLIST.contains(&pkg)))
        .then(|| format!(
            "{pkg} cannot adopt {edition} in Stage-1; use edition.workspace = true or move it out of the bootstrap graph"
        ))
}

/// The workspace has no package name here. Resolve source positions only on rejection.
fn check_stage1_manifest(
    path: &Path,
    text: &str,
    member: Option<(&str, &toml::Table)>,
    graph: &Stage1Graph<'_>,
) -> Result<toml::Table, GateError> {
    let invalid = |e: toml::Error| stage1_error(path, e.line_col(text).0, e.display(text).to_string());
    let doc = toml::parse(text).map_err(invalid)?;
    let refuse = |keys: &[&str], why: &str| {
        let location = toml::with_read(text, |doc| {
            keys.iter().try_fold(doc.root(), |node, key| node.get(key)).map_or(1, |node| node.line_col().0)
        });
        match location {
            Ok(line) => stage1_error(path, line, why),
            Err(e) => invalid(e),
        }
    };
    for key in ["build-dependencies", "build_dependencies"] {
        if doc.get(key).and_then(Value::as_map).is_some_and(|deps| !deps.is_empty()) {
            return Err(refuse(&[key], "remove build dependencies"));
        }
        if let Some(targets) = doc.get("target").and_then(Value::as_map) {
            for (cfg, target) in targets.iter() {
                if target.get(key).and_then(Value::as_map).is_some_and(|deps| !deps.is_empty()) {
                    return Err(refuse(&["target", cfg, key], "remove target build dependencies"));
                }
            }
        }
    }
    let Some((pkg, workspace)) = member else {
        let edition = doc.get("workspace").and_then(|ws| ws.get("package"))
            .and_then(|p| p.get("edition")).and_then(Value::as_str);
        if edition.is_some_and(|s| s.starts_with("blaze-")) {
            return Err(refuse(&["workspace", "package", "edition"], "keep the inherited workspace edition on Rust"));
        }
        return Ok(doc);
    };
    let package = doc.get("package").and_then(Value::as_map)
        .ok_or_else(|| stage1_error(path, 1, "missing [package] table"))?;
    if package.get("name").and_then(Value::as_str) != Some(pkg) {
        return Err(refuse(&["package", "name"], &format!("expected package.name = {pkg:?}")));
    }
    if package.get("build").is_some_and(|v| !matches!(v, Value::Bool(false))) {
        return Err(refuse(&["package", "build"], "remove the build script or set build = false"));
    }
    if let Some(lib) = doc.get("lib") {
        for key in ["proc-macro", "proc_macro"] {
            if lib.get(key).and_then(Value::as_bool) == Some(true) {
                return Err(refuse(&["lib", key], "proc macros cannot run under mblaze"));
            }
        }
        for key in ["crate-type", "crate_type"] {
            if lib.get(key).and_then(Value::as_list)
                .is_some_and(|kinds| kinds.iter().any(|v| v.as_str() == Some("proc-macro")))
            {
                return Err(refuse(&["lib", key], "proc macros cannot run under mblaze"));
            }
        }
    }
    if let Some(edition) = package.get("edition").and_then(Value::as_str)
        && let Some(why) = stage1_edition_error(pkg, edition)
    {
        return Err(refuse(&["package", "edition"], &why));
    }
    let inherited = workspace.get("workspace").and_then(|ws| ws.get("dependencies"));
    let check_deps = |cfg: Option<&str>, deps: &toml::Table| {
        for (key, dep) in deps.iter() {
            // tools/mblaze/tests/stage1_graph.awk verifies optional feature activation.
            if dep.get("optional").and_then(Value::as_bool) == Some(true) {
                continue;
            }
            let reject = |why: &str| match cfg {
                Some(target) => refuse(&["target", target, "dependencies", key], why),
                None => refuse(&["dependencies", key], why),
            };
            let from_workspace = dep.get("workspace").and_then(Value::as_bool) == Some(true);
            let spec = if from_workspace {
                if dep.get("path").is_some() {
                    return Err(reject("cannot override an inherited dependency path"));
                }
                inherited.and_then(|deps| deps.get(key)).ok_or_else(|| {
                    reject(&format!("missing [workspace.dependencies].{key}"))
                })?
            } else {
                dep
            };
            let name = spec.get("package").and_then(Value::as_str).unwrap_or(key);
            // Non-bootstrap rows omit some direct edges, so enforce closure membership there.
            if !graph.contains_key(name)
                || (pkg == BOOTSTRAP && !graph.get(pkg).is_some_and(|(_, edges)| edges.contains(name)))
            {
                return Err(reject(&format!("add required dependency {pkg} -> {name} to {STAGE1_GRAPH}")));
            }
            if [dep, spec].iter().any(|d| d.get("git").is_some() || d.get("registry").is_some()) {
                return Err(reject("Stage-1 dependencies cannot use git or a registry"));
            }
            let relative = spec.get("path").and_then(Value::as_str)
                .ok_or_else(|| reject(&format!("dependency {key} requires a local path to crates/{name}")))?;
            let dir = path.parent().ok_or_else(|| reject("missing manifest directory"))?;
            let root = dir.parent().and_then(Path::parent).ok_or_else(|| reject("expected crates/<pkg>/Cargo.toml"))?;
            let base = if from_workspace { root } else { dir };
            let candidate = base.join(relative);
            if normalized(&candidate) != root.join("crates").join(name) {
                return Err(reject(&format!("dependency {key} must point to crates/{name}, found {relative:?}")));
            }
            // A symlink followed by .. can change the meaning of a lexical cancellation.
            if Path::new(relative).components().skip_while(|c| *c == std::path::Component::ParentDir)
                .any(|c| c == std::path::Component::ParentDir)
                && !stage1_kind(root, &candidate)?.is_some_and(|kind| kind.is_dir())
            {
                return Err(reject(&format!("expected a dependency directory at {relative:?}")));
            }
        }
        Ok(())
    };
    if let Some(deps) = doc.get("dependencies").and_then(Value::as_map) {
        check_deps(None, deps)?;
    }
    if let Some(targets) = doc.get("target").and_then(Value::as_map) {
        for (cfg, target) in targets.iter() {
            // Only the model checker enables blaze_check.
            let tokens = stage1_tokens(path, cfg)?;
            if !tokens.iter().map(|t| t.syntax()).eq(["cfg", "(", "blaze_check", ")"])
                && let Some(deps) = target.get("dependencies").and_then(Value::as_map)
            {
                check_deps(Some(cfg), deps)?;
            }
        }
    }
    Ok(doc)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage1TokKind {
    Ident,
    RawIdent,
    Punct,
    Literal,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Stage1Token<'s> {
    kind: Stage1TokKind,
    text: &'s str,
    line: usize,
}

impl<'s> Stage1Token<'s> {
    // Opaque tokens occupy a slot but can never spell a keyword or delimiter.
    fn syntax(self) -> &'s str {
        match self.kind {
            Stage1TokKind::Ident | Stage1TokKind::Punct => self.text,
            Stage1TokKind::RawIdent | Stage1TokKind::Literal | Stage1TokKind::Other => "",
        }
    }
}

fn stage1_tokens<'s>(path: &Path, source: &'s str) -> Result<Vec<Stage1Token<'s>>, GateError> {
    let mut tokens = Vec::new();
    let mut rest = source;
    let mut line = 1;
    for tok in tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(tok.len).map_err(|e| stage1_error(path, line, e.to_string()))?;
        let (text, tail) = rest.split_at_checked(len)
            .ok_or_else(|| stage1_error(path, line, "invalid lexer token boundary"))?;
        rest = tail;
        let kind = match tok.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
            | TokenKind::Frontmatter { .. } | TokenKind::Eof => None,
            TokenKind::Ident => Some(Stage1TokKind::Ident),
            TokenKind::RawIdent => Some(Stage1TokKind::RawIdent),
            TokenKind::Literal { .. } => Some(Stage1TokKind::Literal),
            TokenKind::InvalidIdent | TokenKind::ForcedKeywordIdent | TokenKind::UnknownPrefix
            | TokenKind::UnknownPrefixLifetime | TokenKind::RawLifetime | TokenKind::GuardedStrPrefix
            | TokenKind::Lifetime { .. } | TokenKind::Unknown => Some(Stage1TokKind::Other),
            TokenKind::Semi | TokenKind::Comma | TokenKind::Dot | TokenKind::OpenParen
            | TokenKind::CloseParen | TokenKind::OpenBrace | TokenKind::CloseBrace
            | TokenKind::OpenBracket | TokenKind::CloseBracket | TokenKind::At | TokenKind::Pound
            | TokenKind::Tilde | TokenKind::Question | TokenKind::Colon | TokenKind::Dollar
            | TokenKind::Eq | TokenKind::Bang | TokenKind::Lt | TokenKind::Gt | TokenKind::Minus
            | TokenKind::And | TokenKind::Or | TokenKind::Plus | TokenKind::Star | TokenKind::Slash
            | TokenKind::Caret | TokenKind::Percent => Some(Stage1TokKind::Punct),
        };
        if let Some(kind) = kind {
            tokens.push(Stage1Token { kind, text, line });
        }
        line += text.bytes().filter(|&b| b == b'\n').count();
    }
    Ok(tokens)
}

fn is_test_only_cfg(predicate: &[Stage1Token<'_>]) -> bool {
    !cfg_can_hold_without_test(predicate)
}

fn cfg_can_hold_without_test(tokens: &[Stage1Token<'_>]) -> bool {
    // Keep both possibilities so negating an unknown predicate stays unknown.
    let mut stack = Vec::new();
    let (mut op, mut value) = ("all", (true, false));
    let mut words = tokens.iter().map(|t| t.syntax()).peekable();
    while let Some(word) = words.next() {
        if word == "," {
            continue;
        }
        let (t, f) = if word == ")" {
            let Some(parent) = stack.pop() else { return true };
            let result = value;
            (op, value) = parent;
            result
        } else if words.peek() == Some(&"(") {
            words.next();
            stack.push((op, value));
            op = word;
            value = match op {
                "all" => (true, false),
                "any" => (false, true),
                _ => (true, true),
            };
            continue;
        } else if words.peek() == Some(&"=") {
            words.next();
            words.next();
            (true, true)
        } else {
            (word != "test", true)
        };
        let (may_true, may_false) = value;
        value = match op {
            "all" => (may_true && t, may_false || f),
            "any" => (may_true || t, may_false && f),
            "not" => (f, t),
            _ => (true, true),
        };
    }
    !stack.is_empty() || value.0
}

fn after_visibility<'a, 's>(tokens: &'a [Stage1Token<'s>]) -> &'a [Stage1Token<'s>] {
    let [first, rest @ ..] = tokens else { return tokens };
    if first.syntax() != "pub" {
        return tokens;
    }
    if let [open, scope @ ..] = rest
        && open.syntax() == "("
        && let Some(end) = scope.iter().position(|t| t.syntax() == ")")
    {
        return scope.split_at(end + 1).1;
    }
    rest
}

fn has_fn_after_modifiers(tokens: &[Stage1Token<'_>]) -> bool {
    let mut rest = tokens.iter().peekable();
    while let Some(token) = rest.next() {
        match token.syntax() {
            "const" | "async" | "gen" | "unsafe" | "final" | "safe" | "default" | "pure"
            | "comptime" | "ghost" | "spec" | "proof" => {}
            "extern" => {
                rest.next_if(|t| t.kind == Stage1TokKind::Literal);
            }
            word => return word == "fn",
        }
    }
    false
}

fn is_condition_block_prev(prev: &str) -> bool {
    matches!(prev,
        "if" | "while" | "for" | "match" | "in" | "const" | "unsafe" | "loop" | "=" | "!" | "&" | "|" | "+"
        | "-" | "*" | "/" | "%" | "^" | "<" | ">" | "," | "(")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage1Scope {
    File,
    TypeDef,
    Generics,
    Block,
}

/// Consume one outer attribute or one test item, keeping nested delimiters local.
fn stage1_end(tokens: &[Stage1Token<'_>], attribute: bool, scope: Stage1Scope) -> Option<usize> {
    let body = after_visibility(tokens);
    let mut head = body.iter().peekable();
    if head.peek().map(|t| t.syntax()) == Some("mut") {
        head.next();
    }
    let first = head.next()?.syntax();
    let control = matches!(first, "if" | "while" | "for" | "match");
    let in_generics = scope == Stage1Scope::Generics;
    let in_type_def = scope == Stage1Scope::TypeDef;
    let saw_colon = in_type_def && head.peek().is_some_and(|t| t.syntax() == ":")
        && !head.clone().nth(1).is_some_and(|t| t.syntax() == ":");
    let semicolon = matches!(first, "let" | "static" | "use" | "type")
        || (first == "const" && !has_fn_after_modifiers(body) && head.peek().map(|t| t.syntax()) != Some("{"));
    let const_param = first == "const" && semicolon && in_generics;
    // Inspect only the declaration head. A field can itself have a function-pointer type.
    let mut keyword = first;
    while matches!(keyword, "unsafe" | "async" | "default" | "const") {
        keyword = head.next()?.syntax();
    }
    if keyword == "extern" {
        if head.peek().is_some_and(|t| t.kind == Stage1TokKind::Literal) {
            head.next();
        }
        if head.peek().map(|t| t.syntax()) == Some("fn") {
            keyword = head.next()?.syntax();
        }
    }
    let item = matches!(first, "const" | "static" | "type")
        || matches!(keyword, "impl" | "struct" | "enum" | "trait")
        || (keyword == "fn" && head.peek().is_some_and(|t| matches!(t.kind, Stage1TokKind::Ident | Stage1TokKind::RawIdent)));
    let mut depth = 0usize;
    let mut angle = 0usize;
    let mut expression = false;
    let mut cast_type = false;
    let mut condition_block = false;
    let mut in_pattern = first == "for";
    let mut prev_closed_generic = false;
    let (mut before_prev, mut prev) = ("", "");
    let mut words = tokens.iter().map(|t| t.syntax()).enumerate().peekable();
    while let Some((at, word)) = words.next() {
        let mut closed_generic = false;
        if depth == 0 && !attribute {
            if word == "let" && matches!(first, "if" | "while") {
                in_pattern = true;
            } else if matches!(word, "=" | "in") {
                in_pattern = false;
            }
            // Count nested type arguments (including <<T ...> ...> and >>) one token at
            // a time. Operators in initializers, match arms and braced consts are opaque.
            let turbofish = word == "<" && (before_prev, prev) == (":", ":");
            if angle == 0 {
                // A cast admits type arguments without a turbofish. Keep pointer and
                // reference prefixes only where the cast still expects a type.
                if word == "as" && (control || expression || (!item && !saw_colon && first != "use")) {
                    cast_type = true;
                } else if matches!(word, "{" | "[" | ";" | "," | "]" | "=" | "+" | "/"
                    | "%" | "^" | "|" | "!" | "." | "?")
                    || (word == "-" && words.peek().map(|(_, s)| *s) != Some(">"))
                    || (word == ">" && prev != "-")
                    || (word == "<" && words.peek().is_some_and(|(_, s)| *s == "="))
                    || (matches!(word, "*" | "&") && !matches!(prev, "as" | "const" | "mut" | "&"))
                {
                    cast_type = false;
                }
            }
            // Tuple fields and generic bounds admit type arguments without a colon.
            if item || in_type_def || in_generics || turbofish || angle > 0 || cast_type {
                let next = words.peek().map(|(_, s)| *s);
                if angle == 0 && word == "=" && first != "type" && (!in_generics || const_param) {
                    expression = true;
                }
                if word == "<" && next != Some("=") && (!expression || turbofish || angle > 0 || cast_type) {
                    angle += 1;
                } else if word == ">" && !matches!(prev, "-" | "=") {
                    closed_generic = angle == 1;
                    angle = angle.saturating_sub(1);
                }
            }
            if angle == 0 {
                if word == ";" || (word == "," && (const_param || (!item && !semicolon))) {
                    return Some(at + 1);
                }
                if matches!(word, ")" | "]" | "}")
                    || (word == ">" && !matches!(prev, "-" | "=") && !closed_generic
                        && (const_param || (in_generics && !item && !semicolon && !control && !expression)))
                {
                    return Some(at);
                }
            }
        }
        if matches!(word, "(" | "[" | "{") {
            if depth == 0 && word == "{" {
                condition_block = control && !prev_closed_generic && is_condition_block_prev(prev);
            }
            depth += 1;
        } else if matches!(word, ")" | "]" | "}") {
            depth = depth.checked_sub(1)?;
            if depth == 0 && angle == 0 {
                if attribute && word == "]" {
                    return Some(at + 1);
                }
                if !attribute && !semicolon && word == "}" && !condition_block {
                    let next = words.peek().map(|(_, s)| *s);
                    let continues_control = control && (matches!(next, Some("=" | "in" | "else"))
                        || (in_pattern && next == Some("|")));
                    // A struct pattern ends before the arm's arrow. A following
                    // production if statement has a block before any arm arrow.
                    let arrow = next == Some("=") && words.clone().nth(1).is_some_and(|(_, s)| s == ">");
                    let guard = next == Some("if") && words.clone().zip(words.clone().skip(1))
                        .take_while(|((_, s), _)| !matches!(*s, "{" | "}" | ";" | ","))
                        .any(|((_, a), (_, b))| (a, b) == ("=", ">"));
                    if !continues_control && !arrow && !guard {
                        return Some(at + 1);
                    }
                }
            }
        }
        (before_prev, prev) = (prev, word);
        prev_closed_generic = closed_generic;
    }
    None
}

fn stage1_blaze_attr<'s>(tokens: &[Stage1Token<'s>]) -> Option<&'s str> {
    let tokens = if let [a, b, rest @ ..] = tokens && (a.syntax(), b.syntax()) == (":", ":") {
        rest
    } else {
        tokens
    };
    let [blaze, a, b, attr, ..] = tokens else { return None };
    (matches!(blaze.text, "blaze" | "r#blaze") && (a.syntax(), b.syntax()) == (":", ":"))
        .then(|| attr.text.strip_prefix("r#").unwrap_or(attr.text))
}

fn check_stage1_cfg_attr(path: &Path, args: &[Stage1Token<'_>]) -> Result<(), GateError> {
    let mut pending = vec![args];
    while let Some(args) = pending.pop() {
        let mut depth = 0usize;
        let mut parts = args.split(|token| match token.syntax() {
            "(" | "[" | "{" => { depth += 1; false }
            ")" | "]" | "}" => { depth = depth.saturating_sub(1); false }
            word => word == "," && depth == 0,
        });
        if parts.next().is_some_and(is_test_only_cfg) {
            continue;
        }
        for payload in parts {
            let [key, next, ..] = payload else { continue };
            if matches!(key.text, "path" | "r#path") && next.syntax() == "=" {
                return Err(stage1_error(path, key.line, "mblaze does not support cfg_attr(..., path = ...) in Stage-1"));
            }
            if let Some(name @ ("reflect" | "test" | "edition")) = stage1_blaze_attr(payload) {
                return Err(stage1_error(path, key.line, format!("mblaze cannot expand #[blaze::{name}]")));
            }
            if let [_, _, nested @ .., end] = payload
                && matches!(key.text, "cfg_attr" | "r#cfg_attr") && (next.syntax(), end.syntax()) == ("(", ")")
            {
                pending.push(nested);
            }
        }
    }
    Ok(())
}

fn check_stage1_prefix(path: &Path, input: &[Stage1Token<'_>]) -> Result<(), GateError> {
    let [first, second, tail @ ..] = input else { return Ok(()) };
    let (left, right) = (first.syntax(), second.syntax());
    if matches!(left, "async" | "comptime" | "proof" | "ghost" | "spec") && has_fn_after_modifiers(input) {
        return Err(stage1_error(path, first.line, format!("mblaze does not support `{left} fn`")));
    }
    if left == "async" {
        let prefix = if right == "gen" { tail } else { input.split_at(1).1 };
        let Some((next, tail)) = prefix.split_first() else { return Ok(()) };
        let right = next.syntax();
        if matches!(right, "{" | "|")
            || (right == "move" && tail.first().is_some_and(|t| matches!(t.syntax(), "{" | "|")))
        {
            return Err(stage1_error(path, first.line, "mblaze does not support async blocks or closures"));
        }
    }
    if (left, right) == ("#", "[")
        && let Some(name @ ("reflect" | "test")) = stage1_blaze_attr(tail)
    {
        return Err(stage1_error(path, first.line, format!("mblaze cannot expand #[blaze::{name}]")));
    }
    if matches!((left, right), ("ghost", "let") | ("inline" | "comptime", "for") | (".", "await"))
    {
        let space = if left == "." { "" } else { " " };
        return Err(stage1_error(path, first.line, format!("mblaze does not support `{left}{space}{right}`")));
    }
    Ok(())
}

struct Stage1Source {
    path: PathBuf,
    // Flat foo.rs owns foo/, while crate roots and explicit paths own their parent.
    dir: PathBuf,
}

impl Stage1Source {
    fn root(path: PathBuf) -> Self {
        Self { dir: path.parent().unwrap_or(Path::new("")).to_owned(), path }
    }
}

fn stage1_path_literal(path: &Path, token: Stage1Token<'_>) -> Result<String, GateError> {
    let raw = token.text.strip_prefix('r');
    if token.kind == Stage1TokKind::Literal
        && let Some((hashes, body)) = raw.unwrap_or(token.text).split_once('"')
        && hashes.bytes().all(|b| b == b'#')
        && let Some(value) = body.strip_suffix(hashes).and_then(|s| s.strip_suffix('"'))
    {
        if value.is_empty() {
            return Err(stage1_error(path, token.line, "empty #[path] literal"));
        }
        if raw.is_some() {
            return Ok(value.to_owned());
        }
        let invalid = || stage1_error(path, token.line, "unsupported escape in #[path]");
        let mut chars = value.chars();
        let mut decoded = String::new();
        while let Some(c) = chars.next() {
            if c != '\\' {
                decoded.push(c);
                continue;
            }
            decoded.push(match chars.next() {
                Some(c @ ('\\' | '"')) => c,
                Some('x') => {
                    let mut digit = || chars.next().and_then(|c| c.to_digit(16)).ok_or_else(invalid);
                    let code = digit()? * 16 + digit()?;
                    char::from_u32(code).filter(char::is_ascii).ok_or_else(invalid)?
                }
                Some(_) | None => return Err(invalid()),
            });
        }
        return Ok(decoded);
    }
    Err(stage1_error(path, token.line, "expected a plain or raw string for #[path]"))
}

fn check_stage1_source(
    file: &Stage1Source,
    source: &str,
    exists: &impl Fn(&Path) -> Result<bool, GateError>,
) -> Result<Vec<Stage1Source>, GateError> {
    let path = file.path.as_path();
    let tokens = stage1_tokens(path, source)?;
    let mut input = tokens.as_slice();
    let mut children = Vec::new();
    let mut scopes: Vec<(usize, PathBuf)> = Vec::new();
    let mut depth = 0usize;
    let mut forbid_structs = false;
    let mut in_cond_pattern = false;
    let mut expr_angle = 0usize;
    let mut prev_closed_expr_generic = false;
    let mut cast_type = false;
    let mut scope_stack: Vec<Stage1Scope> = vec![Stage1Scope::File];
    // The suffix length marks the exact position after the item name (or impl).
    let mut pending_header: Option<(&str, usize)> = None;
    let mut angle = 0usize;
    struct Delimiter<'a> {
        close: &'static str,
        enum_body: bool,
        condition: bool,
        expr_angle: usize,
        header: Option<(&'a str, usize)>,
        angle: usize,
    }
    let mut outer: Vec<Delimiter<'_>> = Vec::new();
    'scan: while let Some(start) = input.first() {
        let scope = *scope_stack.last().ok_or_else(|| stage1_error(path, start.line, "missing source scope"))?;
        let mut test_only = false;
        let mut cfg_attrs = Vec::new();
        let mut override_path = None;
        let mut attrs = input;
        while let [hash, next, ..] = input
            && hash.syntax() == "#"
        {
            let inner = next.syntax() == "!";
            let attr_start = input.split_at(usize::from(inner)).1;
            if !matches!(attr_start, [_, open, ..] if open.syntax() == "[") {
                break;
            }
            let end = stage1_end(attr_start, true, scope).ok_or_else(|| stage1_error(path, hash.line, "unclosed attribute"))?;
            let (attr, rest) = attr_start.split_at(end);
            if inner && let [_, _, body @ .., _] = attr {
                match stage1_blaze_attr(body) {
                    Some("edition") => return Err(stage1_error(path, hash.line, "mblaze ignores source-level blaze::edition overrides")),
                    Some(name @ ("reflect" | "test")) => return Err(stage1_error(path, hash.line, format!("mblaze cannot expand #![blaze::{name}]"))),
                    Some(_) | None => {}
                }
            }
            if let [_, _, cfg, left, args @ .., right, _] = attr
                && matches!(cfg.text, "cfg_attr" | "r#cfg_attr") && (left.syntax(), right.syntax()) == ("(", ")")
            {
                if inner {
                    check_stage1_cfg_attr(path, args)?;
                } else {
                    cfg_attrs.push(args);
                }
            }
            if let [_, _, cfg, left, predicate @ .., right, _] = attr
                && matches!(cfg.text, "cfg" | "r#cfg") && (left.syntax(), right.syntax()) == ("(", ")")
                && is_test_only_cfg(predicate)
            {
                if inner {
                    if depth == 0 {
                        return Ok(Vec::new());
                    }
                    // Leave the enclosing brace for the normal module scope pop.
                    let mut nested = 0usize;
                    input = rest;
                    while let Some((token, tail)) = input.split_first() {
                        if token.syntax() == "{" {
                            nested += 1;
                        } else if token.syntax() == "}" {
                            if nested == 0 {
                                continue 'scan;
                            }
                            nested -= 1;
                        }
                        input = tail;
                    }
                    return Err(stage1_error(path, hash.line, "unclosed cfg(test) block"));
                }
                test_only = true;
            }
            if !inner && let [_, _, key, eq, value, _] = attr
                && matches!(key.text, "path" | "r#path") && eq.syntax() == "="
            {
                override_path = Some(*value);
            }
            input = rest;
        }
        if test_only {
            let end = stage1_end(input, false, scope).filter(|&n| n > 0)
                .ok_or_else(|| stage1_error(path, start.line, "incomplete cfg(test) item"))?;
            input = input.split_at(end).1;
            continue;
        }
        for args in cfg_attrs {
            check_stage1_cfg_attr(path, args)?;
        }
        while attrs.len() > input.len() {
            check_stage1_prefix(path, attrs)?;
            attrs = attrs.split_at(1).1;
        }
        if let [keyword, ident, delimiter, rest @ ..] = after_visibility(input)
            && keyword.syntax() == "mod"
            && matches!(ident.kind, Stage1TokKind::Ident | Stage1TokKind::RawIdent)
            && matches!(delimiter.syntax(), ";" | "{")
        {
            let name = ident.text.strip_prefix("r#").unwrap_or(ident.text);
            let dir = scopes.last().map_or(&file.dir, |(_, dir)| dir);
            let parent = path.parent().unwrap_or(&file.dir);
            if delimiter.syntax() == "{" && override_path.is_some() && scopes.is_empty() && file.dir != parent {
                return Err(stage1_error(path, keyword.line,
                    "inline #[path] module inside a flat file diverges between rustc and mblaze"));
            }
            let path_dir = if scopes.is_empty() { parent } else { dir };
            let explicit = override_path.map(|token| stage1_path_literal(path, token)).transpose()?
                .map(|relative| path_dir.join(relative));
            if delimiter.syntax() == "{" {
                scopes.push((depth, explicit.unwrap_or_else(|| dir.join(name))));
                scope_stack.push(Stage1Scope::File);
                outer.push(Delimiter { close: "}", enum_body: false, condition: false, header: None, angle, expr_angle });
                expr_angle = 0;
                angle = 0;
                depth += 1;
            } else if let Some(target) = explicit {
                children.push(Stage1Source::root(target));
            } else {
                let base = dir.join(name);
                let mut found = None;
                for candidate in [base.with_extension("rs"), base.join("mod.rs")] {
                    if exists(&candidate)? && found.replace(candidate).is_some() {
                        return Err(stage1_error(path, keyword.line, format!("ambiguous module {name}")));
                    }
                }
                let child = found.ok_or_else(|| stage1_error(path, keyword.line,
                    format!("cannot resolve module {name} under {}", dir.display())))?;
                if matches!(child.file_stem().and_then(|s| s.to_str()), Some("lib" | "main")) {
                    return Err(stage1_error(path, keyword.line, format!("flat module {name} diverges between rustc and mblaze")));
                }
                children.push(Stage1Source { path: child, dir: base });
            }
            pending_header = None;
            forbid_structs = false;
            prev_closed_expr_generic = false;
            cast_type = false;
            input = rest;
            continue;
        }
        let Some((word, rest)) = input.split_first() else { break };
        let preceding = tokens.split_at(tokens.len() - input.len()).0;
        let prev_syntax = preceding.last().map_or("", |t| t.syntax());
        let prev_is_path_sep = matches!(preceding, [.., a, b] if a.syntax() == ":" && b.syntax() == ":");
        if !forbid_structs && matches!(word.syntax(), "ghost" | "proof")
            && rest.first().is_some_and(|t| t.syntax() == "{")
        {
            if !prev_is_path_sep && !matches!(prev_syntax, "." | "mod" | "struct" | "enum" | "trait" | "union") {
                return Err(stage1_error(path, word.line, format!("mblaze does not support `{} {{`", word.text)));
            }
        }
        check_stage1_prefix(path, input)?;
        let syntax = word.syntax();
        let statement_start = matches!(prev_syntax, "" | "{" | "}" | ";" | "]" | "pub" | "unsafe" | "const" | "extern" | "default" | ")");
        if angle == 0 && (scope != Stage1Scope::Block || statement_start) {
            if syntax == "impl" {
                pending_header = Some((syntax, rest.len()));
            } else if matches!(syntax, "struct" | "enum" | "union" | "trait" | "fn" | "type")
                && let [name, tail @ ..] = rest
                && matches!(name.kind, Stage1TokKind::Ident | Stage1TokKind::RawIdent)
            {
                pending_header = Some((syntax, tail.len()));
            }
        }
        let header = pending_header.map(|(kind, _)| kind);
        let after_name = pending_header.is_some_and(|(_, at)| at == input.len());
        let mut closed_expr_generic = false;
        if syntax == "as" && forbid_structs && expr_angle == 0 {
            cast_type = true;
        } else if matches!(syntax, "(" | ")" | "[" | "]" | "{" | "}" | ";" | "," | "=" | "+" | "-"
            | "/" | "%" | "^" | "|" | "!" | "." | "?" | ">")
            || (matches!(syntax, "*" | "&") && !matches!(prev_syntax, "as" | "const" | "mut" | "&"))
        {
            cast_type = false;
        }
        // Parentheses, brackets and condition blocks suspend a condition. Its body ends it.
        match syntax {
            "if" | "while" | "match" => forbid_structs = true,
            "for" if rest.first().is_none_or(|t| t.syntax() != "<") => {
                forbid_structs = true;
                in_cond_pattern = true;
            }
            "let" if matches!(prev_syntax, "if" | "while") => in_cond_pattern = true,
            "=" | "in" => in_cond_pattern = false,
            ">" if prev_syntax == "=" => {
                forbid_structs = false;
                in_cond_pattern = false;
            }
            "<" if angle > 0 || after_name => {
                if angle == 0 {
                    scope_stack.push(Stage1Scope::Generics);
                }
                angle += 1;
            }
            ">" if angle > 0 && !matches!(prev_syntax, "-" | "=") => {
                angle -= 1;
                if angle == 0 {
                    scope_stack.pop();
                    if header == Some("struct") {
                        pending_header = Some(("struct", rest.len()));
                    }
                }
            }
            "<" if (expr_angle > 0 || prev_is_path_sep || cast_type)
                && rest.first().is_none_or(|t| t.syntax() != "=") => expr_angle += 1,
            ">" if expr_angle > 0 && !matches!(prev_syntax, "-" | "=") => {
                closed_expr_generic = expr_angle == 1;
                expr_angle -= 1;
            }
            "(" | "[" | "{" => {
                let body = angle == 0 && (syntax == "{" || (syntax == "(" && after_name && header == Some("struct")));
                let variant = outer.last().is_some_and(|frame| frame.enum_body) && matches!(syntax, "(" | "{")
                    && matches!(preceding, [.., sep, name] if matches!(sep.syntax(), "{" | "," | "]")
                        && matches!(name.kind, Stage1TokKind::Ident | Stage1TokKind::RawIdent));
                scope_stack.push(if variant || (body && matches!(header, Some("struct" | "enum" | "union"))) {
                    Stage1Scope::TypeDef
                } else {
                    Stage1Scope::Block
                });
                let close = if syntax == "(" { ")" } else if syntax == "[" { "]" } else { "}" };
                let condition = forbid_structs && (syntax != "{" || in_cond_pattern
                    || (!prev_closed_expr_generic && is_condition_block_prev(prev_syntax)));
                outer.push(Delimiter {
                    close,
                    enum_body: body && header == Some("enum"),
                    condition,
                    expr_angle,
                    header: if body { None } else { pending_header },
                    angle,
                });
                pending_header = None;
                angle = 0;
                expr_angle = 0;
                forbid_structs = false;
            }
            ")" | "]" | "}" => {
                let Some(frame) = outer.pop() else {
                    return Err(stage1_error(path, word.line, "unexpected closing delimiter"));
                };
                if syntax != frame.close || angle != 0 {
                    return Err(stage1_error(path, word.line, "mismatched closing delimiter"));
                }
                scope_stack.pop();
                forbid_structs = frame.condition;
                expr_angle = frame.expr_angle;
                pending_header = frame.header;
                angle = frame.angle;
            }
            ";" => {
                pending_header = None;
                forbid_structs = false;
                in_cond_pattern = false;
            }
            _ => {}
        }
        prev_closed_expr_generic = closed_expr_generic;
        if word.syntax() == "{" {
            depth += 1;
        } else if word.syntax() == "}" {
            depth = depth.saturating_sub(1);
            if scopes.last().is_some_and(|(at, _)| *at == depth) {
                scopes.pop();
            }
        }
        input = rest;
    }
    if !outer.is_empty() || angle != 0 {
        return Err(stage1_error(path, tokens.last().map_or(1, |t| t.line), "unclosed delimiter"));
    }
    Ok(children)
}

fn normalized(path: &Path) -> PathBuf {
    let mut key = PathBuf::new();
    for component in path.components() {
        if component == std::path::Component::ParentDir && key.file_name().is_some() {
            key.pop();
        } else {
            key.push(component);
        }
    }
    key
}

fn check_stage1_files(
    root: PathBuf,
    exists: impl Fn(&Path) -> Result<bool, GateError>,
    load: impl Fn(&Path) -> Result<String, GateError>,
) -> Result<BTreeSet<(PathBuf, PathBuf)>, GateError> {
    enum Visit {
        Enter(Stage1Source, usize),
        Exit((PathBuf, PathBuf)),
    }
    let mut visited = BTreeMap::new();
    let mut active = BTreeSet::new();
    let mut pending = vec![Visit::Enter(Stage1Source::root(root), 0)];
    while let Some(visit) = pending.pop() {
        let (file, depth) = match visit {
            Visit::Enter(file, depth) => (file, depth),
            Visit::Exit(key) => {
                active.remove(&key);
                continue;
            }
        };
        if depth > 32 {
            return Err(stage1_error(&file.path, 1, "external module nesting exceeds mblaze limit (32)"));
        }
        if !exists(&file.path)? {
            return Err(stage1_error(&file.path, 1, "missing Stage-1 source"));
        }
        // Collapse aliases only after checking every component for symlinks.
        let key = (normalized(&file.path), normalized(&file.dir));
        if active.contains(&key) {
            return Err(stage1_error(&file.path, 1, "circular external module reference"));
        }
        // A deeper alias leaves less room for this module's descendants.
        if visited.get(&key).is_some_and(|&seen| seen >= depth) {
            continue;
        }
        visited.insert(key.clone(), depth);
        active.insert(key.clone());
        pending.push(Visit::Exit(key));
        pending.extend(check_stage1_source(&file, &load(&file.path)?, &exists)?
            .into_iter().map(|child| Visit::Enter(child, depth + 1)));
    }
    Ok(visited.into_keys().collect())
}

/// Inspect parents before probing a candidate, including dangling symlinks.
fn stage1_kind(dir: &Path, path: &Path) -> Result<Option<std::fs::FileType>, GateError> {
    let outside = || stage1_error(path, 1, "expected a source path inside the crate");
    let relative = path.strip_prefix(dir).map_err(|_| outside())?;
    let mut current = dir.to_owned();
    let mut components = relative.components();
    loop {
        let metadata = match std::fs::symlink_metadata(&current) {
            Ok(metadata) => metadata,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(unread(&current, e)),
        };
        if metadata.is_symlink() {
            return Err(stage1_error(&current, 1, "cannot verify a symlink in the source tree"));
        }
        let Some(component) = components.next() else { return Ok(Some(metadata.file_type())) };
        if !metadata.is_dir() {
            return Ok(None);
        }
        match component {
            std::path::Component::Normal(name) => current.push(name),
            std::path::Component::ParentDir if current != dir => { current.pop(); }
            std::path::Component::ParentDir | std::path::Component::RootDir
            | std::path::Component::Prefix(_) => return Err(outside()),
            std::path::Component::CurDir => {}
        }
    }
}

fn check_stage1_roots(dir: &Path, manifest: &toml::Table, workspace: &toml::Table) -> Result<(), GateError> {
    let exists = |path: &Path| stage1_kind(dir, path).map(|kind| kind.is_some_and(|k| k.is_file()));
    let invalid = |why: &str| stage1_error(&dir.join("Cargo.toml"), 1, why);
    let explicit = |path: &Value| path.as_str().map(|s| dir.join(s)).ok_or_else(|| invalid("invalid target path"));
    let package = manifest.get("package").ok_or_else(|| invalid("missing [package] table"))?;
    let pkg = package.get("name").and_then(Value::as_str).ok_or_else(|| invalid("missing package name"))?;
    let declared = package.get("edition").map(|value| {
        if value.get("workspace").and_then(Value::as_bool) == Some(true) {
            workspace.get("workspace").and_then(|ws| ws.get("package"))
                .and_then(|p| p.get("edition")).and_then(Value::as_str)
        } else {
            value.as_str()
        }.unwrap_or("2015")
    });
    let bins = manifest.get("bin").and_then(Value::as_list).unwrap_or_default();
    let autobins = |edition: Option<&str>| package.get("autobins").and_then(Value::as_bool)
        .unwrap_or(edition != Some("2015") || bins.is_empty());
    let mut names = BTreeSet::new();
    let mut roots = BTreeSet::new();
    let mut unresolved = Vec::new();
    let bin = dir.join("src/bin");
    for target in bins {
        let name = target.get("name").and_then(Value::as_str).ok_or_else(|| invalid("missing bin name"))?;
        if !names.insert(name) {
            return Err(invalid(&format!("duplicate binary target {name}")));
        }
        if let Some(path) = target.get("path") {
            roots.insert(explicit(path)?);
        } else {
            unresolved.push(name);
        }
    }
    // Written paths disambiguate multiple candidates but may share a unique root.
    let claimed: BTreeSet<_> = roots.iter().map(|path| normalized(path)).collect();
    for name in unresolved {
        let mut matches = Vec::new();
        for ext in ["rs", "bl"] {
            let flat = bin.join(format!("{name}.{ext}"));
            let nested = bin.join(name).join(format!("main.{ext}"));
            let main = (name == pkg).then(|| dir.join(format!("src/main.{ext}")));
            for path in [flat, nested].into_iter().chain(main) {
                if exists(&path)? {
                    matches.push(path);
                }
            }
        }
        if matches.len() > 1 {
            matches.retain(|path| !claimed.contains(&normalized(path)));
        }
        match matches.len() {
            0 => return Err(invalid(&format!("missing binary root for {name}"))),
            1 => roots.extend(matches),
            _ => return Err(invalid(&format!("ambiguous binary root for {name}"))),
        }
    }
    let discover = |base: PathBuf| ["rs", "bl"].map(|ext| base.with_extension(ext));
    let lib = manifest.get("lib");
    if let Some(path) = lib.and_then(|v| v.get("path")) {
        roots.insert(explicit(path)?);
    } else if lib.is_some() || package.get("autolib").and_then(Value::as_bool) != Some(false) {
        let mut found = 0;
        for path in discover(dir.join("src/lib")) {
            if exists(&path)? {
                found += 1;
                roots.insert(path);
            }
        }
        if found == 0 && lib.is_some() {
            return Err(invalid("missing library root"));
        }
        if found > 1 {
            return Err(invalid("ambiguous library root"));
        }
    }
    // An implicit .bl binary can itself change the edition and enable autobins.
    let mut candidates: Vec<(String, PathBuf)> = Vec::new();
    if autobins(declared) {
        let claimed: BTreeSet<_> = roots.iter().map(|path| normalized(path)).collect();
        let mut candidate = |name: Option<&str>, path: PathBuf| -> Result<(), GateError> {
            if name.is_some_and(|n| names.contains(n)) || claimed.contains(&normalized(&path)) || !exists(&path)? {
                return Ok(());
            }
            let name = name.ok_or_else(|| invalid("invalid binary target name"))?;
            candidates.push((name.to_owned(), path));
            Ok(())
        };
        for path in discover(dir.join("src/main")) {
            candidate(Some(pkg), path)?;
        }
        if stage1_kind(dir, &bin)?.is_some_and(|kind| kind.is_dir()) {
            for entry in std::fs::read_dir(&bin).map_err(|e| unread(&bin, e))? {
                let entry = entry.map_err(|e| unread(&bin, e))?;
                let filename = entry.file_name();
                if filename.as_encoded_bytes().starts_with(b".") {
                    continue;
                }
                let path = entry.path();
                let kind = stage1_kind(dir, &path)?;
                if kind.is_some_and(|k| k.is_dir()) {
                    for main in discover(path.join("main")) {
                        candidate(filename.to_str(), main)?;
                    }
                } else if kind.is_some_and(|k| k.is_file())
                    && matches!(path.extension().and_then(|s| s.to_str()), Some("rs" | "bl"))
                {
                    let name = Path::new(&filename).file_stem().and_then(|s| s.to_str());
                    candidate(name, path)?;
                }
            }
        }
    }
    let edition = declared.unwrap_or_else(|| {
        if roots.iter().chain(candidates.iter().map(|(_, path)| path))
            .any(|path| edition::is_bl_file(&path.to_string_lossy())) {
            STAGE1_BLAZE_DEFAULT
        } else {
            "2015"
        }
    });
    if declared.is_none() && let Some(why) = stage1_edition_error(pkg, edition) {
        return Err(invalid(&why));
    }
    if autobins(Some(edition)) {
        for (name, path) in &candidates {
            if !names.insert(name.as_str()) {
                return Err(invalid(&format!("ambiguous binary root for {name}")));
            }
            roots.insert(path.clone());
        }
    }
    if roots.is_empty() {
        return Err(stage1_error(dir, 1, "no Stage-1 crate roots"));
    }
    for root in roots {
        check_stage1_files(root, exists, read_regular)?;
    }
    Ok(())
}

fn check_stage1_subset(root: &Path) -> Result<usize, GateError> {
    let checked_read = |path: &Path| {
        if !stage1_kind(root, path)?.is_some_and(|kind| kind.is_file()) {
            return Err(stage1_error(path, 1, "expected a regular file"));
        }
        read_regular(path)
    };
    let rows = checked_read(&root.join(STAGE1_GRAPH))?;
    let graph = parse_stage1_graph(&rows)?;
    let workspace = root.join("Cargo.toml");
    let workspace = check_stage1_manifest(&workspace, &checked_read(&workspace)?, None, &graph)?;
    for &pkg in graph.keys() {
        let dir = root.join("crates").join(pkg);
        let manifest = dir.join("Cargo.toml");
        // Checking the manifest from the canonical root also verifies every parent of dir.
        let doc = check_stage1_manifest(&manifest, &checked_read(&manifest)?, Some((pkg, &workspace)), &graph)?;
        let build = dir.join("build.rs");
        if !matches!(doc.get("package").and_then(|p| p.get("build")), Some(Value::Bool(false)))
            && stage1_kind(&dir, &build)?.is_some()
        {
            return Err(stage1_error(&build, 1, "remove build.rs from the mblaze closure"));
        }
        check_stage1_roots(&dir, &doc, &workspace)?;
    }
    Ok(graph.len())
}

/// The list, after the workflow is checked against it.
fn checked(root: &Path) -> Result<Vec<Row>, GateError> {
    let rows = parse_list(&read(&root.join(LIST))?)?;
    check_workflow(&read(&root.join(WORKFLOW))?)?;
    check_stage1_subset(root)?;
    Ok(rows)
}

struct Args {
    command: String,
    scripts: Option<String>,
    base: Option<String>,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "scripts", "base", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["run", "check", "stage1_subset"], None)?,
            scripts: f.str_or_null("scripts")?,
            base: f.str_or_null("base")?,
            root: f.str("root", Some("."))?,
        })
    }
}

fn main_with(it: &Args) {
    let root: PathBuf =
        std::fs::canonicalize(&it.root).unwrap_or_else(|e| fail(SCRIPT, &format!("workspace {}: {e}", it.root)));
    if it.command == "stage1_subset" {
        let count = check_stage1_subset(&root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
        println!("{SCRIPT}: stage1_subset ok ({count} crates)");
        return;
    }
    let rows = checked(&root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    if it.command == "check" {
        println!("{SCRIPT}: {} rows; the `{JOB}` job runs them and no unlisted check", rows.len());
        return;
    }
    let Some(scripts) = it.scripts.as_deref() else {
        fail(SCRIPT, "`run` needs `scripts`, the built scripts' directory");
    };
    let commands: Vec<String> = rows
        .iter()
        .map(|row| command_of(row, scripts, it.base.as_deref()).unwrap_or_else(|e| fail(SCRIPT, &e.to_string())))
        .collect();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).clamp(1, 6).min(rows.len());
    let next = AtomicUsize::new(0);
    // Print results in tools/gate.txt order, flushing any contiguous completed prefix immediately.
    struct Outcome {
        took: f64,
        why: Option<(String, String)>,
    }
    let state: Mutex<(usize, Vec<Option<Outcome>>)> = Mutex::new((0, (0..rows.len()).map(|_| None).collect()));
    let wall = Instant::now();
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..workers {
            let worker = std::thread::Builder::new().spawn_scoped(scope, || {
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some(row) = rows.get(idx) else { break };
                    let command = commands.get(idx).unwrap_or_else(|| fail(SCRIPT, "missing gate command"));
                    let start = Instant::now();
                    let ran = run_within(&["bash", "-euo", "pipefail", "-c", command], &root, Duration::from_secs(row.seconds));
                    let took = start.elapsed().as_secs_f64();
                    let why = match ran {
                        Ok(Some(ran)) if ran.status == 0 => None,
                        Ok(Some(ran)) => Some((format!("exit {}", ran.status), format!("{}{}", ran.out(), ran.err()))),
                        Ok(None) => Some((format!("passed its {} s", row.seconds), String::new())),
                        Err(e) => Some(("did not start".to_owned(), e)),
                    };
                    {
                        let mut guard = state.lock().unwrap_or_else(|e| fail(SCRIPT, &format!("gate results: {e}")));
                        let slot = guard.1.get_mut(idx).unwrap_or_else(|| fail(SCRIPT, "missing gate result slot"));
                        *slot = Some(Outcome { took, why });
                        while let Some(r) = rows.get(guard.0) {
                            let cur = guard.0;
                            let Some(done) = guard.1.get(cur).and_then(Option::as_ref) else {
                                break;
                            };
                            match &done.why {
                                None => println!("ok    {:<28} {:6.1} s", r.name, done.took),
                                Some((what, output)) => {
                                    println!("FAIL  {:<28} {:6.1} s  ({what}; {LIST}:{})", r.name, done.took, r.line);
                                    let lines: Vec<&str> = output.lines().collect();
                                    for line in lines.iter().skip(lines.len().saturating_sub(TAIL)) {
                                        println!("      {line}");
                                    }
                                }
                            }
                            guard.0 += 1;
                        }
                    }
                }
            }).unwrap_or_else(|e| fail(SCRIPT, &format!("start gate worker: {e}")));
            handles.push(worker);
        }
        for worker in handles {
            worker.join().unwrap_or_else(|_| fail(SCRIPT, "gate worker panicked"));
        }
    });
    let mut failed: Vec<&str> = Vec::new();
    {
        let guard = state.lock().unwrap_or_else(|_| fail(SCRIPT, "gate results lock poisoned"));
        for (row, done) in rows.iter().zip(guard.1.iter()) {
            if done.as_ref().map_or(true, |d| d.why.is_some()) {
                failed.push(&row.name);
            }
        }
    }
    if !failed.is_empty() {
        fail(SCRIPT, &format!("{} of {} failed: {}", failed.len(), rows.len(), failed.join(", ")));
    }
    println!("{SCRIPT}: every one of {} rows passed in {:.1} s ({workers} workers)", rows.len(), wall.elapsed().as_secs_f64());
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

fn stage1_tree_selftest() -> std::io::Result<()> {
    use std::fs;

    let tmp = blaze_script::TempDir::new("gate-stage1-")?;
    let root = tmp.path().canonicalize()?;
    let dir = root.join("crates").join(BOOTSTRAP);
    let graph = root.join(STAGE1_GRAPH);
    fs::create_dir_all(&graph)?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { path, why, .. })
        if path == graph && why == "expected a regular file"), "reject a directory in place of the graph");
    fs::remove_dir(&graph)?;
    fs::write(graph, BOOTSTRAP)?;
    fs::write(root.join("Cargo.toml"), "[workspace]")?;
    fs::create_dir_all(dir.join("src/bin/tool"))?;
    let manifest = |fields: &str| fs::write(dir.join("Cargo.toml"),
        format!("[package]\nname = '{BOOTSTRAP}'\n{fields}\n"));
    let rejected = |relative: &str| matches!(check_stage1_subset(&root),
        Err(GateError::Stage1 { path, .. }) if path == dir.join(relative));
    manifest("[lib]")?;
    fs::write(dir.join("src/main.rs"), "fn main() {}")?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { why, .. })
        if why == "missing library root"), "a binary cannot satisfy a pathless [lib]");
    fs::rename(dir.join("src/main.rs"), dir.join("src/lib.rs"))?;
    fs::write(dir.join("src/lib.bl"), "")?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { why, .. })
        if why == "ambiguous library root"), "a pathless [lib] requires one library root");
    manifest("")?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { why, .. })
        if why == "ambiguous library root"), "reject ambiguous implicit library roots");
    fs::remove_file(dir.join("src/lib.rs"))?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { path, why, .. })
        if path == dir.join("Cargo.toml") && why.contains("blaze-2026.11")),
        "an omitted edition with a .bl root still requires the Stage-1 allowlist");
    fs::rename(dir.join("src/lib.bl"), dir.join("src/.bl"))?;
    manifest("[lib]\npath = \"src/.bl\"")?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { path, why, .. })
        if path == dir.join("Cargo.toml") && why.contains("blaze-2026.11")),
        "an explicit .bl dotfile also infers the restricted edition");
    fs::rename(dir.join("src/.bl"), dir.join("src/lib.rs"))?;
    manifest("")?;
    fs::write(dir.join("build.rs"), "")?;
    expect(rejected("build.rs"), "implicit build script refused");
    manifest("build = false")?;
    expect(check_stage1_subset(&root).is_ok(), "disabled on-disk build script ignored");
    fs::write(dir.join("src/bin/.fixture.rs"), "async fn main() {}")?;
    expect(check_stage1_subset(&root).is_ok(), "ignore hidden binary fixtures");
    let nested = "src/bin/tool/main.rs";
    fs::write(dir.join(nested), "async fn main() {}")?;
    expect(rejected(nested), "discover nested binary");
    fs::write(dir.join("src/bin/tool.rs"), "fn main() {}")?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { why, .. })
        if why == "ambiguous binary root for tool"), "reject flat and nested implicit binaries with the same name");
    fs::remove_file(dir.join("src/bin/tool.rs"))?;
    fs::write(dir.join("src/main.bl"), "async fn main() {}")?;
    fs::write(dir.join("src/bin/flat.rs"), "async fn main() {}")?;
    manifest("build = false\nautobins = false")?;
    expect(check_stage1_subset(&root).is_ok(), "autobins disables all implicit binaries");
    manifest("build = false\nautobins = false\n[[bin]]\nname = 'tool'\npath = 'src/bin/tool/main.rs'")?;
    expect(rejected(nested), "explicit binary survives autobins = false");
    fs::write(dir.join("src/custom.rs"), "fn main() {}")?;
    let custom = "[[bin]]\nname = 'tool'\npath = 'src/custom.rs'";
    manifest(&format!("build = false\n{custom}\n[[bin]]\nname = 'tool'\npath = '{nested}'"))?;
    expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { why, .. })
        if why == "duplicate binary target tool"), "reject duplicate explicit binary names");
    manifest(&format!("build = false\nedition = '2015'\n{custom}"))?;
    expect(check_stage1_subset(&root).is_ok(), "2015 with explicit binaries defaults autobins off");
    fs::write(dir.join(nested), "fn main() {}")?;
    manifest(&format!("build = false\nautobins = false\n[[bin]]\nname = 'tool'\n[[bin]]\nname = 'alias'\npath = '{nested}'"))?;
    expect(check_stage1_subset(&root).is_ok(), "a pathless binary can share its only root with an explicit alias");
    fs::remove_file(dir.join(nested))?;
    fs::remove_file(dir.join("src/main.bl"))?;
    manifest(&format!("build = false\nedition = '2024'\n{custom}"))?;
    expect(rejected("src/bin/flat.rs"), "2024 still discovers unclaimed binaries");
    fs::remove_file(dir.join("src/bin/flat.rs"))?;
    fs::write(dir.join("src/bin/tool.rs"), "async fn main() {}")?;
    manifest("build = false\nautobins = false\n[[bin]]\nname = 'tool'")?;
    expect(rejected("src/bin/tool.rs"), "resolve a named binary even with autobins disabled");
    manifest(&format!("build = false\nedition = '2024'\n{custom}"))?;
    expect(check_stage1_subset(&root).is_ok(), "an explicit name shadows the stale binary");
    fs::create_dir(dir.join("src/bin/dup"))?;
    fs::write(dir.join("src/bin/dup.rs"), "fn main() {}")?;
    fs::write(dir.join("src/bin/dup/main.rs"), "fn main() {}")?;
    manifest(&format!("build = false\n{custom}"))?;
    expect(check_stage1_subset(&root).is_ok(), "inferred 2015 with an explicit binary ignores implicit collisions");
    fs::write(dir.join("src/lib.rs"), "async fn f() {}")?;
    manifest(&format!("build = false\nautolib = false\nautobins = false\n{custom}"))?;
    expect(check_stage1_subset(&root).is_ok(), "autolib disables the implicit library");
    manifest("build = false\nautobins = false")?;
    fs::write(dir.join("src/lib.rs"), r#"#[path = "\x2e./../outside.rs"] mod outside;"#)?;
    fs::write(root.join("crates/outside.rs"), "")?;
    expect(check_stage1_subset(&root).is_err(), "decoded path cannot escape the crate");
    #[cfg(unix)]
    {
        fs::write(dir.join("src/lib.rs"), "")?;
        for relative in ["Cargo.toml", "crates/blaze-bootstrap/Cargo.toml", "crates/blaze-bootstrap/src", "crates"] {
            let path = root.join(relative);
            let real = path.with_extension("real");
            fs::rename(&path, &real)?;
            std::os::unix::fs::symlink(&real, &path)?;
            expect(matches!(check_stage1_subset(&root), Err(GateError::Stage1 { path: at, why, .. })
                if at == path && why.contains("symlink")), relative);
            fs::remove_file(&path)?;
            fs::rename(real, path)?;
        }
    }
    Ok(())
}

fn selftest() {
    stage1_tree_selftest().unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let graph = parse_stage1_graph("blaze-bootstrap blaze-id\nblaze-id leaf\nleaf\n")
        .unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    expect(graph.keys().copied().eq([BOOTSTRAP, "blaze-id", "leaf"]), "only graph row heads are packages");
    for bad in [
        "blaze-bootstrap\n\n",
        " \t\nblaze-bootstrap",
        " # closure\nblaze-bootstrap",
        "blaze-bootstrap dep\ndep missing",
        "blaze-bootstrap dep dep\ndep",
        "blaze-bootstrap\norphan",
        "blaze-bootstrap a\na a",
        "blaze-bootstrap a\na b\nb a",
        "blaze-bootstrap\na b\nb a",
    ] {
        expect(parse_stage1_graph(bad).is_err(), bad);
    }
    expect(matches!(parse_stage1_graph("blaze-bootstrap bad/name\nbad/name"),
        Err(GateError::Stage1 { line: 1, .. })), "validate names at the edge");
    expect(parse_stage1_graph("").is_err(), "empty graph refused");
    expect(parse_stage1_graph("blaze-id blaze-bootstrap").is_err(), "bootstrap must have its own row");
    expect(matches!(parse_stage1_graph("blaze-bootstrap dep\ndep\nblaze-bootstrap"), Err(GateError::Stage1 { line: 3, .. })),
        "duplicate graph row refused at the second occurrence");

    let manifest = |member: Option<(&str, &toml::Table)>, text: &str| {
        let dir = member.map_or_else(PathBuf::new, |(pkg, _)| Path::new("crates").join(pkg));
        check_stage1_manifest(&dir.join("Cargo.toml"), text, member, &graph)
    };
    let workspace = manifest(None, "[workspace.dependencies]\nid.package = 'blaze-id'\nid.path = 'crates/blaze-id'\nblaze-id.package = 'missing'\nleaf.path = 'other/leaf'")
        .unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let crate_manifest = |pkg, fields: &str| manifest(Some((pkg, &workspace)), &format!("[package]\nname = '{pkg}'\n{fields}\n"));
    expect(manifest(Some(("blaze-id", &workspace)), "[package]\nname = 'new'\nedition = 'blaze-2026.11'").is_err(),
        "renamed packages cannot inherit edition allowances");
    expect(crate_manifest("leaf", "[target.'cfg(unix)'.dependencies]\nid.workspace = true").is_ok(),
        "inherited target dependency in closure needs no non-bootstrap direct edge");
    expect(crate_manifest("blaze-id", "[target.\"cfg(blaze_check)\".dependencies]\nblaze-check = '1'").is_ok(),
        "model checker dependencies are outside Stage-1");
    expect(crate_manifest(BOOTSTRAP, "[dependencies]\nid.workspace = true").is_ok(),
        "resolve inherited renamed dependency");
    expect(crate_manifest("leaf", "[target.'cfg( blaze_check )'.dependencies]\nmissing = '1'").is_ok(),
        "model checker target ignores whitespace");
    expect(crate_manifest(BOOTSTRAP, "[dependencies]\nid = { package = 'blaze-id', path = '.././blaze-id' }").is_ok(),
        "normalize member-relative paths using the resolved package");
    expect(crate_manifest("new", "edition = '2024'").is_ok(), "Rust 2024 is allowed");
    expect(crate_manifest("blaze-id", "edition = 'blaze-2026.11'").is_ok(), "existing Blaze edition allowed");
    expect(crate_manifest("new", "build = false\n[build-dependencies]").is_ok(), "disabled build and empty table allowed");
    for (pkg, fields) in [
        ("new", "edition = 'blaze-2026.11'"),
        ("blaze-id", "edition = 'blaze-2027'"),
        ("new", "build = 'build.rs'"),
        ("new", "build = true"),
        ("new", "[build-dependencies]\ncc = '1'"),
        ("new", "[build_dependencies]\ncc = '1'"),
        ("new", "[target.\"cfg(unix)\".build-dependencies]\ncc = '1'"),
        ("new", "[target.'cfg(unix)'.build_dependencies]\ncc = '1'"),
        ("new", "[lib]\nproc-macro = true"),
        ("new", "[lib]\nproc_macro = true"),
        ("new", "[lib]\ncrate-type = ['rlib', 'proc-macro']"),
        ("new", "[lib]\ncrate_type = ['proc-macro']"),
        ("blaze-id", "[dependencies]\nmissing = '1'"),
        ("blaze-id", "[dependencies]\nleaf.workspace = true"),
        (BOOTSTRAP, "[dependencies]\nblaze-id = \"0.1\""),
        (BOOTSTRAP, "[dependencies]\nblaze-id.path = '../../other/blaze-id'"),
        (BOOTSTRAP, "[dependencies]\nblaze-id.path = 'missing/../../blaze-id'"),
        (BOOTSTRAP, "[target.'cfg( blaze_check_extra )'.dependencies]\nmissing = '1'"),
        ("blaze-id", "[target.\"cfg(unix)\".dependencies]\nmissing = '1'"),
        ("blaze-id", "[target.'cfg(unix)'.dependencies]\nblaze-id.workspace = true"),
        (BOOTSTRAP, "[dependencies]\nleaf = '1'"),
        (BOOTSTRAP, "[target.'cfg(unix)'.dependencies]\nleaf = '1'"),
        (BOOTSTRAP, "[dependencies]\nblaze-id.workspace = true"),
        (BOOTSTRAP, "[dependencies]\nid = { package = 'missing' }"),
        (BOOTSTRAP, "[dependencies]\nmissing.workspace = true"),
    ] {
        expect(crate_manifest(pkg, fields).is_err(), fields);
    }
    expect(crate_manifest(BOOTSTRAP, "edition.workspace = true\n[dependencies]\nid = { package = 'blaze-id', path = '../blaze-id' }\nother.optional = true").is_ok(),
        "resolve dependency aliases and omit optional edges");
    expect(matches!(manifest(None, "[workspace.package]\nedition = 'blaze-2026.11'"), Err(GateError::Stage1 { line: 2, .. })),
        "workspace edition cannot change to Blaze");

    let source = |text: &str| check_stage1_source(&Stage1Source::root(PathBuf::from("src/lib.rs")), text, &|_| Ok(false));
    expect(source(r##"
        // async fn
        /* comptime fn */ fn clean() { let _ = r#"#[blaze::reflect] async fn"#; }
        #[cfg(test)] #[doc(hidden)] mod fixtures { async fn f() { call().await } }
        #[blaze::test] #[cfg(test)] fn fixture() {}
        #[cfg(test)] const SAMPLE: [u8; 2] = [0; 2];
        enum Variant { #[cfg(test)] A, B }
        #[cfg(test)] let x = if c { 1 } else { f().await };
        #[cfg(test)] pub const X: usize = { 1 } + { f().await };
        #[cfg(test)] pub(crate) static mut X: usize = { 1 } + { f().await };
        #[cfg(test)] type X = Pair<{ 1 }, { f().await }>;
        #[cfg(test)] use a::{b, c};
        #[cfg(all(test, not(mblaze)))] mod run_tests { async fn f() {} }
        #[cfg(all(unix, all(feature = "a", test,), windows))] async fn fixture() {}
    "##).is_ok(), "comments, literals and cfg(test) items are outside production syntax");
    for clean in [
        "foo::proof { a: 1 }",
        "if proof {}", "if let Some(p) = &proof {}", "if let Some(proof) = proof {}",
        "if let Foo { x } = proof {}",
        "match rule.proof {}", "mod ghost {}", "if check(|| { true }) && proof {}",
        "if { true } && ghost {}",
        "#[cfg(any(test))] async fn f() {}",
        "#[cfg(not(not(test)))] async fn f() {}",
        "#[cfg(test)] if cond { ok() } else { f().await }",
        "#[cfg(test)] if check::<A, B>() { async {} }",
        "#[cfg(test)] if cond { ok() } else if other { f().await } else { g().await }",
        "#[cfg(test)] fn r#type() { async {} }",
        r#"m!(async "text" fn)"#, "m!(r#async fn)", "value.r#await",
        "#[cfg(test)] fn fixture<const N: usize = { 1 }>() { async {} }",
        "struct S { #[cfg(test)] map: Map<K, Pair<fn() -> V, Array<{ f().await }>>>, live: u8 }",
        "#[cfg(test)] let x = (n << 1) <= m && n >> 2 >= k && f().await;",
    ] {
        expect(source(clean).is_ok(), clean);
    }
    for broken in ["mod broken {", "fn broken<T"] {
        expect(matches!(source(broken), Err(GateError::Stage1 { why, .. }) if why == "unclosed delimiter"), broken);
    }
    expect(source("#![cfg(test)] async fn f() {} mod missing;").is_ok_and(|mods| mods.is_empty()),
        "file-level test cfg suppresses syntax and child modules");
    expect(matches!(source("#[cfg(test)] while i < n {}\nasync fn live() {} if i > n {}"),
        Err(GateError::Stage1 { line: 2, why, .. }) if why.contains("async")),
        "comparisons around a test-only loop cannot hide live code");
    for branch in [
        "match v { #[cfg(test)] x if x > 0 => { async {} }, _ => () }",
        "match n { 0 => (), #[cfg(test)] x if x > 0 => { let _ = async {}; }, _ => () }",
        "#[cfg(test)] if let Foo { x } | Bar = value { async {} }",
        "#[cfg(test)] if { true } { async {} }",
        "#[cfg(test)] if const { true } { async {} }",
        "#[cfg(test)] if unsafe { predicate() } { async {} }",
        "#[cfg(test)] if loop { break true } { async {} }",
        "fn f<#[cfg(test)] const N: usize>() {}",
        "fn f<#[cfg(test)] const N: usize, T>() {}",
        "struct S<T, #[cfg(test)] const N: usize = 1>(T);",
        "#[cfg(test)] const X: bool = a > b;",
        "#[cfg(test,)] async fn fixture() {}",
    ] {
        expect(source(branch).is_ok() && matches!(source(&format!("{branch}\nasync fn live() {{}}")),
            Err(GateError::Stage1 { line: 2, why, .. }) if why.contains("async")), branch);
    }
    for edition in [r#"#![blaze::edition = "2027"]"#, r#"#![r#blaze::r#edition = "2027"]"#] {
        expect(matches!(source(edition), Err(GateError::Stage1 { why, .. }) if why.contains("edition")), edition);
    }
    for live in [
        "S { #[cfg(test)] a: x < y, b: async {}, c: x > y }",
        "#[cfg(test)] if true {} || async {};",
        "fn live<#[cfg(test)] T>() { let _ = async {}; }",
        "async gen fn f() {}", "async gen { 1 }", "async gen move { 1 }",
        "#[cfg(test)] match p as *const Vec<u8> { _ => () } async fn live() {}",
        "#[cfg(test)] match p as *const fn() -> Vec<u8> { _ => () } async fn live() {}",
        "#[cfg(test)] if let None = None::<u8> {} async fn live() {}",
        "#[cfg(test)] if true {} { async fn live() {} }",
        "#[cfg(test)] const { () } async fn live() {}",
        "#[cfg(test)] const pure fn fixture() {} async fn live() {}",
    ] {
        expect(matches!(source(live), Err(GateError::Stage1 { why, .. }) if why.contains("async")), live);
    }
    for fields in [
        "struct S { #[cfg(test)] map: Map<K, V>, #[blaze::reflect] live: u8 }",
        "struct S(#[cfg(test)] Map<K, V>, #[blaze::reflect] u8);",
        "enum E<T> { V(#[cfg(test)] Map<K, V>, #[blaze::reflect] T) }",
    ] {
        expect(matches!(source(fields), Err(GateError::Stage1 { why, .. }) if why.contains("reflect")), fields);
    }
    let cfg_path = |text: &str| check_stage1_source(&Stage1Source::root(PathBuf::from("src/lib.rs")),
        text, &|path| Ok(path == Path::new("src/imp.rs")));
    for attr in ["#![blaze::reflect]", "#![blaze::test]"] {
        expect(matches!(source(attr), Err(GateError::Stage1 { why, .. }) if why.contains(attr)), attr);
    }
    expect(matches!(source("#[cfg_attr(not(test), blaze::reflect)] struct S;"),
        Err(GateError::Stage1 { why, .. }) if why.contains("blaze::reflect"))
        && source("#[cfg_attr(test, blaze::reflect)] struct S;").is_ok()
        && matches!(cfg_path(r#"#[cfg_attr(not(test), path = "live.rs")] mod imp;"#),
            Err(GateError::Stage1 { why, .. }) if why.contains("cfg_attr(..., path = ...)"))
        && cfg_path(r#"#[cfg_attr(test, path = "t.rs")] mod imp;"#).is_ok_and(|mods|
            matches!(mods.as_slice(), [child] if child.path == Path::new("src/imp.rs"))),
        "only production cfg_attr payloads can change expansion or module resolution");
    let fixtures = "mod fixtures { #![cfg(test)] async fn fixture() {} mod hidden; }";
    expect(source(fixtures).is_ok_and(|mods| mods.is_empty())
        && matches!(source(&format!("{fixtures}\nasync fn live() {{}}")), Err(GateError::Stage1 { line: 2, .. })),
        "inner test cfg skips only the inline module and its children");
    expect(source(r#"#[path = "\n.rs"] mod bad;"#).is_err(), "reject unsupported path escapes");
    expect(matches!(source(r#"#[path = ""] mod inner { mod leaf; }"#),
        Err(GateError::Stage1 { why, .. }) if why == "empty #[path] literal"),
        "reject an empty inline module path");
    expect(source(r#"#[path = "a\\b\"c.rs"] mod escaped;"#).is_ok_and(|mods|
        mods.first().is_some_and(|m| m.path == Path::new("src/a\\b\"c.rs"))), "decode slash and quote");
    let flat = Stage1Source { path: PathBuf::from("foo.rs"), dir: PathBuf::from("foo") };
    let inline_path = r#"#[path = "sub"] mod inner { mod leaf; }"#;
    expect(matches!(check_stage1_source(&flat, inline_path, &|_| Ok(false)),
        Err(GateError::Stage1 { why, .. }) if why.contains("diverges between rustc and mblaze")),
        "reject an inline path in a flat module");
    let leaf = Path::new("foo/outer/sub/leaf.rs");
    expect(check_stage1_source(&flat, &format!("mod outer {{ {inline_path} }}"), &|p| Ok(p == leaf))
        .is_ok_and(|mods| matches!(mods.as_slice(), [child] if child.path == leaf)),
        "nested inline paths resolve under the enclosing module in a flat file");
    let files = BTreeMap::from([
        ("lib.rs", r##"
            mod x; #[path = "x.rs"] mod alias;
            #[r#path = "\x61lt.rs"] mod escaped;
            #[cfg(test)] mod shared;
            #[cfg(test)] #[path = "dwarf_tests.rs"] mod fixtures;
            #[cfg(all(unix, test))] pub(crate) mod suite;
            #[path = "foo.rs"] pub(crate) mod bar;
            mod r#type;
            mod inner { mod leaf; #[cfg(test)] mod t; }
            #[path = "alt"] mod nested { mod child; }
            mod tests;
            #[cfg(windows)] mod platform;
        "##),
        ("foo.rs", inline_path),
        ("sub/leaf.rs", ""),
        ("alt.rs", ""),
        ("x.rs", "mod child;"),
        ("x/child.rs", ""),
        ("child.rs", ""),
        ("type.rs", ""),
        ("inner/leaf/mod.rs", ""),
        ("alt/child/mod.rs", "mod leaf;"),
        ("alt/child/leaf.rs", ""),
        ("tests/mod.rs", "mod live;"),
        ("tests/live.rs", ""),
        ("platform.rs", r#"mod sub; #[path = "sibling.rs"] mod adjacent;"#),
        ("sibling.rs", ""),
        ("platform/sub.rs", ""),
        ("main.rs", "mod shared;"),
        ("shared.rs", "async fn live() {}"),
    ].map(|(name, text)| (PathBuf::from_iter(name.split('/')), text)));
    let exists = |path: &Path| Ok(files.contains_key(path));
    expect(matches!(check_stage1_source(&Stage1Source::root(PathBuf::from("lib.rs")), "mod main;", &exists),
        Err(GateError::Stage1 { why, .. }) if why == "flat module main diverges between rustc and mblaze"),
        "reject a flat main module");
    let walk = |root: &str| check_stage1_files(PathBuf::from(root), exists,
        |path| files.get(path).map(|text| (*text).to_owned())
            .ok_or_else(|| stage1_error(path, 1, "unexpected source")));
    let visited = walk("lib.rs").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    expect(visited.contains(&(PathBuf::from("x.rs"), PathBuf::from("x")))
        && visited.contains(&(PathBuf::from("x.rs"), PathBuf::new())), "visit both child directories for x.rs");
    expect(visited.into_iter().map(|(path, _)| path).collect::<BTreeSet<_>>()
        == files.keys().filter(|name| *name != Path::new("main.rs") && *name != Path::new("shared.rs"))
        .cloned().collect::<BTreeSet<_>>(), "follow only production modules in each directory scope");
    expect(matches!(walk("main.rs"), Err(GateError::Stage1 { path, line: 1, why })
        if path == Path::new("shared.rs") && why.contains("async")),
        "a library test module can be production code in the binary");
    expect(source("mod missing;").is_err(), "missing production module refused");
    let root = PathBuf::from("lib.rs");
    expect(matches!(check_stage1_source(&Stage1Source::root(root.clone()), "mod foo;", &|p| Ok(p == Path::new("foo.bl"))),
        Err(GateError::Stage1 { why, .. }) if why.contains("cannot resolve module foo")),
        "implicit modules ignore .bl files");
    expect(matches!(check_stage1_files(root.clone(), |_| Ok(true), |_| Ok(r#"#[path = "lib.rs"] mod cycle;"#.to_owned())),
        Err(GateError::Stage1 { why, .. }) if why == "circular external module reference"),
        "reject a module that includes itself");
    let chain = |limit: usize| check_stage1_files(root.clone(), |p| Ok(p == root || p.ends_with("child.rs")),
        |p| Ok(if p.components().count() <= limit { "mod child;" } else { "" }.to_owned()));
    expect(chain(31).is_ok() && matches!(chain(32),
        Err(GateError::Stage1 { why, .. }) if why == "external module nesting exceeds mblaze limit (32)"),
        "allow 32 external module levels and reject 33");
    for hazard in [
        "async || {}", "async move || {}",
        r#"struct S(#[cfg(test)] extern "C" fn(), #[blaze::reflect] u8);"#,
        "async unsafe fn f() {}", "async extern fn f() {}", "async extern \"C\" fn f() {}",
        "async unsafe extern \"C\" fn f() {}", "async { 1 }", "async move { 1 }",
        "#[cfg(any(test, feature = \"x\"))] async fn f() {}",
        "#[cfg(not(test))] async fn f() {}",
        "#[cfg(not(unix))] async fn f() {}",
        r#"#[cfg(not(target_arch = "aarch64"))] async fn f() {}"#,
        "#[cfg(any(test, unix))] async fn f() {}",
        "#[cfg(all(unix, any(test, windows)))] async fn f() {}",
        "struct S { #[cfg(test)] callback: fn(), #[blaze::reflect] live: u8 }",
        "struct S(#[cfg(test)] fn(), #[blaze::reflect] u8);",
        "#[cfg(test)] pub const unsafe fn fixture() {} async fn f() {}",
        "#[cfg(test)] const fn fixture() {} async fn f() {}",
        "#[cfg(test)] let x = if c { 1 } else { 2 }; async fn f() {}",
        "async fn f() {}", "f().await", "comptime fn f() {}", "proof fn f() {}",
        "ghost fn f() {}", "ghost let x = 1;", "inline for x in xs {}",
        "comptime for x in xs {}", "spec fn f() {}", "ghost gen fn f() {}",
        "proof pure fn f() {}", "proof unsafe fn f() {}", "comptime unsafe fn f() {}", r#"spec const unsafe extern "C" fn f() {}"#,
        "ghost { 1 }", "proof { 2 }", "let x = ghost { 1 };", "let y = proof { 2 };",
        "let _: for<'a> fn(&'a u8) = ghost { take };",
        "S { field: ghost { 1 } }", "S { field: proof { 2 } }",
        "if check(|| { proof { 2 } }) {}", "if check([ghost { 1 }]) {}",
        "if let None = None::<u8> {} ghost { 1 }",
        "match x { _ if ready => ghost { 1 }, _ => 0 }",
        "match x { _ if ready => proof { 1 }, _ => 0 }",
        "#[blaze::reflect] struct S;", "#[blaze::test] fn f() {}", "#[attr(f().await)] fn f() {}",
        "#[r#blaze::r#reflect] struct S;",
    ] {
        let text = format!("/* α\nβ */\nconst S: &str = \"x\ny\";\n#[cfg(test)] mod t {{ fn f() {{}} }}\n{hazard}");
        expect(matches!(source(&text), Err(GateError::Stage1 { line: 6, path, .. }) if path == Path::new("src/lib.rs")), hazard);
    }
    expect(matches!(source("#[cfg(test)] mod t;\nasync /* split */\nfn f() {}"), Err(GateError::Stage1 { line: 2, .. })),
        "resume after a test declaration and report the first token");
    expect(matches!(source("#[cfg(test)] if cond { ok() } else { f().await }\nasync fn live() {}"),
        Err(GateError::Stage1 { line: 2, .. })), "resume after the entire test-only if chain");
    for fixture in [
        "#[cfg(test)] if let Foo { x } = value { async {} }",
        "#[cfg(test)] for Foo { x } in iter { async {} }",
        "match v { #[cfg(test)] S { x } => { async {} } _ => () }",
        "match v { #[cfg(test)] S { x } => f().await, _ => () }",
        "match v { #[cfg(test)] S { x } if cond => { async {} } _ => () }",
    ] {
        expect(source(fixture).is_ok(), fixture);
        expect(matches!(source(&format!("{fixture}\nasync fn live() {{}}")),
            Err(GateError::Stage1 { line: 2, .. })), fixture);
    }

    // The list: a row of each kind, and each refusal.
    let list = "# a comment\n\nrustc sites | 300 | - | \"$BLAZE_SCRIPTS/rustcsites\"\nstops | 300 | base | \"$BLAZE_SCRIPTS/stops\" '{\"command\": \"check\"}'\n";
    let rows = parse_list(list).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let [first, second] = rows.as_slice() else { fail(SCRIPT, "expected two gate rows") };
    expect(second.base && second.line == 4 && first.seconds == 300, "two rows read, with their lines");
    expect(matches!(parse_list("a | 1 | -\n"), Err(GateError::Row { line: 1, .. })), "three columns are refused");
    expect(matches!(parse_list("a | 0 | - | x\n"), Err(GateError::Row { .. })), "no timeout is refused");
    expect(matches!(parse_list("a | 3601 | - | x\n"), Err(GateError::Row { .. })), "a timeout past an hour is refused");
    expect(matches!(parse_list("a | 1 | yes | x\n"), Err(GateError::Row { .. })), "a base column of another word is refused");
    expect(matches!(parse_list("a | 1 | base | x selftest\n"), Err(GateError::Row { .. })), "a base row with no JSON is refused");
    expect(matches!(parse_list("a | 1 | - | x\na | 1 | - | y\n"), Err(GateError::TwoRows { line: 2, .. })), "two rows of one name are refused");
    expect(parse_list("# only\n") == Err(GateError::Empty), "an empty list is refused");
    // A command as run: the base in the JSON, the directory quoted.
    let run = command_of(second, "/t/it's", Some("abc1234")).unwrap_or_default();
    expect(run == "BLAZE_SCRIPTS='/t/it'\\''s'; export BLAZE_SCRIPTS; \"$BLAZE_SCRIPTS/stops\" '{\"command\": \"check\", \"base\": \"abc1234\"}'", "the base is added and the directory quoted");
    expect(command_of(first, "d", Some("abc1234")).is_ok_and(|it| it.ends_with("\"$BLAZE_SCRIPTS/rustcsites\"")), "a row of no base takes none");
    expect(matches!(command_of(second, "d", Some("main; rm -rf /")), Err(GateError::Base { .. })), "a base that is no hex name is refused");
    // The workflow: the `ci` job's one gate step plus non-check setup steps hold; any unlisted check is refused.
    let flow = "jobs:\n  ci:\n    name: ci\n    steps:\n      - uses: actions/checkout@v7\n      - name: scope\n        run: echo ok\n      # the gate\n      - name: the gate\n        env:\n          BASE: x\n        run: |\n          \"$BLAZE_SCRIPTS/gate\" \"{\\\"command\\\": \\\"run\\\"}\"\n";
    expect(check_workflow(flow).is_ok(), "the gate step, uses steps, and setup steps hold");
    let split = flow.replace("/gate\" ", "/gate\" \\\n          ");
    expect(check_workflow(&split).is_ok(), "a continued gate command is one call");
    let folded = flow.replace("run: |", "run: >-").replace("/gate\" ", "/gate\"\n          ");
    expect(check_workflow(&folded).is_ok(), "a folded gate command is one call");
    let python = flow.replace("      - uses: actions/checkout@v7\n", "      - uses: actions/checkout@v7\n      - run: uv run --frozen ruff check\n");
    expect(matches!(check_workflow(&python), Err(GateError::Step { line: 6, what: "runs Python", .. })), "a Python step beside the gate is refused by its line");
    let cargo = flow.replace("      - uses: actions/checkout@v7\n", "      - uses: actions/checkout@v7\n      - run: cargo test -p blaze-lint\n");
    expect(matches!(check_workflow(&cargo), Err(GateError::Step { what: "runs cargo", .. })), "a cargo step beside the gate is refused");
    let inline = flow.replace("      - uses: actions/checkout@v7\n", "      - uses: actions/checkout@v7\n      - run: '\"$BLAZE_SCRIPTS/rustcsites\"'\n");
    expect(matches!(check_workflow(&inline), Err(GateError::Step { what: "calls a script", .. })), "an inline script step is refused");
    let elsewhere = format!("{flow}  extra:\n    steps:\n      - run: '\"$BLAZE_SCRIPTS/docs\" x'\n");
    expect(matches!(check_workflow(&elsewhere), Err(GateError::Script { line: 16, .. })), "a script another job calls is refused unless named");
    let twice = format!("{flow}      - run: '\"$BLAZE_SCRIPTS/gate\" \"{{\\\"command\\\": \\\"run\\\"}}\"'\n");
    expect(check_workflow(&twice) == Err(GateError::GateSteps { count: 2 }), "two gate steps are refused");
    expect(check_workflow("jobs:\n  other:\n") == Err(GateError::NoJob), "no ci job is refused");
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    match args {
        [one] if one == "selftest" => selftest(),
        [one] => main_with(&input::parse::<Args>(one, SCRIPT)),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

pub fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::selftest;

    /// The script's own cases run under `blaze test` and `cargo test` too.
    #[test]
    fn the_selftest_holds() {
        selftest();
    }
}
