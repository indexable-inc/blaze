//! gate: runs tools/gate.txt, the one list of the tree's checks, for local runs and for
//! blaze.yaml's `ci` job alike, after checking that blaze.yaml runs no unlisted check beside it.
//! `DOC` below is what its usage error prints.
//!
//!     blaze run -q -p scripts --bin gate -- '{"command": "run", "scripts": "target/debug"}'
//!     blaze run -q -p scripts --bin gate -- '{"command": "check"}'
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
    blaze run -q -p scripts --bin gate -- selftest

    command   run    `check`, then every row of tools/gate.txt in order, each under its timeout:
                     one line a row (`ok` or `FAIL`, its name, its seconds; a failure's last lines
                     after it); exits 1 naming each row that failed
              check  the list parses, blaze.yaml's `ci` job runs this runner exactly once and no
                     other step runs an unlisted check (script, Python, bun, cargo) outside
                     `CI_ONLY_STEPS`, and no job calls a script outside `CI_ONLY_SCRIPTS`
    scripts   the built scripts' directory, `$BLAZE_SCRIPTS` in each row (required by `run`)
    base      a commit (hex): added as `"base"` to each `base` row's JSON (null)
    root      the checkout (".")
"#;

use std::{
    collections::BTreeSet,
    fmt,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use blaze_script::{
    fail,
    input::{self, Fields, Input, InputError},
    run_within,
};

const SCRIPT: &str = "gate";
/// The list, from the root.
const LIST: &str = "tools/gate.txt";
const WORKFLOW: &str = ".github/workflows/blaze.yaml";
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

/// Why the list or the workflow is refused (rule 19: each names the file and line).
#[derive(Debug, Clone, PartialEq, Eq)]
enum GateError {
    /// A file could not be read.
    Unread { path: PathBuf, why: String },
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
            GateError::Unread { path, why } => write!(f, "{}: {why}", path.display()),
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

/// Reads `path` under `root`.
fn read(root: &Path, path: &'static str) -> Result<String, GateError> {
    let path = root.join(path);
    std::fs::read_to_string(&path).map_err(|e| GateError::Unread { path, why: e.to_string() })
}

/// The list, after the workflow is checked against it.
fn checked(root: &Path) -> Result<Vec<Row>, GateError> {
    let rows = parse_list(&read(root, LIST)?)?;
    check_workflow(&read(root, WORKFLOW)?)?;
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
            command: f.one_of("command", &["run", "check"], None)?,
            scripts: f.str_or_null("scripts")?,
            base: f.str_or_null("base")?,
            root: f.str("root", Some("."))?,
        })
    }
}

fn main_with(it: &Args) {
    let root: PathBuf =
        std::fs::canonicalize(&it.root).unwrap_or_else(|e| fail(SCRIPT, &format!("workspace {}: {e}", it.root)));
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

fn selftest() {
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
