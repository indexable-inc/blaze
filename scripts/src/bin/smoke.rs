//! smoke: the proof that a built blaze does its job, quoted by every merge to main (AGENTS.md
//! rule proof-before-merge). `DOC` below is what its usage error prints.
//!
//!     blaze run -q -p scripts --bin smoke -- '{"blaze": "/root/inst/blaze", "work": "/root/smoke-1113"}'
//!     blaze run -q -p scripts --bin smoke -- '{"verify": {"quote": "<text>", "tree": "<git tree hash>"}}'
//!
//! The class it closes (2026-11-13): a check that the code compiles stood in for a check that
//! the tool works. Three pull requests were merged on compile checks; the merged blaze
//! segfaulted at start, and after that fix could not finish a cold hello-world. So a merge
//! carries the output of the built tool doing its job, tied to the exact tree and binary, and
//! `land` will neither open nor merge a pull request without it. The quote's
//! format is defined here once: `land` asks this script (`verify`) and never reads it itself.
//!
//! By default a final JIT run checks integer conversions, pure CTFE and the tuple Soa layout.
//! Probes need a safely reusable project home and contribute to the verdict only, keeping v2 stable.
//! Each canonical project is built in a copy of its fixture (harness/versus/<name>: the manifest and
//! lock files; the source is written here) under a fresh `BLAZE_HOME`, and each step is one
//! child process with a clean environment. Only a confirmed stall ends in a process-group
//! kill and `TIMEOUT`. A step that fails is reported with what makes it debuggable without a
//! rerun (its output's tail, the daemon's `serve.log`, the tail of its `.blaze/profile.txt`), and
//! the steps after it run only where they still mean something; nothing is retried.

#![forbid(unsafe_code)]

/// What the usage error prints.
const DOC: &str = r#"smoke: a built blaze doing its job on hello-world, as the quote a merge to main carries (rule proof-before-merge).

    blaze run -q -p scripts --bin smoke -- '{"blaze": "<release blaze>", "work": "<empty dir>"}'
    blaze run -q -p scripts --bin smoke -- '{"verify": {"quote": "<text>", "tree": "<git tree hash>"}}'

A run (the quote on standard output and in <work>/quote.txt; what went wrong on standard error):

    blaze     the blaze binary under test (the thin `blaze`, its engine beside it), required
    work      a directory the run may create and delete: absent or empty, required
    projects  which fixtures of harness/versus, of "hello" and "six" (["hello"])
    tree      the checkout the binary was built from, whose tree the quote names (".")
    jit_regress  also run the isolated Blaze 2026.11 JIT fixture (true, 30 s stall threshold)

Per project, each step runs with HOME, PATH, TERM=dumb, LANG=C.UTF-8, BLAZE_NO_DAEMON=1
and a fresh project BLAZE_HOME. A confirmed stall requires no CPU, worker or log activity
for 180 s on a cold run or 60 s on later steps. Progress has no time limit.

    cold       `blaze run`: exit 0 and the program's line
    no-op      `blaze run` again, nothing changed: the same line
    body-edit  the printed number changed, `blaze run`: the new line
    comment    a comment line added at the top, `blaze run`: the line of the body edit
    check      `blaze check`: exit 0 and the line "0 errors: blaze check"
    test       `blaze test`: exit 0 and a summary reporting one test ran and passed

After the projects, standalone hello.rs and the enabled JIT probe report to stderr and
<work>/jit-regress.txt. A probe fails on a stall, nonzero exit or missing exact line.

The four `run` steps are a chain: after one fails, the rest of the chain is skipped (each is an
edit from the state the one before leaves). Skipping the body edit also skips the test,
which expects the edited value. Losing monitoring skips every later step in that
project, including `check` and `test`, and any probe that would reuse its home. Exit 0 only
for `verdict ok`.

A verify: `quote` is any text holding exactly one quote (a pull request's body), `tree` the git
tree hash of the commit being merged. Prints `ok` and exits 0 when the quote names that tree,
clean, with every step ok; else prints why and exits 1. `land` runs it.

The quote:

    blaze-smoke 2
    tree <git tree hash of HEAD>[ +dirty <sha256 of `git diff HEAD --binary` and the untracked files>]
    binary <sha256 of the blaze binary>
    host <os>-<arch> <cores this process may use>
    hello cold      ok      31.2s
    ...
    verdict ok                     (or: verdict FAILED hello cold: stalled after 180.0s)
"#;

use std::{
    ffi::{OsStr, OsString},
    fmt,
    fs::File,
    os::unix::ffi::OsStrExt as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_own::FixedVec;
use blaze_script::{
    exit, fail,
    input::{self, Fields, Input, InputError},
    json,
    read_text_lossy, run_within,
};
use blaze_sha256::Sha256;
use blaze_toolchain::{Shelf, ToolchainId, ToolchainView, shelf};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/file_chunks.rs"]
mod file_chunks;

const SCRIPT: &str = "smoke";
/// The quote's first line; the number is its format's version, raised on any change to it.
const HEADER: &str = "blaze-smoke 2";
/// The fixtures a run may smoke, each a directory of [`FIXTURES`].
const PROJECTS: [&str; 2] = ["hello", "six"];
/// Where the fixtures' manifests and lock files are, in the checkout.
const FIXTURES: &str = "harness/versus";
/// The files of a fixture copied into its project, when the fixture has them.
const FIXTURE_FILES: [&str; 3] = ["Cargo.toml", "Cargo.lock", "blaze.lock"];

/// Inactivity thresholds for the cold build and subsequent steps.
const COLD: Duration = Duration::from_secs(180);
const WARM: Duration = Duration::from_secs(60);
const PROBE_STALL: Duration = Duration::from_secs(30);
/// Each `git` call's deadline: reading HEAD's tree, the diff and the untracked files of a
/// checkout takes well under a second; 60 s is a ceiling for "something is wrong".
const GIT: Duration = Duration::from_secs(60);
/// How many of the last lines of a failed step's output, and of `serve.log`, are printed.
const TAIL: usize = 40;

/// One step of a project's smoke, in [`STEPS`]' order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Cold,
    NoOp,
    BodyEdit,
    Comment,
    Check,
    Test,
}

/// Every step, in the order each project runs them and its quote lists them.
/// `blaze check`'s exit status once every stage in `CHECK_STAGES` (`crates/blaze-cli/src/work.rs`)
/// is built (`BORROWS_ARE_ERRORS = true` in `crates/blaze-cli/src/body_types.rs`): 0.
const CHECK_STATUS: i32 = 0;
/// The closing line `blaze check` prints when every stage ran cleanly.
const CHECK_SAYS: &str = "0 errors: blaze check";

const STEPS: [Step; 6] = [Step::Cold, Step::NoOp, Step::BodyEdit, Step::Comment, Step::Check, Step::Test];

impl Step {
    /// The step's name in the quote.
    fn word(self) -> &'static str {
        match self {
            Step::Cold => "cold",
            Step::NoOp => "no-op",
            Step::BodyEdit => "body-edit",
            Step::Comment => "comment",
            Step::Check => "check",
            Step::Test => "test",
        }
    }

    fn of(word: &str) -> Option<Step> {
        STEPS.into_iter().find(|step| step.word() == word)
    }

    fn stall_threshold(self) -> Duration {
        if self == Step::Cold { COLD } else { WARM }
    }

    /// Whether the step is one of the chain of `blaze run`s, each an edit from the last.
    fn in_chain(self) -> bool {
        matches!(self, Step::Cold | Step::NoOp | Step::BodyEdit | Step::Comment)
    }

    fn blocked_by(self, failed: Step) -> bool {
        // Even a failed body-edit run has already written the source that the test needs.
        self.in_chain() || (self == Step::Test && matches!(failed, Step::Cold | Step::NoOp))
    }

    /// The source's state for this step of the chain: the body's number and whether the
    /// comment line is there.
    fn source_state(self) -> (u32, bool) {
        match self {
            Step::Cold | Step::NoOp | Step::Check | Step::Test => (0, false),
            Step::BodyEdit => (1, false),
            Step::Comment => (1, true),
        }
    }
}

/// How a step ended, as the quote says it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Word {
    Ok,
    Failed,
    TimedOut,
    Skipped,
}

impl Word {
    fn word(self) -> &'static str {
        match self {
            Word::Ok => "ok",
            Word::Failed => "FAILED",
            Word::TimedOut => "TIMEOUT",
            Word::Skipped => "skipped",
        }
    }

    fn of(word: &str) -> Option<Word> {
        [Word::Ok, Word::Failed, Word::TimedOut, Word::Skipped].into_iter().find(|it| it.word() == word)
    }
}

/// One step's line of the quote.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Line {
    project: String,
    step: Step,
    word: Word,
    /// Its wall time in tenths of a second; none for a step skipped or never started.
    tenths: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StepResult {
    word: Word,
    tenths: Option<u64>,
}

impl fmt::Display for StepResult {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{:<7} ", self.word.word())?;
        match self.tenths {
            Some(t) => write!(out, "{}.{}s", t / 10, t % 10),
            None => write!(out, "-"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Verdict {
    Ok,
    /// The first failure, `<project> <step>: <why>`, on one line.
    Failed(String),
}

const MAX_STEPS: usize = PROJECTS.len() * STEPS.len();
type StepLines = FixedVec<Line, MAX_STEPS>;
type Failures = FixedVec<String, { MAX_STEPS + 3 }>;

/// A smoke quote: what ran, on which tree and binary, and how each step ended.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Quote {
    /// `git rev-parse HEAD^{tree}` of the checkout.
    tree: String,
    /// The sha256 of the checkout's changes from HEAD, when it had any.
    dirty: Option<String>,
    /// The sha256 of the blaze binary.
    binary: String,
    /// `<os>-<arch>`.
    platform: String,
    cores: u32,
    lines: StepLines,
    verdict: Verdict,
}

impl fmt::Display for Quote {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(out, "{HEADER}")?;
        match &self.dirty {
            None => writeln!(out, "tree {}", self.tree)?,
            Some(dirty) => writeln!(out, "tree {} +dirty {dirty}", self.tree)?,
        }
        writeln!(out, "binary {}", self.binary)?;
        writeln!(out, "host {} {}", self.platform, self.cores)?;
        for line in &self.lines {
            let result = StepResult { word: line.word, tenths: line.tenths };
            writeln!(out, "{:<5} {:<9} {result}", line.project, line.step.word())?;
        }
        match &self.verdict {
            Verdict::Ok => writeln!(out, "verdict ok"),
            Verdict::Failed(why) => writeln!(out, "verdict FAILED {why}"),
        }
    }
}

/// Whether `text` is lowercase hex of one of the lengths `lens`.
fn is_hex(text: &str, lens: &[usize]) -> bool {
    lens.contains(&text.len()) && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// A git object id: SHA-1 (40 digits) or SHA-256 (64).
const TREE_LENS: [usize; 2] = [40, 64];
/// A SHA-256 in hex.
const SHA256_LENS: [usize; 1] = [64];

fn hex(bytes: &[u8]) -> String {
    blaze_hex::Hex(bytes).to_string()
}

/// The one quote in `text` (a file, a pull request's body: other lines around it are allowed,
/// and each line is read trimmed, so a code fence or an indent around it does not matter).
fn parse_quote(text: &str) -> Result<Quote, String> {
    let mut lines = text.lines().map(str::trim);
    if !lines.any(|line| line == HEADER) {
        return Err(format!("no `{HEADER}` line: the text holds no smoke quote"));
    }
    if lines.clone().any(|line| line == HEADER) {
        return Err(format!("more than one `{HEADER}` block: keep only the quote of the tree being merged"));
    }
    let tree_field = field(lines.next(), 0, "tree")?;
    let (tree, dirty) = match tree_field.split_once(" +dirty ") {
        Some((tree, dirty)) => (tree, Some(dirty)),
        None => (tree_field, None),
    };
    if !is_hex(tree, &TREE_LENS) || dirty.is_some_and(|it| !is_hex(it, &SHA256_LENS)) {
        return Err(format!("the quote's `tree {tree_field}` is not a git tree hash, with `+dirty <sha256>` or not"));
    }
    let binary = field(lines.next(), 1, "binary")?;
    if !is_hex(binary, &SHA256_LENS) {
        return Err(format!("the quote's `binary {binary}` is not a sha256"));
    }
    let host = field(lines.next(), 2, "host")?;
    let (platform, cores) = host
        .split_once(' ')
        .and_then(|(platform, cores)| Some((platform, cores.parse::<u32>().ok()?)))
        .filter(|(platform, _)| platform.contains('-'))
        .ok_or_else(|| format!("the quote's `host {host}` is not `<os>-<arch> <cores>`"))?;
    let mut steps = StepLines::new();
    // Bounded: one line of the body a turn.
    let verdict = loop {
        let Some(line) = lines.next() else { return Err("the quote ends before its `verdict` line".to_owned()) };
        if let Some(verdict) = line.strip_prefix("verdict ") {
            break match verdict.strip_prefix("FAILED ") {
                None if verdict == "ok" => Verdict::Ok,
                Some(why) if !why.trim().is_empty() => Verdict::Failed(why.to_owned()),
                None | Some(_) => return Err(format!("the quote's `verdict {verdict}` is neither `ok` nor `FAILED <why>`")),
            };
        }
        steps.push(parse_line(line)?).map_err(|e| format!("the quote exceeds {} steps", e.cap))?;
    };
    if steps.is_empty() || steps.len() % STEPS.len() != 0 {
        return Err(format!("the quote lists {} steps, not the {} of each project", steps.len(), STEPS.len()));
    }
    let mut projects = FixedVec::<&str, { PROJECTS.len() }>::new();
    for chunk in steps.chunks(STEPS.len()) {
        let project = &chunk.first().ok_or_else(|| "empty project step list".to_owned())?.project;
        if projects.contains(&project.as_str()) {
            return Err(format!("the quote lists project {project} twice"));
        }
        projects.push(project.as_str()).map_err(|e| format!("the quote exceeds {} projects", e.cap))?;
        if chunk.iter().map(|line| (line.project == *project, line.step)).ne(STEPS.into_iter().map(|step| (true, step))) {
            return Err(format!("the quote's steps of {project} are not {}, in that order", STEPS.map(Step::word).join(", ")));
        }
    }
    drop(projects);
    // Probe failures live only in the verdict. They can fail an otherwise green project.
    if verdict == Verdict::Ok && steps.iter().any(|line| line.word != Word::Ok) {
        return Err("the quote says `verdict ok` over a step that is not ok".to_owned());
    }
    Ok(Quote {
        tree: tree.to_owned(),
        dirty: dirty.map(str::to_owned),
        binary: binary.to_owned(),
        platform: platform.to_owned(),
        cores,
        lines: steps,
        verdict,
    })
}

/// What follows `<name> ` on the quote's line `at` after its header.
fn field<'a>(line: Option<&'a str>, at: usize, name: &str) -> Result<&'a str, String> {
    let line = line.ok_or_else(|| format!("the quote ends before its `{name}` line"))?;
    line.strip_prefix(name)
        .and_then(|rest| rest.strip_prefix(' '))
        .ok_or_else(|| format!("the quote's line {} is `{line}`, not its `{name} ...` line", at + 2))
}

/// One step's line: `<project> <step> <word> <time>`, the time `12.3s` or `-`.
fn parse_line(line: &str) -> Result<Line, String> {
    let mut words = line.split_whitespace();
    let (Some(project), Some(step), Some(word), Some(time), None) = (words.next(), words.next(), words.next(), words.next(), words.next()) else {
        return Err(format!("the quote's line `{line}` is not `<project> <step> <outcome> <time>`"));
    };
    let named = PROJECTS.contains(&project);
    let (Some(step), Some(word), true) = (Step::of(step), Word::of(word), named) else {
        return Err(format!("the quote's line `{line}` names no project, step and outcome this script knows"));
    };
    let result = parse_result(line, word, time)?;
    Ok(Line { project: project.to_owned(), step, word, tenths: result.tenths })
}

fn parse_result(line: &str, word: Word, time: &str) -> Result<StepResult, String> {
    let tenths = match time {
        "-" => None,
        time => {
            let parsed = time.strip_suffix('s').and_then(|it| it.split_once('.')).and_then(|(whole, tenth)| {
                if !whole.bytes().all(|b| b.is_ascii_digit()) || tenth.len() != 1 {
                    return None;
                }
                let tenth = tenth.parse::<u64>().ok()?;
                whole.parse::<u64>().ok()?.checked_mul(10)?.checked_add(tenth)
            });
            Some(parsed.ok_or_else(|| format!("the quote's line `{line}` has a time that is not `<seconds>.<tenth>s` or `-`"))?)
        }
    };
    if (word == Word::Skipped) != tenths.is_none() && word != Word::Failed {
        return Err(format!("the quote's line `{line}`: a skipped step has no time, and an ok or timed-out one has one"));
    }
    Ok(StepResult { word, tenths })
}

/// `Ok` when `text` holds the quote of a clean `tree` whose every step passed; else why not.
fn verify(text: &str, tree: &str) -> Result<(), String> {
    let quote = parse_quote(text)?;
    if let Some(dirty) = &quote.dirty {
        return Err(format!(
            "the quote was made on a checkout with uncommitted changes (+dirty {dirty}): commit them, build a release blaze of that commit and run the smoke on it"
        ));
    }
    if quote.tree != tree {
        return Err(format!(
            "the quote names tree {}, and the commit being merged has tree {tree}: run the smoke on a release blaze built from that commit",
            quote.tree
        ));
    }
    if let Verdict::Failed(why) = &quote.verdict {
        return Err(format!("the quote's verdict is FAILED {why}: fix that; never run it again hoping it passes"));
    }
    if !quote.lines.iter().any(|line| line.project == "hello") {
        return Err("the quote has no hello steps: the smoke is hello-world at least".to_owned());
    }
    Ok(())
}

/// A run's input.
struct Run {
    blaze: String,
    work: String,
    projects: Vec<String>,
    tree: String,
    jit_regress: bool,
}

/// A verify's input.
struct Verify {
    quote: String,
    tree: String,
}

/// What was asked: a run, or a verify of a quote.
enum Asked {
    Run(Run),
    Verify(Verify),
}

/// The fields of a run, which a verify is given none of.
const RUN_FIELDS: [&str; 5] = ["blaze", "work", "projects", "tree", "jit_regress"];

impl Input for Verify {
    const FIELDS: &'static [&'static str] = &["quote", "tree"];

    fn parse(f: &Fields<'_>) -> Result<Verify, InputError> {
        let quote = f.str("quote", None)?;
        let tree = f.str("tree", None)?;
        if !is_hex(&tree, &TREE_LENS) {
            return Err(InputError(format!("{} is a git tree hash (`git rev-parse <commit>^{{tree}}`), not {tree:?}", f.at("tree"))));
        }
        Ok(Verify { quote, tree })
    }
}

impl Input for Asked {
    const FIELDS: &'static [&'static str] = &["blaze", "work", "projects", "tree", "jit_regress", "verify"];

    fn parse(f: &Fields<'_>) -> Result<Asked, InputError> {
        if let Some(verify) = f.object::<Verify>("verify", false)? {
            if let Some(given) = RUN_FIELDS.into_iter().find(|name| f.get(name).is_some()) {
                return Err(InputError(format!("{} is a run's field, and {} reads only its quote", f.at(given), f.at("verify"))));
            }
            return Ok(Asked::Verify(verify));
        }
        let projects = f.ones_of("projects", &PROJECTS, &["hello"])?;
        let distinct = projects.iter().enumerate().all(|(at, name)| !projects.iter().take(at).any(|seen| seen == name));
        if projects.is_empty() || !distinct {
            return Err(InputError(format!("{} names each project at most once, and one at least", f.at("projects"))));
        }
        Ok(Asked::Run(Run {
            blaze: f.str("blaze", None)?,
            work: f.str("work", None)?,
            projects,
            tree: f.str("tree", Some("."))?,
            jit_regress: f.bool("jit_regress", Some(true))?,
        }))
    }
}

/// How one step ended.
enum Outcome {
    Ok,
    Failed(String),
    MonitoringUnavailable(String),
    TimedOut(Duration),
    Skipped,
}

impl Outcome {
    fn record(self, label: &str, failures: &mut Failures) -> Word {
        let (word, why) = match self {
            Outcome::Ok => return Word::Ok,
            Outcome::Skipped => return Word::Skipped,
            Outcome::Failed(why) | Outcome::MonitoringUnavailable(why) => (Word::Failed, why),
            Outcome::TimedOut(after) => (Word::TimedOut, format!("stalled after {}s", tenths_text(after))),
        };
        let why = why.replace(['\n', '\r'], " ");
        eprintln!("{SCRIPT}: {label} FAILED: {why}");
        failures.push(format!("{label}: {why}"))
            .unwrap_or_else(|e| fail(SCRIPT, &format!("recording smoke failure {}: {e}", e.value)));
        word
    }
}

const STANDALONE_SOURCE: &str = "fn main() { println!(\"hello.rs: ok\"); }\n";
const STANDALONE_EXPECTED: &str = "hello.rs: ok";
const JIT_EXPECTED: &str = "jit-regress: ok u32_f64=2147483649 sitofp=[-7,-3,0,5] ctfe=42 soa=16";

const JIT_SOURCE: &str = r#"#![forbid(unsafe_code)]
#![feature(portable_simd)]
use core::simd::{Simd, num::SimdInt as _};

fn double_nonzero(n: u32) -> Result<u32, &'static str> {
    if n == 0 { Err("zero") } else { n.checked_add(n).ok_or("overflow") }
}

const CTFE_VAL: u32 = {
    let a = double_nonzero(19)?;
    let b = double_nonzero(2)?;
    a + b
};

fn main(cx: &Cx, out: Out) -> Result<(), Error> {
    let hi_u32 = core::hint::black_box(0x8000_0001u32);
    let signed = Simd::<i32, 4>::from_array([-7, -3, 0, 5]);
    let signed = core::hint::black_box(signed);
    let lanes = signed.cast::<f64>().to_array();
    let [a, b, c, d] = lanes;
    let unsigned_ok = f64::from(hi_u32).to_bits() == 2_147_483_649.0_f64.to_bits();
    let signed_ok = a.to_bits() == (-7.0_f64).to_bits()
        && b.to_bits() == (-3.0_f64).to_bits()
        && c.to_bits() == 0.0_f64.to_bits()
        && d.to_bits() == 5.0_f64.to_bits();
    let layout_ok = core::mem::size_of::<bstd::cap::Soa<(u32, f64)>>() == 16
        && core::mem::size_of::<Option<bstd::cap::Soa<(u32, f64)>>>() == 16;
    let line = if !unsigned_ok {
        "jit-regress: u32 conversion failed"
    } else if !signed_ok {
        "jit-regress: signed conversion failed"
    } else if CTFE_VAL != 42 {
        "jit-regress: CTFE failed"
    } else if !layout_ok {
        "jit-regress: Soa layout failed"
    } else {
        "jit-regress: ok u32_f64=2147483649 sitofp=[-7,-3,0,5] ctfe=42 soa=16"
    };
    out.line(cx, line)?;
    Ok(())
}
"#;

fn jit_manifest(root: &Path) -> Result<String, String> {
    let path = root.join("crates/blaze-std");
    let path = path.to_str().ok_or_else(|| format!("non-UTF-8 bstd path: {path:?}"))?;
    // TOML basic strings also forbid a literal DEL.
    let quoted = json::to_string(&json::text(path)).replace('\u{7f}', "\\u007f");
    Ok(format!(r#"[package]
name = "jit-regress"
version = "0.0.0"
edition = "blaze-2026.11"

[workspace]

[dependencies]
bstd = {{ package = "blaze-std", path = {quoted}, default-features = false }}
"#))
}

/// hello-world: the fixture `hello` prints `hello: <55 + body>`; `@BODY@` is the body edit's
/// slot.
const HELLO: &str = r#"fn value() -> u32 {
    (1..=10).sum::<u32>() + @BODY@
}

fn main() {
    println!("hello: {}", value());
}
"#;

/// The fixture `six`: one call into each of its six dependencies, so each is built and
/// linked; it prints `six: <55 + body> 8`.
const SIX: &str = r#"bitflags::bitflags! {
    struct Flags: u8 {
        const A = 1;
        const B = 2;
    }
}

fn value() -> u32 {
    (1..=10).sum::<u32>() + @BODY@
}

// One call into each dependency, so each is linked: 1 + 1 + 2 + 1 + 3.
fn others() -> usize {
    let digits = match regex::Regex::new(r"^[0-9]+$") {
        Ok(digits) => digits,
        Err(error) => {
            eprintln!("six regex: {error}");
            std::process::exit(1);
        }
    };
    let mut map: hashbrown::HashMap<u32, u32> = hashbrown::HashMap::new();
    map.insert(1, 2);
    let mut buffer = itoa::Buffer::new();
    let text = buffer.format(42u32);
    let mut small: smallvec::SmallVec<[u8; 4]> = smallvec::SmallVec::new();
    small.push(1);
    small.push(2);
    let at = memchr::memchr(b'2', text.as_bytes()).unwrap_or(9);
    usize::from(digits.is_match(text)) + map.len() + small.len() + at + usize::from((Flags::A | Flags::B).bits())
}

fn main() {
    println!("six: {} {}", value(), others());
}
"#;

/// The comment edit's line, put at the top so every line after it moves.
const COMMENT_LINE: &str = "// smoke: a comment line, added by the comment edit\n";

/// The project's `src/main.rs` with the body's number `body`, and the comment line or not.
fn source(project: &str, body: u32, comment: bool) -> String {
    let template = if project == "six" { SIX } else { HELLO };
    let mut text = String::new();
    if comment {
        text.push_str(COMMENT_LINE);
    }
    text.push_str(&template.replace("@BODY@", &body.to_string()));
    text.push_str("\n#[test]\nfn edited_sum_is_fifty_six() {\n    assert_eq!(value(), 56);\n}\n");
    text
}

/// The line the project's program prints with the body's number `body`.
fn expected(project: &str, body: u32) -> String {
    if project == "six" { format!("six: {} 8", 55 + body) } else { format!("hello: {}", 55 + body) }
}

/// A zero-test or reused-only run cannot prove that the edited function executed.
fn one_test_passed(output: &str) -> bool {
    output.lines().any(|line| line.starts_with("test result: ok. ran 1: 1 passed, 0 failed; 0 reused from kept results;"))
}

/// The checkout `.blaze/` trace files archived beside each step's `.out`/`.err` logs so later
/// steps do not overwrite earlier profiles (notably `hello cold`).
const STEP_TRACES: [(&str, &str); 2] = [
    (blaze_paths::checkout::PROFILE, blaze_paths::checkout::names::PROFILE),
    (blaze_paths::checkout::START, blaze_paths::checkout::names::START),
];

/// `<log>.<name>`, e.g. `logs/hello-cold.profile.txt` for `log = logs/hello-cold` and
/// `name = "profile.txt"`.
fn archived_trace_path(log: &Path, name: &str) -> PathBuf {
    let mut path = log.as_os_str().to_os_string();
    path.push(".");
    path.push(name);
    PathBuf::from(path)
}

/// Copies the project's `.blaze/profile.txt` and `.blaze/start.txt` (when present) beside `log`
/// so later steps in the same checkout directory do not overwrite earlier steps' profiles.
fn archive_step_traces(dir: &Path, log: &Path) -> Result<(), String> {
    for (rel, name) in STEP_TRACES {
        let src = dir.join(rel);
        if src.is_file() {
            let dst = archived_trace_path(log, name);
            std::fs::copy(&src, &dst).map_err(|e| format!("could not archive {} to {}: {e}", src.display(), dst.display()))?;
        }
    }
    Ok(())
}

/// A failed sample breaks the evidence of inactivity. Require two consecutive
/// observations at the threshold, including a fresh snapshot before signalling.
mod watch {
    use std::{
        collections::BTreeMap,
        fs::OpenOptions,
        os::unix::{fs::OpenOptionsExt as _, process::CommandExt as _},
        path::Path,
        process::{Child, Command, ExitStatus, Stdio},
        time::{Duration, Instant},
    };

    #[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
    struct WorkerStart {
        ps_lstart: String,
        proc_start: Option<u64>,
    }

    #[derive(Default)]
    struct Sample {
        // A reused PID starts a new CPU history.
        cpu: BTreeMap<(u32, WorkerStart), u64>,
        workers: BTreeMap<u32, WorkerStart>,
        logs: [u64; 2],
    }

    impl Sample {
        fn record_live(&mut self, leader: u32, live_workers: &mut BTreeMap<u32, WorkerStart>) -> Result<(), String> {
            if !self.cpu.keys().any(|(pid, _)| *pid == leader) {
                // The leader may have exited mid-poll. Keep both sets for survivor checks.
                live_workers.append(&mut self.workers);
                return Err(format!("ps missed process {leader}"));
            }
            *live_workers = std::mem::take(&mut self.workers);
            Ok(())
        }
    }

    // Darwin prints minutes and hundredths, Linux can prefix whole days.
    fn centiseconds(time: &str) -> Option<u64> {
        let number = |s: &str| {
            let Ok(value) = s.parse::<u64>() else { return None };
            s.bytes().all(|b| b.is_ascii_digit()).then_some(value)
        };
        let (days, clock) = time.split_once('-').unwrap_or(("0", time));
        let (prefix, seconds) = clock.rsplit_once(':')?;
        let (hours, minutes) = prefix.split_once(':').unwrap_or(("0", prefix));
        let (seconds, fraction) = seconds.split_once('.').unwrap_or((seconds, "00"));
        let seconds = number(seconds)?;
        if seconds >= 60 || !matches!(fraction.len(), 1 | 2) {
            return None;
        }
        let fraction = number(fraction)?.checked_mul(if fraction.len() == 1 { 10 } else { 1 })?;
        let hours = number(days)?.checked_mul(24)?.checked_add(number(hours)?)?;
        let minutes = hours.checked_mul(60)?.checked_add(number(minutes)?)?;
        minutes.checked_mul(60)?.checked_add(seconds)?.checked_mul(100)?.checked_add(fraction)
    }

    enum Workers<'a> {
        Live(&'a BTreeMap<u32, WorkerStart>),
        AfterExit(&'a BTreeMap<u32, WorkerStart>),
    }

    fn parse_with(
        text: &str,
        leader: u32,
        workers: Workers<'_>,
        observe: impl Fn(u32, u64) -> Result<Option<(u64, Option<u64>)>, String>,
    ) -> Result<Sample, String> {
        let mut children = BTreeMap::<u32, Vec<u32>>::new();
        let mut rows = BTreeMap::new();
        let known = match workers {
            Workers::Live(known) | Workers::AfterExit(known) => known,
        };
        let mut pending = Vec::new();
        for line in text.lines() {
            let mut fields = line.split_whitespace();
            let malformed = || format!("invalid ps row {line:?}");
            let mut id = || fields.next().ok_or_else(malformed)?.parse::<u32>().map_err(|_| malformed());
            let (pid, parent, group) = (id()?, id()?, id()?);
            if fields.next().ok_or_else(malformed)?.starts_with('Z') {
                continue;
            }
            let time = fields.next().and_then(centiseconds).ok_or_else(malformed)?;
            let start = fields.collect::<Vec<_>>().join(" ");
            if start.is_empty() || rows.insert(pid, (time, group, start)).is_some() {
                return Err(malformed());
            }
            children.entry(parent).or_default().push(pid);
        }
        if text.is_empty() {
            return Err("ps returned an empty process table".into());
        }
        for (&pid, expected) in known {
            if rows.get(&pid).is_some_and(|(_, _, start)| *start == expected.ps_lstart) {
                pending.push((pid, Some(expected)));
            }
        }
        // After reaping, a replacement leader also invalidates the old group ID.
        if !rows.contains_key(&leader) {
            if let Some(direct) = children.get(&leader) {
                pending.extend(direct.iter().map(|&child| (child, None)));
            }
        } else if matches!(workers, Workers::Live(_)) {
            pending.push((leader, None));
        } else if rows.remove(&leader).is_some() {
            rows.retain(|_, (_, group, _)| *group != leader);
        }
        pending.extend(rows.iter().filter_map(|(&pid, (_, group, _))| (*group == leader).then_some((pid, None))));
        let mut sample = Sample::default();
        while let Some((pid, expected)) = pending.pop() {
            let Some((time, _, _)) = rows.get(&pid) else { continue };
            let reading = observe(pid, *time)?;
            // A detached root must still match. Keep rejected rows available
            // in case a confirmed parent independently reaches this PID.
            if let Some(old) = expected {
                if !reading.is_some_and(|(_, born)| born == old.proc_start) {
                    continue;
                }
            }
            // Group and parent edges survive an exit between ps and /proc.
            if let Some(descendants) = children.get(&pid) {
                pending.extend(descendants.iter().map(|&child| (child, None)));
            }
            let Some((_, _, ps_lstart)) = rows.remove(&pid) else { continue };
            let Some((time, proc_start)) = reading else { continue };
            let start = WorkerStart { ps_lstart, proc_start };
            if pid != leader {
                sample.workers.insert(pid, start.clone());
            }
            sample.cpu.insert((pid, start), time);
        }
        Ok(sample)
    }

    #[cfg(any(target_os = "linux", test))]
    fn ticks_and_start(stat: &[u8]) -> Result<(u64, u64), String> {
        // The command in field 2 can contain spaces, ')' and non-UTF-8 bytes.
        let mut parts = stat.rsplitn(2, |b| *b == b')');
        let tail = parts.next().ok_or("missing stat fields")?;
        parts.next().ok_or("missing command delimiter")?;
        let mut fields = std::str::from_utf8(tail).map_err(|e| e.to_string())?.split_ascii_whitespace();
        let user = fields.nth(11).ok_or("missing utime")?.parse::<u64>().map_err(|e| format!("utime: {e}"))?;
        let system = fields.next().ok_or("missing stime")?.parse::<u64>().map_err(|e| format!("stime: {e}"))?;
        let child_user = fields.next().ok_or("missing cutime")?.parse::<u64>().map_err(|e| format!("cutime: {e}"))?;
        let child_system = fields.next().ok_or("missing cstime")?.parse::<u64>().map_err(|e| format!("cstime: {e}"))?;
        let start = fields.nth(4).ok_or("missing starttime")?.parse::<u64>().map_err(|e| format!("starttime: {e}"))?;
        Ok((user.saturating_add(system).saturating_add(child_user).saturating_add(child_system), start))
    }

    fn sample(pid: u32, workers: Workers<'_>, limit: Duration) -> Result<Sample, String> {
        let output = blaze_script::run_within(
            &["/bin/ps", "-A", "-o", "pid=,ppid=,pgid=,state=,time=,lstart="],
            Path::new("."),
            limit,
        )?.ok_or_else(|| format!("ps timed out after {limit:?}"))?;
        if output.status != 0 {
            return Err(format!("ps {}: {}", output.status, String::from_utf8_lossy(&output.stderr)));
        }
        #[cfg(not(target_os = "linux"))]
        let observe = |_: u32, time| Ok(Some((time, None)));
        // Linux TIME and lstart both round to seconds. Read both precise
        // counters together, only for candidates in the watched tree.
        #[cfg(target_os = "linux")]
        let observe = |worker: u32, _: u64| {
            let path = format!("/proc/{worker}/stat");
            match std::fs::read(&path) {
                Ok(stat) => {
                    let (ticks, born) = ticks_and_start(&stat).map_err(|e| format!("{path}: {e}"))?;
                    Ok(Some((ticks, Some(born))))
                }
                Err(e) if worker != pid && e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(e) => Err(format!("{path}: {e}")),
            }
        };
        parse_with(&String::from_utf8_lossy(&output.stdout), pid, workers, observe)
    }

    const MAX_SAMPLE_FAILURES: u32 = 20;

    #[derive(Default)]
    struct Monitor {
        last: Option<Sample>,
        high_water: BTreeMap<(u32, WorkerStart), u64>,
        progress: Duration,
        failures: u32,
    }

    impl Monitor {
        fn sampling_failed(&mut self, pid: u32, why: &str) -> Result<(), String> {
            self.last = None;
            self.failures = self.failures.saturating_add(1);
            if self.failures >= MAX_SAMPLE_FAILURES {
                return Err(format!(
                    "monitoring unavailable after {} consecutive sampling failures ({why}); refusing to kill pid {pid} without confirmed 0% CPU stall",
                    self.failures
                ));
            }
            Ok(())
        }

        fn stalled(&mut self, now: Duration, next: Sample, threshold: Duration) -> bool {
            self.failures = 0;
            let mut progressed = self.last.as_ref().is_none_or(|last| last.logs != next.logs);
            for (identity, &ticks) in &next.cpu {
                // A new worker is activity even before its first tick. Keep maxima
                // across missing rows and failures so regressions cannot buy time.
                let prev = self.high_water.entry(identity.clone()).or_insert_with(|| {
                    progressed = true;
                    0
                });
                progressed |= ticks > *prev;
                *prev = (*prev).max(ticks);
            }
            if progressed {
                self.progress = now;
            }
            self.last = Some(next);
            now.saturating_sub(self.progress) >= threshold
        }
    }

    fn stop(child: &mut Child, reason: &str) -> Result<(), String> {
        let mut errors = String::new();
        let pid = child.id();
        // The unreaped leader pins its group ID. Detached PIDs can be reused.
        let target = format!("-{pid}");
        match Command::new("/bin/kill").args(["-KILL", "--", &target]).output() {
            Ok(out) if out.status.success() => {}
            Ok(out) => errors.push_str(&format!("; kill {target}: {}", String::from_utf8_lossy(&out.stderr))),
            Err(e) => errors.push_str(&format!("; kill {target}: {e}")),
        }
        if let Err(e) = child.kill() {
            errors.push_str(&format!("; kill leader: {e}"));
        }
        let sent = Instant::now();
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) if sent.elapsed() < Duration::from_secs(5) => std::thread::sleep(Duration::from_millis(10)),
                Ok(None) => {
                    errors.push_str("; leader still alive five seconds after kill");
                    break;
                }
                Err(e) => {
                    errors.push_str(&format!("; reap: {e}"));
                    break;
                }
            }
        }
        if errors.is_empty() { Ok(()) } else { Err(format!("{reason}{errors}")) }
    }

    pub(super) enum End {
        Exited(ExitStatus),
        Stalled(String),
    }

    pub(super) enum WatchError {
        Operation(String),
        MonitoringUnavailable { reason: String, wall: Duration },
    }

    impl From<String> for WatchError {
        fn from(reason: String) -> Self {
            Self::Operation(reason)
        }
    }

    pub(super) fn run(command: &mut Command, log: &Path, threshold: Duration) -> Result<(End, Duration), WatchError> {
        let file = |ext: &str| {
            let path = log.with_extension(ext);
            OpenOptions::new().write(true).create_new(true).mode(0o600).open(&path)
                .map_err(|e| format!("{}: {e}", path.display()))
        };
        // Follow the original descriptors even if the log paths change.
        let stdout = file("out")?;
        let stderr = file("err")?;
        let log_bytes = || -> Result<[u64; 2], String> {
            let out = stdout.metadata().map_err(|e| format!("stdout metadata: {e}"))?;
            let err = stderr.metadata().map_err(|e| format!("stderr metadata: {e}"))?;
            Ok([out.len(), err.len()])
        };
        command.process_group(0).stdin(Stdio::null())
            .stdout(stdout.try_clone().map_err(|e| format!("stdout: {e}"))?)
            .stderr(stderr.try_clone().map_err(|e| format!("stderr: {e}"))?);
        let mut monitor = Monitor::default();
        let mut live_workers = BTreeMap::new();
        let sample_limit = Duration::from_secs(5);
        sample(std::process::id(), Workers::Live(&live_workers), sample_limit)
            .and_then(|mut probe| probe.record_live(std::process::id(), &mut BTreeMap::new()))
            .map_err(|why| format!("watchdog preflight failed: {why}"))?;
        log_bytes()?;
        let start = Instant::now();
        let mut child = command.spawn().map_err(|e| format!("spawn: {e}"))?;
        let unavailable = |reason| WatchError::MonitoringUnavailable { reason, wall: start.elapsed() };
        let pid = child.id();
        let verify_exit = |end: Result<End, String>, mut live_workers: BTreeMap<u32, WorkerStart>| {
            let wall = start.elapsed();
            let deadline = Instant::now() + Duration::from_secs(2);
            let verification_error = |why: String| match &end {
                Ok(_) => unavailable(why),
                Err(error) => unavailable(format!("{error}; {why}")),
            };
            loop {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    return Err(verification_error(format!(
                        "could not confirm exit of all descendants of pid {pid} within 2s; last workers (pid: start): {live_workers:?}",
                    )));
                }
                let survivors = sample(pid, Workers::AfterExit(&live_workers), remaining)
                    .map_err(|why| verification_error(format!(
                        "checking descendants of exited pid {pid}: {why}; last workers (pid: start): {live_workers:?}",
                    )))?;
                if survivors.cpu.is_empty() {
                    return end.map(|outcome| (outcome, wall)).map_err(unavailable);
                }
                live_workers = survivors.workers;
                std::thread::sleep(Duration::from_millis(20).min(deadline.saturating_duration_since(Instant::now())));
            }
        };
        let mut confirming = false;
        let mut next_sample = Duration::ZERO;
        loop {
            if let Some(status) = child.try_wait().map_err(|e| unavailable(format!("wait: {e}")))? {
                return verify_exit(Ok(End::Exited(status)), live_workers);
            }
            // Keep exit timing finer than the sampling interval for quick no-op builds.
            if start.elapsed() < next_sample {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            }
            let reading = sample(pid, Workers::Live(&live_workers), sample_limit).and_then(|mut next| {
                next.record_live(pid, &mut live_workers)?;
                next.logs = log_bytes()?;
                Ok(next)
            });
            if let Some(status) = child.try_wait().map_err(|e| unavailable(format!("wait: {e}")))? {
                // A live sample can miss a leader reaped here. Always confirm with a fresh table.
                if let Err(why) = &reading {
                    eprintln!("smoke: live sample at exit of pid {pid}: {why}");
                }
                return verify_exit(Ok(End::Exited(status)), live_workers);
            }
            let stalled = match reading {
                Ok(next) => monitor.stalled(start.elapsed(), next, threshold),
                Err(why) => {
                    if monitor.failures == 0 {
                        eprintln!("smoke: cannot establish inactivity: {why}");
                    }
                    monitor.sampling_failed(child.id(), &why).map_err(unavailable)?;
                    false
                }
            };
            if confirming && stalled {
                let reason = format!("stalled for {threshold:?} without CPU, worker or log activity");
                let end = stop(&mut child, &reason).map(|()| End::Stalled(reason));
                return verify_exit(end, live_workers);
            }
            confirming = stalled;
            if !confirming {
                next_sample = start.elapsed().saturating_add(Duration::from_millis(250));
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{BTreeMap, MAX_SAMPLE_FAILURES, Monitor, Sample, WorkerStart, Workers, parse_with, ticks_and_start};
        use super::super::PROBE_STALL;
        use std::time::Duration;

        fn parse(text: &str, leader: u32, workers: Workers<'_>) -> Result<Sample, String> {
            parse_with(text, leader, workers, |_, time| Ok(Some((time, None))))
        }

        #[test]
        fn tracks_group_and_detached_descendants() -> Result<(), String> {
            let table = "5 4 5 S 00:00:00 day one\n4 2 4 S 0:00.01 day one\n2 1 2 S 0:00.00 day one\n3 1 2 S 0:00.00 day one\n6 1 6 S 0:02.00 day one";
            let sample = parse(table, 2, Workers::Live(&BTreeMap::new()))?;
            assert_eq!(sample.cpu.keys().map(|key| key.0).collect::<Vec<_>>(), [2, 3, 4, 5]);
            assert_eq!(sample.workers.keys().copied().collect::<Vec<_>>(), [3, 4, 5]);
            let surviving = parse_with(table, 2, Workers::Live(&BTreeMap::new()), |pid, time| {
                if pid == 4 { Ok(None) } else { Ok(Some((time, None))) }
            })?;
            assert_eq!(surviving.cpu.keys().map(|key| key.0).collect::<Vec<_>>(), [2, 3, 5]);
            assert_eq!(surviving.workers.keys().copied().collect::<Vec<_>>(), [3, 5]);
            let detached = "2 1 2 S 0:00.00 day one\n3 1 3 S 0:00.01 day one";
            let moved = parse(detached, 2, Workers::Live(&sample.workers))?;
            let day_one = WorkerStart { ps_lstart: "day one".into(), proc_start: None };
            assert_eq!(moved.workers, BTreeMap::from([(3, day_one.clone())]));
            assert!(parse(table, 9, Workers::Live(&BTreeMap::new()))?.record_live(9, &mut BTreeMap::new()).is_err());
            let mut live_workers = sample.workers.clone();
            let mut live = parse("2 1 2 S 0:00.00 day one\n4 1 4 S 0:00.02 day one", 2, Workers::Live(&live_workers))?;
            live.record_live(2, &mut live_workers)?;
            assert_eq!(live_workers, BTreeMap::from([(4, day_one.clone())]));
            let mut tracked = live_workers.clone();
            let mut missing = parse("5 1 2 S 0:00.02 day one", 2, Workers::Live(&tracked))?;
            assert!(missing.record_live(2, &mut tracked).is_err());
            assert_eq!(tracked.keys().copied().collect::<Vec<_>>(), [4, 5]);
            let detached = parse("5 1 5 S 0:00.03 day one", 2, Workers::AfterExit(&tracked))?;
            assert!(detached.workers.contains_key(&5));
            let unseen = parse("6 2 6 S 0:00.01 day one", 2, Workers::AfterExit(&BTreeMap::new()))?;
            assert!(unseen.workers.contains_key(&6));
            let replaced = "2 1 2 S 0:00.00 day one\n4 1 4 S 0:00.00 day two";
            assert!(parse(replaced, 2, Workers::Live(&live_workers))?.workers.is_empty());
            let replacement_group = "2 1 2 S 0:00.00 day two\n3 2 2 S 0:00.00 day two";
            assert!(parse(replacement_group, 2, Workers::AfterExit(&live_workers))?.cpu.is_empty());
            assert!(parse("2 1 2 S 0:00.00", 2, Workers::Live(&BTreeMap::new())).is_err());
            // PID 5 disappeared and was reused outside the group within the same ps second.
            let reused = "2 1 2 S 0:00.00 day one\n4 1 4 S 0:00.03 day one\n5 1 5 S 0:00.00 day one";
            assert!(parse(reused, 2, Workers::Live(&sample.workers))?.workers.contains_key(&5));
            let new_start = reused.replace("5 1 5 S 0:00.00 day one", "5 1 5 S 0:00.00 day two");
            assert!(!parse(&new_start, 2, Workers::Live(&sample.workers))?.workers.contains_key(&5));
            let next = parse(reused, 2, Workers::Live(&live_workers))?;
            assert_eq!(next.cpu.into_keys().map(|key| key.0).collect::<Vec<_>>(), [2, 4]);
            let after = "3 1 2 S 0:00.00 day one\n4 1 4 S 0:00.00 day one\n5 1 5 S 0:00.00 day one";
            let remaining = parse(after, 2, Workers::AfterExit(&next.workers))?;
            assert_eq!(remaining.cpu.into_keys().map(|key| key.0).collect::<Vec<_>>(), [3, 4]);
            let moved = parse("3 1 3 S 0:00.01 day one", 2, Workers::AfterExit(&remaining.workers))?;
            assert_eq!(moved.workers, BTreeMap::from([(3, day_one)]));
            assert!(parse("6 1 6 S 0:00.00 day one", 2, Workers::AfterExit(&remaining.workers))?.cpu.is_empty());
            assert!(parse("2 1 2 S NaN 0:00", 2, Workers::Live(&BTreeMap::new())).is_err());
            Ok(())
        }

        #[test]
        fn zombies_are_neither_workers_nor_survivors() -> Result<(), String> {
            let zombies = "3 1 2 Z+ 0:00.00 day one\n4 1 4 Z 0:00.01 day one";
            let known = BTreeMap::from([(4, WorkerStart { ps_lstart: "day one".into(), proc_start: None })]);
            let live = parse(&format!("2 1 2 S 0:00.00 day one\n{zombies}"), 2, Workers::Live(&known))?;
            assert!(live.workers.is_empty());
            assert!(parse(zombies, 2, Workers::AfterExit(&known))?.cpu.is_empty());
            Ok(())
        }

        #[test]
        fn detached_pid_must_match_before_visiting_children() -> Result<(), String> {
            let known = BTreeMap::from([(4, WorkerStart { ps_lstart: "day one".into(), proc_start: Some(41) })]);
            for (start, born) in [("day two", Some(41)), ("day one", None), ("day one", Some(42))] {
                let table = format!("4 1 4 S 0:00 {start}\n5 4 5 S 0:00 child");
                let sample = parse_with(&table, 2, Workers::AfterExit(&known), |pid, time| {
                    if pid != 4 || start != "day one" {
                        return Err(format!("observed unrelated PID {pid}"));
                    }
                    Ok(born.map(|ticks| (time, Some(ticks))))
                })?;
                assert!(sample.cpu.is_empty());
                assert!(sample.workers.is_empty());
            }
            Ok(())
        }

        #[test]
        fn linux_cpu_includes_waited_children_after_the_command() {
            assert_eq!(ticks_and_start(b"2 (a ) b) S 1 2 3 4 5 6 7 8 9 10 31 11 100 200 0 0 0 0 731"), Ok((342, 731)));
            assert!(ticks_and_start(b"2 (a) S 1").is_err());
        }

        #[test]
        fn failed_sampling_invalidates_stall_evidence_and_recovery_resets_errors() -> Result<(), String> {
            let idle = "2 1 2 S 0:00.00 day one";
            let mut monitor = Monitor::default();
            assert!(!monitor.stalled(Duration::ZERO, parse(idle, 2, Workers::Live(&BTreeMap::new()))?, PROBE_STALL));
            assert!(monitor.stalled(PROBE_STALL, parse(idle, 2, Workers::Live(&BTreeMap::new()))?, PROBE_STALL));
            monitor.sampling_failed(2, "ps")?;
            assert_eq!(monitor.progress, Duration::ZERO);
            assert!(!monitor.stalled(PROBE_STALL, parse(idle, 2, Workers::Live(&BTreeMap::new()))?, PROBE_STALL));
            for _ in 1..MAX_SAMPLE_FAILURES {
                monitor.sampling_failed(2, "stdout metadata")?;
            }
            let result = monitor.sampling_failed(2, "stderr metadata");
            assert!(result.is_err_and(|why| why.contains("pid 2") && why.contains("stderr metadata")));
            assert_eq!(monitor.progress, PROBE_STALL);
            Ok(())
        }

        #[test]
        fn cpu_must_exceed_the_previous_peak() -> Result<(), String> {
            let mut monitor = Monitor::default();
            let reading = |time| parse(&format!("2 1 2 S {time} day one"), 2, Workers::Live(&BTreeMap::new()));
            assert!(!monitor.stalled(Duration::ZERO, reading("9:59.99")?, PROBE_STALL));
            assert!(monitor.stalled(PROBE_STALL, reading("0:00.01")?, PROBE_STALL));
            assert!(monitor.stalled(PROBE_STALL, reading("9:59.99")?, PROBE_STALL));
            assert!(!monitor.stalled(PROBE_STALL, reading("10:00.00")?, PROBE_STALL));
            Ok(())
        }

        #[test]
        fn reused_worker_pid_starts_a_new_cpu_history() -> Result<(), String> {
            let mut monitor = Monitor::default();
            let reading = |row| parse(&format!("2 1 2 S 0:00.00 day one\n3 2 3 S {row}"), 2, Workers::Live(&BTreeMap::new()));
            assert!(!monitor.stalled(Duration::ZERO, reading("9:59.99 day one")?, PROBE_STALL));
            assert!(!monitor.stalled(PROBE_STALL, reading("0:00.00 day two")?, PROBE_STALL));
            assert!(!monitor.stalled(PROBE_STALL * 2, reading("0:00.01 day two")?, PROBE_STALL));
            Ok(())
        }

        #[test]
        fn every_progress_signal_cancels_a_pending_kill() -> Result<(), String> {
            let idle = "2 1 2 S 0:00.00 day one";
            for (rows, logs) in [
                ("2 1 2 S 0:00.01 day one", [0, 0]),
                ("2 1 2 S 0:00.00 day one\n3 2 3 S 0:00.00 day one", [0, 0]),
                (idle, [1, 0]),
                (idle, [0, 1]),
            ] {
                let mut monitor = Monitor::default();
                assert!(!monitor.stalled(Duration::ZERO, parse(idle, 2, Workers::Live(&BTreeMap::new()))?, PROBE_STALL));
                assert!(monitor.stalled(PROBE_STALL, parse(idle, 2, Workers::Live(&BTreeMap::new()))?, PROBE_STALL));
                let mut fresh = parse(rows, 2, Workers::Live(&BTreeMap::new()))?;
                fresh.logs = logs;
                assert!(!monitor.stalled(PROBE_STALL, fresh, PROBE_STALL));
            }
            Ok(())
        }
    }
}

#[derive(Clone, Copy)]
enum Probe {
    Standalone,
    Jit,
}

impl Probe {
    fn name(self) -> &'static str {
        match self {
            Probe::Standalone => "hello-rs",
            Probe::Jit => "jit-regress",
        }
    }

    fn prepare(self, work: &Path, root: &Path) -> Result<(PathBuf, Option<PathBuf>), String> {
        match self {
            Probe::Standalone => {
                let dir = work.join("standalone");
                let source = dir.join("hello.rs");
                std::fs::create_dir(&dir)
                    .and_then(|()| std::fs::write(&source, STANDALONE_SOURCE))
                    .map_err(|e| format!("creating {}: {e}", source.display()))?;
                Ok((dir, Some(source)))
            }
            Probe::Jit => {
                let dir = work.join(self.name());
                let manifest = jit_manifest(root)?;
                std::fs::create_dir_all(dir.join("src"))
                    .and_then(|()| std::fs::write(dir.join("Cargo.toml"), manifest))
                    .and_then(|()| std::fs::write(dir.join("src/main.rs"), JIT_SOURCE))
                    .map_err(|e| format!("creating {}: {e}", dir.display()))?;
                Ok((dir, None))
            }
        }
    }

    fn check(self, status: std::process::ExitStatus, log: &Path) -> Result<(), String> {
        if !status.success() {
            return Err(format!("expected exit 0, got {status}"));
        }
        let expected = match self {
            Probe::Standalone => STANDALONE_EXPECTED,
            Probe::Jit => JIT_EXPECTED,
        };
        let out = log.with_extension("out");
        let text = std::fs::read_to_string(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        if !text.lines().any(|line| line == expected) {
            return Err(format!("missing exact line `{expected}` in {}", out.display()));
        }
        Ok(())
    }
}

/// What every step of the run shares.
struct Smoke {
    blaze: PathBuf,
    work: PathBuf,
    root: PathBuf,
    /// This script's own HOME and PATH, the only variables handed on.
    home_dir: OsString,
    /// Caller's ambient toolchain shelf (`${BLAZE_HOME:-$HOME/.blaze}/toolchain`), read-only
    /// source for seeding each project's fresh `BLAZE_HOME/toolchain` with the checkout's `PINNED`
    /// manifest and referenced packs without symlinks (`O_NOFOLLOW`) or remote 404 fetches.
    ambient_toolchain_dir: PathBuf,
    path: OsString,
}

struct AmbientShelf<'a>(&'a Path);

impl Shelf for AmbientShelf<'_> {
    type Error = std::io::Error;
    type Bytes = Vec<u8>;

    fn at(&self) -> shelf::ShelfAt {
        shelf::ShelfAt::Elsewhere
    }

    fn size(&mut self, name: &str) -> std::io::Result<Option<u64>> {
        match self.0.join(name).symlink_metadata() {
            Ok(meta) if meta.is_file() => Ok(Some(meta.len())),
            Ok(_) => Err(std::io::Error::other("expected a regular shelf file")),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn read(&mut self, name: &str, size: u64) -> std::io::Result<Vec<u8>> {
        use std::io::Read;
        let mut bytes = Vec::new();
        File::open(self.0.join(name))?.take(size).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

/// Seeds `dst_toolchain` with private copies of the verified `PINNED` manifest and its packs.
/// Keep the verified bytes until every claim passes so a missing pack leaves no partial shelf.
/// Returns `Ok(true)` when the full pinned shelf was seeded, `Ok(false)` when `PINNED` or any
/// referenced pack is absent in `src_toolchain` (leaving `blaze` to cut/fetch as usual).
fn seed_pinned_toolchain_shelf(root: &Path, src_toolchain: &Path, dst_toolchain: &Path) -> Result<bool, String> {
    let pinned_path = root.join("crates/blaze-toolchain/PINNED");
    let raw_pin = match std::fs::read_to_string(&pinned_path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", pinned_path.display())),
    };
    let pin_hex = raw_pin.trim();
    let mut expected_bytes = [0u8; 32];
    if pin_hex.len() != 64 || !matches!(blaze_hex::decode_into(pin_hex.as_bytes(), &mut expected_bytes), Ok(32)) {
        return Err(format!("{}: invalid PINNED toolchain hex `{pin_hex}`", pinned_path.display()));
    }
    let expected_id = ToolchainId(expected_bytes);
    let src_manifest = src_toolchain.join(pin_hex);
    let mut source = AmbientShelf(src_toolchain);
    let manifest_bytes = match shelf::open_manifest(&mut source, expected_id) {
        Ok(bytes) => bytes,
        Err(e) if e.why == shelf::Why::Absent => return Ok(false),
        Err(e) => return Err(format!("{}: invalid pinned toolchain manifest: {e}", src_manifest.display())),
    };
    let view = ToolchainView::open(&manifest_bytes, expected_id)
        .map_err(|e| format!("{}: invalid pinned toolchain manifest: {e:?}", src_manifest.display()))?;
    let mut packs = std::collections::BTreeMap::new();
    for krate in view.crates() {
        // Multiple crates can share a source pack, but must agree on its kind and size.
        let name = blaze_hex::Hex(&krate.pack).to_string();
        let claim = (krate.pack_kind, krate.pack_len);
        if let Some((prior, _)) = packs.get(&name) {
            if *prior != claim {
                return Err(format!("{}: conflicting claims for pack {name}", src_manifest.display()));
            }
        } else {
            let bytes = match shelf::open_pack(&mut source, expected_id, &krate) {
                Ok(bytes) => bytes,
                Err(e) if e.why == shelf::Why::Absent => return Ok(false),
                Err(e) => return Err(format!("{}: invalid pinned toolchain pack: {e}", src_toolchain.display())),
            };
            packs.insert(name, (claim, bytes));
        }
    }
    std::fs::create_dir_all(dst_toolchain).map_err(|e| format!("{}: {e}", dst_toolchain.display()))?;
    let publish = |name: &str, bytes: &[u8]| {
        use std::io::Write;
        let dst = dst_toolchain.join(name);
        atomic::publish_with(&dst, false, |file| {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                file.set_permissions(std::fs::Permissions::from_mode(0o600))?;
            }
            file.write_all(bytes)
        })
        .map_err(|e| format!("publishing {}: {e}", dst.display()))
    };
    for (name, (_, bytes)) in packs {
        publish(&name, &bytes)?;
    }
    // Install the manifest last, matching `ensure.rs`'s atomic ordering invariant.
    publish(pin_hex, &manifest_bytes)?;
    Ok(true)
}

impl Smoke {
    /// A child's whole environment: nothing inherited but HOME (the toolchain blaze fetched is
    /// the machine's) and PATH (the C driver).
    fn env<'a>(&'a self, home: &'a Path) -> [(&'static str, &'a OsStr); 6] {
        [
            ("HOME", self.home_dir.as_os_str()),
            ("PATH", self.path.as_os_str()),
            ("TERM", OsStr::new("dumb")),
            ("LANG", OsStr::new("C.UTF-8")),
            ("BLAZE_NO_DAEMON", OsStr::new("1")),
            (blaze_paths::env_vars::BLAZE_HOME, home.as_os_str()),
        ]
    }

    fn log(&self, project: &str, what: &str) -> PathBuf {
        self.work.join("logs").join(format!("{project}-{what}"))
    }

    /// The project's copy of its fixture, with the source of the cold step.
    fn make(&self, project: &str, dir: &Path) -> Result<(), String> {
        let fixture = self.root.join(FIXTURES).join(project);
        std::fs::create_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        std::fs::create_dir(dir.join("src")).map_err(|e| format!("{}/src: {e}", dir.display()))?;
        for name in FIXTURE_FILES {
            let from = fixture.join(name);
            if name == "Cargo.toml" || from.try_exists().map_err(|e| format!("{}: {e}", from.display()))? {
                std::fs::copy(&from, dir.join(name)).map_err(|e| format!("{} could not be copied: {e}", from.display()))?;
            }
        }
        let (body, comment) = Step::Cold.source_state();
        write_source(dir, project, body, comment)
    }

    fn child(
        &self,
        command: &str,
        dir: &Path,
        home: &Path,
        log: &Path,
        threshold: Duration,
    ) -> Result<Duration, (Outcome, Option<Duration>)> {
        let mut cmd = std::process::Command::new(&self.blaze);
        cmd.current_dir(dir).env_clear().envs(self.env(home)).arg(command);
        let (end, wall) = watch::run(&mut cmd, log, threshold).map_err(|error| match error {
            watch::WatchError::Operation(reason) => (Outcome::Failed(reason), None),
            watch::WatchError::MonitoringUnavailable { reason, wall } => (Outcome::MonitoringUnavailable(reason), Some(wall)),
        })?;
        if let Err(why) = archive_step_traces(dir, log) {
            eprintln!("{SCRIPT}: {}: {why}", log.display());
        }
        let status = match end {
            watch::End::Stalled(why) => {
                eprintln!("{SCRIPT}: {}: {why}", log.display());
                return Err((Outcome::TimedOut(wall), Some(wall)));
            }
            watch::End::Exited(status) => status,
        };
        let expected = if command == "check" { CHECK_STATUS } else { 0 };
        let why = match status.code() {
            Some(code) if code == expected => return Ok(wall),
            Some(code) => format!("exited {code}, expected {expected}"),
            None => format!("was ended by {status}"),
        };
        Err((Outcome::Failed(why), Some(wall)))
    }

    /// Run one monitored step and check what it printed.
    fn step(&self, project: &str, step: Step, dir: &Path, home: &Path) -> (Outcome, Option<Duration>) {
        let command = match step {
            Step::Check => "check",
            Step::Test => "test",
            Step::Cold | Step::NoOp | Step::BodyEdit | Step::Comment => "run",
        };
        let log = self.log(project, step.word());
        let wall = match self.child(command, dir, home, &log, step.stall_threshold()) {
            Ok(wall) => wall,
            Err(failure) => return failure,
        };
        if step == Step::Check {
            let out = log.with_extension("out");
            let outcome = match read_text_lossy(&out) {
                Err(e) => Outcome::Failed(format!("its output {}: {e}", out.display())),
                Ok(text) if text.lines().any(|it| it.trim() == CHECK_SAYS) => Outcome::Ok,
                Ok(text) => Outcome::Failed(format!(
                    "exited {CHECK_STATUS} and printed no `{CHECK_SAYS}` line (its last line: `{}`)",
                    text.lines().last().unwrap_or("").trim_end()
                )),
            };
            return (outcome, Some(wall));
        }
        if step == Step::Test {
            let out = log.with_extension("out");
            let outcome = match read_text_lossy(&out) {
                Err(e) => Outcome::Failed(format!("its output {}: {e}", out.display())),
                Ok(text) if one_test_passed(&text) => Outcome::Ok,
                Ok(_) => Outcome::Failed("exited 0 without reporting one executed and passing test".to_owned()),
            };
            return (outcome, Some(wall));
        }
        let line = expected(project, step.source_state().0);
        (Self::check_line(&log, &line), Some(wall))
    }

    fn check_line(log: &Path, line: &str) -> Outcome {
        let out = log.with_extension("out");
        match read_text_lossy(&out) {
            Err(e) => Outcome::Failed(format!("its output {}: {e}", out.display())),
            Ok(text) if text.lines().any(|it| it.trim_end() == line) => Outcome::Ok,
            Ok(text) => Outcome::Failed(format!(
                "exited 0 and printed no line `{line}` (its last line: `{}`)",
                text.lines().last().unwrap_or("").trim_end()
            )),
        }
    }

    fn probe(&self, probe: Probe, available: &mut Option<&Path>, failures: &mut Failures) -> StepResult {
        let name = probe.name();
        let Some(home) = *available else {
            eprintln!("{SCRIPT}: {name} skipped: a child may still be using the home");
            return StepResult { word: Word::Skipped, tenths: None };
        };
        let log = self.work.join("logs").join(name);
        let start = std::time::Instant::now();
        let result = probe.prepare(&self.work, &self.root).and_then(|(dir, source)| {
            let mut cmd = std::process::Command::new(&self.blaze);
            cmd.current_dir(&dir).env_clear().envs(self.env(home)).arg("run").args(source);
            let (end, _) = watch::run(&mut cmd, &log, PROBE_STALL).map_err(|error| match error {
                watch::WatchError::Operation(reason) => reason,
                watch::WatchError::MonitoringUnavailable { reason, .. } => {
                    *available = None;
                    reason
                }
            })?;
            if let Err(why) = archive_step_traces(&dir, &log) {
                eprintln!("{SCRIPT}: {}: {why}", log.display());
            }
            match end {
                watch::End::Exited(status) => probe.check(status, &log),
                watch::End::Stalled(why) => Err(why),
            }
        });
        let outcome = match result {
            Ok(()) => Outcome::Ok,
            Err(why) => Outcome::Failed(why),
        };
        let word = outcome.record(name, failures);
        StepResult { word, tenths: Some(tenths(start.elapsed())) }
    }

    /// What makes a failed step debuggable without a rerun, on standard error: the tails of
    /// its output, of the daemon's log, and of the command's profile (`.blaze/profile.txt`).
    fn diagnose(&self, project: &str, step: &str, dir: &Path, home: &Path) {
        let log = self.log(project, step);
        for ext in ["err", "out"] {
            let path = log.with_extension(ext);
            eprintln!("{SCRIPT}: {project} {step}: the last {TAIL} lines of {}:", path.display());
            print_tail(&path);
        }
        let serve = home.join("serve.log");
        if serve.is_file() {
            eprintln!("{SCRIPT}: {project} {step}: the last {TAIL} lines of {}:", serve.display());
            print_tail(&serve);
        }
        let profile = dir.join(blaze_paths::checkout::PROFILE);
        eprintln!("{SCRIPT}: {project} {step}: the last {TAIL} lines of {}:", profile.display());
        print_tail(&profile);
    }

    /// The six steps of `project`, each one's line pushed to `lines` and each failure's
    /// one-line reason to `failures`. A failure of this script's own setup ends it.
    /// Only return a reusable home when no unmonitored child may still own it.
    fn project(&self, project: &str, lines: &mut StepLines, failures: &mut Failures) -> Option<PathBuf> {
        let dir = self.work.join(project);
        let home = self.work.join(format!("{project}-home"));
        if let Err(why) = std::fs::create_dir(&home)
            .map_err(|e| format!("{}: {e}", home.display()))
            .and_then(|()| {
                let dst_toolchain = home.join(blaze_paths::home::names::TOOLCHAIN);
                seed_pinned_toolchain_shelf(&self.root, &self.ambient_toolchain_dir, &dst_toolchain).map(|_| ())
            })
            .and_then(|()| self.make(project, &dir))
        {
            fail(SCRIPT, &format!("{project}: the project could not be made: {why}"));
        }
        // The chain step that failed, when one has: the chain's later steps are skipped.
        let mut broken: Option<Step> = None;
        let mut monitoring_lost: Option<Step> = None;
        for step in STEPS {
            let (outcome, wall) = match (monitoring_lost, broken) {
                (Some(by), _) => {
                    eprintln!("{SCRIPT}: {project} {} skipped: {} may still be running", step.word(), by.word());
                    (Outcome::Skipped, None)
                }
                (None, Some(by)) if step.blocked_by(by) => {
                    eprintln!(
                        "{SCRIPT}: {project} {} skipped: {} did not pass, so the required source state is unavailable",
                        step.word(),
                        by.word()
                    );
                    (Outcome::Skipped, None)
                }
                (None, None | Some(_)) => {
                    if matches!(step, Step::BodyEdit | Step::Comment) {
                        let (body, comment) = step.source_state();
                        if let Err(why) = write_source(&dir, project, body, comment) {
                            fail(SCRIPT, &format!("{project} {}: the edit: {why}", step.word()));
                        }
                    }
                    self.step(project, step, &dir, &home)
                }
            };
            if matches!(outcome, Outcome::MonitoringUnavailable(_)) {
                monitoring_lost = Some(step);
            }
            let word = outcome.record(&format!("{project} {}", step.word()), failures);
            if matches!(word, Word::Failed | Word::TimedOut) {
                self.diagnose(project, step.word(), &dir, &home);
                if step.in_chain() && broken.is_none() {
                    broken = Some(step);
                }
            }
            lines.push(Line { project: project.to_owned(), step, word, tenths: wall.map(tenths) })
                .unwrap_or_else(|e| fail(SCRIPT, &format!("too many smoke steps: {e}")));
        }
        monitoring_lost.is_none().then_some(home)
    }
}

/// `d` in tenths of a second, rounded to the nearest.
fn tenths(d: Duration) -> u64 {
    u64::try_from((d.as_millis() + 50) / 100).unwrap_or(u64::MAX)
}

/// `d` as the quote writes seconds: `31.2`.
fn tenths_text(d: Duration) -> String {
    let t = tenths(d);
    format!("{}.{}", t / 10, t % 10)
}

/// The project's source written in place, as an editor that truncates and writes saves.
fn write_source(dir: &Path, project: &str, body: u32, comment: bool) -> Result<(), String> {
    let path = dir.join("src").join("main.rs");
    std::fs::write(&path, source(project, body, comment)).map_err(|e| format!("{}: {e}", path.display()))
}

/// The last [`TAIL`] lines of the file at `path`, indented, on standard error.
fn print_tail(path: &Path) {
    match read_text_lossy(path) {
        Ok(text) => {
            let count = text.lines().count();
            for line in text.lines().skip(count.saturating_sub(TAIL)) {
                eprintln!("    {line}");
            }
        }
        Err(e) => eprintln!("    ({}: {e})", path.display()),
    }
}

/// Standard output of a Git command in `root` under the [`GIT`] deadline.
fn git_bytes(root: &Path, argv: &[&str]) -> Result<Vec<u8>, String> {
    match run_within(argv, root, GIT)? {
        None => Err(format!("{} did not end within {} s in {}", argv.join(" "), GIT.as_secs(), root.display())),
        Some(ran) if ran.status == 0 => Ok(ran.stdout),
        Some(ran) => Err(format!("{} exited {} in {}: {}", argv.join(" "), ran.status, root.display(), ran.err().trim())),
    }
}

/// The sha256 of the file at `path`, streamed through a fixed buffer.
fn sha256_file(path: &Path) -> Result<[u8; 32], String> {
    let mut hasher = Sha256::new();
    file_chunks::visit(path, |chunk| {
        hasher.update(chunk);
        Ok(())
    })?;
    Ok(hasher.finish())
}

/// The checkout's tree, and the digest of what differs from it when anything does: `git diff
/// HEAD --binary`, then each untracked file's path and its own sha256.
fn named_tree(root: &Path) -> Result<(String, Option<String>), String> {
    if git_bytes(root, &["git", "rev-parse", "--show-prefix"])?.as_slice() != b"\n" {
        return Err(format!("{} must be the checkout root", root.display()));
    }
    let tree = String::from_utf8_lossy(&git_bytes(root, &["git", "rev-parse", "--verify", "HEAD^{tree}"])?).trim().to_owned();
    if !is_hex(&tree, &TREE_LENS) {
        return Err(format!("invalid git tree id {tree:?}"));
    }
    let diff = git_bytes(root, &["git", "diff", "--no-ext-diff", "--no-textconv", "--binary", &tree, "--"])?;
    let untracked = git_bytes(root, &["git", "ls-files", "--others", "--exclude-standard", "-z"])?;
    if diff.is_empty() && untracked.is_empty() {
        return Ok((tree, None));
    }
    let mut hasher = Sha256::new();
    hasher.update(&diff);
    for path in untracked.split(|byte| *byte == 0).filter(|path| !path.is_empty()) {
        #[cfg(unix)]
        let name = {
            use std::os::unix::ffi::OsStrExt as _;
            OsStr::from_bytes(path)
        };
        #[cfg(windows)]
        let name = OsStr::new(std::str::from_utf8(path).map_err(|e| format!("invalid Git path: {e}"))?);
        let full = root.join(name);
        let kind = full.symlink_metadata().map_err(|e| format!("{}: {e}", full.display()))?.file_type();
        hasher.update(path).update(&[0]);
        if kind.is_symlink() {
            let target = full.read_link().map_err(|e| format!("{}: {e}", full.display()))?;
            hasher.update(target.as_os_str().as_encoded_bytes()).update(&[0]);
        } else if kind.is_file() {
            hasher.update(&sha256_file(&full)?);
        } else {
            return Err(format!("{}: cannot hash special file", full.display()));
        }
    }
    Ok((tree, Some(hex(&hasher.finish()))))
}

/// The run: every project's steps, then the quote on standard output and in `<work>/quote.txt`.
fn smoke(it: &Run) -> ! {
    let canon = |what: &str, path: &str| std::fs::canonicalize(path).unwrap_or_else(|e| fail(SCRIPT, &format!("the {what} {path}: {e}")));
    let (blaze, root) = (canon("blaze", &it.blaze), canon("tree", &it.tree));
    if !blaze.is_file() {
        fail(SCRIPT, &format!("the blaze {} is not a file", blaze.display()));
    }
    if blaze.to_str().is_none() {
        fail(SCRIPT, &format!("the executable path is not UTF-8: {blaze:?}"));
    }
    let work = PathBuf::from(&it.work);
    match std::fs::read_dir(&work) {
        Ok(mut listed) => {
            match listed.next() {
                Some(Ok(_)) => fail(SCRIPT, &format!("the work directory {} is not empty", work.display())),
                Some(Err(e)) => fail(SCRIPT, &format!("reading the work directory {}: {e}", work.display())),
                None => {}
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => fail(SCRIPT, &format!("the work directory {}: {e}", work.display())),
    }
    if let Err(e) = std::fs::create_dir_all(&work).and_then(|()| std::fs::create_dir(work.join("logs"))) {
        fail(SCRIPT, &format!("the work directory {}: {e}", work.display()));
    }
    let work = canon("work", &it.work);
    let (home_dir, ambient_blaze_home, path) = (
        std::env::var_os("HOME"),
        std::env::var_os(blaze_paths::env_vars::BLAZE_HOME),
        std::env::var_os("PATH"),
    );
    let (Some(home_dir), Some(path)) = (home_dir, path) else { fail(SCRIPT, "HOME and PATH are set: the blaze under test gets both and nothing else") };
    let ambient_toolchain_dir = match ambient_blaze_home.filter(|v| !v.is_empty()) {
        Some(bh) => PathBuf::from(bh).join(blaze_paths::home::names::TOOLCHAIN),
        None => PathBuf::from(&home_dir).join(blaze_paths::home::TOOLCHAIN),
    };
    let (tree, dirty) = named_tree(&root).unwrap_or_else(|why| fail(SCRIPT, &why));
    let binary = hex(&sha256_file(&blaze).unwrap_or_else(|why| fail(SCRIPT, &why)));
    let cores = std::thread::available_parallelism()
        .unwrap_or_else(|e| fail(SCRIPT, &format!("reading available parallelism: {e}")));
    let cores = u32::try_from(cores.get()).unwrap_or_else(|e| fail(SCRIPT, &format!("core count: {e}")));
    let run = Smoke { blaze, work: work.clone(), root, home_dir, ambient_toolchain_dir, path };
    let mut lines = StepLines::new();
    let mut failures = FixedVec::new();
    let mut home = None;
    for project in &it.projects {
        let reusable = run.project(project, &mut lines, &mut failures);
        if home.is_none() || (project == "hello" && reusable.is_some()) {
            home = reusable;
        }
    }
    let mut available = home.as_deref();
    let standalone = run.probe(Probe::Standalone, &mut available, &mut failures);
    let jit = if it.jit_regress {
        run.probe(Probe::Jit, &mut available, &mut failures)
    } else {
        StepResult { word: Word::Skipped, tenths: None }
    };
    let summary = format!("hello.rs {standalone}\njit-regress {jit}\n");
    eprint!("{summary}");
    let report = work.join("jit-regress.txt");
    if let Err(e) = atomic::write(&report, summary.as_bytes()) {
        Outcome::Failed(format!("{}: {e}", report.display())).record("probe summary", &mut failures);
    }
    let (final_tree, final_dirty) = named_tree(&run.root).unwrap_or_else(|why| fail(SCRIPT, &why));
    if tree != final_tree || dirty != final_dirty {
        fail(SCRIPT, "checkout changed during smoke, refusing to issue a quote");
    }
    if binary != hex(&sha256_file(&run.blaze).unwrap_or_else(|why| fail(SCRIPT, &why))) {
        fail(SCRIPT, "binary changed during smoke, refusing to issue a quote");
    }
    let verdict = match failures.as_slice() {
        [] => Verdict::Ok,
        [only] => Verdict::Failed(only.clone()),
        [first, rest @ ..] => Verdict::Failed(format!("{first} (and {} more)", rest.len())),
    };
    drop(failures);
    let ok = verdict == Verdict::Ok;
    let quote = Quote {
        tree,
        dirty,
        binary,
        platform: format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
        cores,
        lines,
        verdict,
    };
    let text = quote.to_string();
    print!("{text}");
    let at = work.join("quote.txt");
    if let Err(e) = atomic::write(&at, text.as_bytes()) {
        fail(SCRIPT, &format!("{} could not be written: {e}", at.display()));
    }
    eprintln!("{SCRIPT}: the quote is in {} (land's `smoke`); the logs are in {}", at.display(), work.join("logs").display());
    exit(if ok { 0 } else { 1 })
}

fn main() {
    let mut args = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))));
    match (args.next(), args.next()) {
        (Some(one), None) => match input::parse::<Asked>(&one, SCRIPT) {
            Asked::Run(run) => smoke(&run),
            Asked::Verify(asked) => match verify(&asked.quote, &asked.tree) {
                Ok(()) => {
                    println!("ok");
                    exit(0)
                }
                Err(why) => {
                    println!("{why}");
                    exit(1)
                }
            },
        },
        (None, None) | (None, Some(_)) | (Some(_), Some(_)) => {
            eprintln!("usage: {SCRIPT} '<json>'\n\n{DOC}");
            exit(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Asked, COMMENT_LINE, HEADER, JIT_EXPECTED, JIT_SOURCE, Line, Probe, Quote,
        STEPS, Step, StepLines, Verdict, Word,
        archive_step_traces, expected, jit_manifest, one_test_passed, parse_quote, seed_pinned_toolchain_shelf,
        source, tenths, tenths_text, verify,
    };
    use blaze_own::{DropWith, LinearGuard};
    use blaze_script::input::{self, InputError};
    use blaze_toolchain::ToolchainView;
    use std::time::Duration;

    #[track_caller]
    fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }

    const TREE: &str = "4b825dc642cb6eb9a060e54bf8d69288fbee4904";
    const BINARY: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

    fn asked(text: &str) -> Result<Asked, InputError> {
        input::read(text).and_then(|value| input::of::<Asked>(&value, ""))
    }

    fn quote(words: [Word; 6], verdict: Verdict) -> Quote {
        let mut lines = StepLines::new();
        for (step, (word, tenths)) in STEPS.into_iter().zip(words.into_iter().zip([312, 4, 11, 3, 9, 1])) {
            let line = Line { project: "hello".to_owned(), step, word, tenths: (word != Word::Skipped).then_some(tenths) };
            assert!(lines.push(line).is_ok());
        }
        Quote {
            tree: TREE.to_owned(), dirty: None, binary: BINARY.to_owned(),
            platform: "linux-aarch64".to_owned(), cores: 128, lines, verdict,
        }
    }

    fn all_ok() -> Quote {
        quote([Word::Ok; 6], Verdict::Ok)
    }

    #[test]
    fn the_input_is_typed() {
        let Ok(Asked::Run(run)) = asked(r#"{"blaze": "/b/blaze", "work": "/w"}"#) else { panic!("a run's input is refused") };
        assert_eq!((run.projects.as_slice(), run.tree.as_str()), (["hello".to_owned()].as_slice(), "."));
        assert!(run.jit_regress);
        let disabled = asked(r#"{"blaze":"/b/blaze","work":"/w","jit_regress":false}"#);
        assert!(matches!(disabled, Ok(Asked::Run(run)) if !run.jit_regress));
        assert!(matches!(asked(&format!(r#"{{"verify": {{"quote": "q", "tree": "{TREE}"}}}}"#)), Ok(Asked::Verify(_))));
        for refused in [
            r#"{"blaze":"/b/blaze","work":"/w","jit_regress":"false"}"#,
            r#"{"verify":{"quote":"q","tree":"4b825dc642cb6eb9a060e54bf8d69288fbee4904"},"jit_regress":true}"#,
            r#"{"blaze": "/b/blaze", "work": "/w", "timeout": 5}"#,
            r#"{"blaze": "/b/blaze"}"#,
            r#"{"blaze": "/b/blaze", "work": "/w", "projects": ["seven"]}"#,
            r#"{"blaze": "/b/blaze", "work": "/w", "projects": ["hello", "hello"]}"#,
            r#"{"blaze": "/b/blaze", "work": "/w", "projects": []}"#,
            r#"{"verify": {"quote": "q", "tree": "main"}}"#,
            r#"{"verify": {"quote": "q", "tree": "4b825dc642cb6eb9a060e54bf8d69288fbee4904", "admin": true}}"#,
            r#"{"verify": {"quote": "q", "tree": "4b825dc642cb6eb9a060e54bf8d69288fbee4904"}, "blaze": "/b/blaze"}"#,
        ] {
            assert!(asked(refused).is_err(), "accepted: {refused}");
        }
    }

    #[test]
    fn probes_only_affect_the_v2_verdict() {
        let mut quote = all_ok();
        let text = quote.to_string();
        assert!(!text.contains("jit-regress"));
        assert!(text.lines().skip(4).take(6).all(|row| row.split_whitespace().count() == 4));
        assert!(parse_quote(&text.replace("verdict ok", "jit-regress ok 0.9s\nverdict ok")).is_err());
        for name in ["hello-rs", "jit-regress"] {
            quote.verdict = Verdict::Failed(format!("{name}: exited 1"));
            assert_eq!(parse_quote(&quote.to_string()), Ok(quote.clone()));
            assert!(verify(&quote.to_string(), TREE).is_err());
        }
    }

    #[test]
    fn standalone_requires_exit_zero_and_the_exact_line() -> Result<(), String> {
        use std::os::unix::process::ExitStatusExt as _;
        use std::process::ExitStatus;

        let work = must_ok(blaze_script::TempDir::new("smoke-standalone-"), "temp dir");
        let (dir, source) = Probe::Standalone.prepare(work.path(), work.path())?;
        assert_eq!(dir, work.path().join("standalone"));
        assert_eq!(source, Some(dir.join("hello.rs")));
        assert_eq!(must_ok(std::fs::read_to_string(dir.join("hello.rs")), "read source"),
            "fn main() { println!(\"hello.rs: ok\"); }\n");
        let log = work.path().join(Probe::Standalone.name());
        assert_eq!(log, work.path().join("hello-rs"));
        must_ok(std::fs::write(log.with_extension("out"), "hello.rs: ok\n"), "write log");
        Probe::Standalone.check(ExitStatus::from_raw(0), &log)?;
        assert!(Probe::Standalone.check(ExitStatus::from_raw(256), &log).is_err());
        must_ok(std::fs::write(log.with_extension("out"), "hello.rs: ok \n"), "write log");
        assert!(Probe::Standalone.check(ExitStatus::from_raw(0), &log).is_err());
        Ok(())
    }

    #[test]
    fn jit_fixture_uses_the_checkout_and_exercises_all_four_regressions() {
        let manifest = must_ok(jit_manifest(std::path::Path::new("/a\"b\\c\n")), "manifest");
        assert!(blaze_script::toml::with_read(&manifest, |_| ()).is_ok());
        assert!(manifest.contains("edition = \"blaze-2026.11\""));
        assert!(manifest.contains("[workspace]"));
        assert!(manifest.contains(r#"bstd = { package = "blaze-std", path = "/a\"b\\c\n/crates/blaze-std""#));
        for probe in [
            "0x8000_0001u32", "f64::from(hi_u32).to_bits() == 2_147_483_649.0_f64.to_bits()",
            "#![feature(portable_simd)]", "use core::simd::{Simd, num::SimdInt as _};",
            "Simd::<i32, 4>::from_array([-7, -3, 0, 5])", "signed.cast::<f64>().to_array()",
            "let [a, b, c, d] = lanes;", "a.to_bits() == (-7.0_f64).to_bits()",
            "b.to_bits() == (-3.0_f64).to_bits()", "c.to_bits() == 0.0_f64.to_bits()",
            "d.to_bits() == 5.0_f64.to_bits()", "\nfn double_nonzero(",
            "n.checked_add(n).ok_or(\"overflow\")",
            "const CTFE_VAL: u32", "double_nonzero(19)?", "double_nonzero(2)?", "CTFE_VAL != 42",
            "size_of::<bstd::cap::Soa<(u32, f64)>>() == 16",
            "size_of::<Option<bstd::cap::Soa<(u32, f64)>>>() == 16",
            JIT_EXPECTED,
        ] {
            assert!(JIT_SOURCE.contains(probe), "missing {probe}");
        }
    }

    #[test]
    fn the_quote_is_formatted_one_fact_a_line() {
        let want = "blaze-smoke 2\n\
                    tree 4b825dc642cb6eb9a060e54bf8d69288fbee4904\n\
                    binary e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\n\
                    host linux-aarch64 128\n\
                    hello cold      ok      31.2s\n\
                    hello no-op     ok      0.4s\n\
                    hello body-edit ok      1.1s\n\
                    hello comment   ok      0.3s\n\
                    hello check     ok      0.9s\n\
                    hello test      ok      0.1s\n\
                    verdict ok\n";
        assert_eq!(all_ok().to_string(), want);
    }

    #[test]
    fn a_quote_parses_back_to_itself() {
        let failed = quote(
            [Word::TimedOut, Word::Skipped, Word::Skipped, Word::Skipped, Word::Ok, Word::Failed],
            Verdict::Failed("hello cold: timed out after 180.0s (and 1 more)".to_owned()),
        );
        let mut dirty = all_ok();
        dirty.dirty = Some(BINARY.to_owned());
        for quote in [all_ok(), failed, dirty] {
            assert_eq!(parse_quote(&quote.to_string()), Ok(quote.clone()));
            // As a pull request's body holds it: text around it, in a fence.
            let body = format!("Merge x: y\n\n- a commit\n\n```\n{quote}```\n");
            assert_eq!(parse_quote(&body), Ok(quote));
        }
    }

    #[test]
    fn quote_accepts_every_project_once() {
        let mut quote = all_ok();
        for mut line in all_ok().lines {
            line.project = "six".to_owned();
            assert!(quote.lines.push(line).is_ok());
        }
        let both = quote.to_string();
        assert_eq!(parse_quote(&both), Ok(quote));
        let duplicate = both.replace("six ", "hello ");
        assert_eq!(parse_quote(&duplicate), Err("the quote lists project hello twice".to_owned()));
    }

    #[test]
    fn a_malformed_quote_is_refused() {
        let text = all_ok().to_string();
        let twice = format!("{text}{text}");
        let ok_over_a_failure = text.replace("hello check     ok      0.9s", "hello check     FAILED  0.9s");
        let missing_step = text.replace("hello test      ok      0.1s\n", "");
        assert!(parse_quote(&text.replace("hello test", "hello stop")).is_err());
        assert!(parse_quote(&text.replace(HEADER, "blaze-smoke 1")).is_err());
        let no_verdict = text.replace("verdict ok\n", "");
        for bad in ["no quote here", twice.as_str(), ok_over_a_failure.as_str(), missing_step.as_str(), no_verdict.as_str()] {
            assert!(parse_quote(bad).is_err(), "parsed: {bad}");
        }
    }

    #[test]
    fn verify_holds_the_quote_to_the_tree() {
        assert_eq!(verify(&all_ok().to_string(), TREE), Ok(()));
        let other = "1111111111111111111111111111111111111111";
        assert!(verify(&all_ok().to_string(), other).is_err_and(|why| why.contains(other)));
        let mut dirty = all_ok();
        dirty.dirty = Some(BINARY.to_owned());
        assert!(verify(&dirty.to_string(), TREE).is_err());
        let failed = quote(
            [Word::Ok, Word::Failed, Word::Skipped, Word::Skipped, Word::Ok, Word::Ok],
            Verdict::Failed("hello no-op: exited 101".to_owned()),
        );
        assert!(verify(&failed.to_string(), TREE).is_err_and(|why| why.contains("exited 101")));
    }

    #[test]
    fn the_test_step_requires_an_executed_passing_test() {
        assert!(Step::Test.blocked_by(Step::Cold));
        assert!(Step::Test.blocked_by(Step::NoOp));
        assert!(!Step::Test.blocked_by(Step::BodyEdit));
        assert!(!Step::Test.blocked_by(Step::Comment));
        assert!(!Step::Check.blocked_by(Step::Cold));
        let summary = "test result: ok. ran 1: 1 passed, 0 failed; 0 reused from kept results; 0 ignored";
        assert!(one_test_passed(summary));
        assert!(!one_test_passed(&summary.replace("ran 1: 1 passed", "ran 0: 0 passed")));
        assert!(!one_test_passed(&summary.replace("0 reused", "1 reused")));
        assert!(!one_test_passed(&summary.replace("ok.", "FAILED.")));
    }

    #[test]
    fn each_step_expects_its_line() {
        assert_eq!(expected("hello", Step::Cold.source_state().0), "hello: 55");
        assert_eq!(expected("hello", Step::BodyEdit.source_state().0), "hello: 56");
        assert_eq!(expected("six", Step::Comment.source_state().0), "six: 56 8");
        assert!(source("hello", 1, true).starts_with(COMMENT_LINE) && source("hello", 1, true).contains("+ 1\n"));
        assert_eq!(tenths(Duration::from_millis(31_249)), 312);
        assert_eq!(tenths_text(Duration::from_secs(180)), "180.0");
    }

    #[test]
    fn step_traces_are_archived_before_later_steps_overwrite_them() {
        let tmp = must_ok(blaze_script::TempDir::new("smoke-traces-"), "temp dir");
        let project = tmp.path().join("hello");
        let logs = tmp.path().join("logs");
        let blaze_dir = project.join(blaze_paths::checkout::STATE);
        must_ok(std::fs::create_dir_all(&blaze_dir), "create .blaze dir");
        must_ok(std::fs::create_dir_all(&logs), "create logs dir");

        let profile = project.join(blaze_paths::checkout::PROFILE);
        let start = project.join(blaze_paths::checkout::START);
        must_ok(std::fs::write(&profile, "cold profile\n"), "write cold profile");
        must_ok(std::fs::write(&start, "cold start\n"), "write cold start");
        assert_eq!(archive_step_traces(&project, &logs.join("hello-cold")), Ok(()));

        // A later step overwrites `.blaze/profile.txt` and has no `.blaze/start.txt`.
        must_ok(std::fs::write(&profile, "no-op profile\n"), "write no-op profile");
        must_ok(std::fs::remove_file(&start), "remove start");
        assert_eq!(archive_step_traces(&project, &logs.join("hello-no-op")), Ok(()));

        assert_eq!(must_ok(std::fs::read_to_string(logs.join("hello-cold.profile.txt")), "read cold profile"), "cold profile\n");
        assert_eq!(must_ok(std::fs::read_to_string(logs.join("hello-cold.start.txt")), "read cold start"), "cold start\n");
        assert_eq!(must_ok(std::fs::read_to_string(logs.join("hello-no-op.profile.txt")), "read no-op profile"), "no-op profile\n");
        assert!(!logs.join("hello-no-op.start.txt").exists());

        // A step that produced neither file is not an error.
        let empty = tmp.path().join("empty");
        assert_eq!(archive_step_traces(&empty, &logs.join("hello-check")), Ok(()));
        assert!(!logs.join("hello-check.profile.txt").exists());
        assert!(!logs.join("hello-check.start.txt").exists());
    }

    // One raw file in the BLZFPK05 layout from blaze-pack/src/pack.rs.
    fn toolchain_tree_pack(path: &str, source: &[u8]) -> Vec<u8> {
        let path_len = must_ok(u16::try_from(path.len()), "fixture path length");
        let len = must_ok(u64::try_from(source.len()), "fixture source length");
        let file = blaze_blake3::hash(source);
        let listing = format!("blaze tree 3\nfile {} {len} {path}\n", blaze_hex::Hex(&file));
        let tree = blaze_blake3::hash(listing.as_bytes());

        let mut pack = b"BLZFPK05".to_vec();
        pack.extend_from_slice(&[3, 0, 0, 0]); // Tree and reserved bytes
        pack.extend_from_slice(&1u32.to_le_bytes());
        pack.extend_from_slice(&u64::from(path_len).to_le_bytes());
        pack.extend_from_slice(&len.to_le_bytes());
        pack.extend_from_slice(&tree); // A toolchain tree is its own source.
        pack.extend_from_slice(&tree);
        pack.extend_from_slice(source);
        pack.extend_from_slice(path.as_bytes());

        pack.extend_from_slice(&0u32.to_le_bytes()); // Path offset
        pack.extend_from_slice(&path_len.to_le_bytes());
        pack.extend_from_slice(&[0, 0]); // File, raw
        pack.extend_from_slice(&0u64.to_le_bytes()); // Data offset
        pack.extend_from_slice(&len.to_le_bytes()); // Stored length
        pack.extend_from_slice(&len.to_le_bytes()); // Raw length
        pack.extend_from_slice(&file);
        let footer = blaze_blake3::hash(&pack);
        pack.extend_from_slice(&footer);
        pack
    }

    #[test]
    fn seed_pinned_toolchain_shelf_copies_only_manifest_and_referenced_packs() {
        let tmp = must_ok(blaze_script::TempDir::new("smoke-seed-tc-"), "temp dir");
        let root = tmp.path().join("repo");
        let src_tc = tmp.path().join("ambient-tc");
        let dst_tc = tmp.path().join("fresh-home/toolchain");
        must_ok(std::fs::create_dir_all(root.join("crates/blaze-toolchain")), "pinned dir");
        must_ok(std::fs::create_dir_all(&src_tc), "src tc dir");

        let alloc = blaze_own::testing::heap().alloc();
        let root_file = "src/lib.rs";
        let pack = toolchain_tree_pack(root_file, b"pub fn f() {}");
        let pack_digest = must_ok(blaze_toolchain::shelf::pack_digest(&pack).ok_or("invalid footer"), "pack digest");
        let pack_hex = blaze_hex::Hex(&pack_digest).to_string();
        let entry = blaze_toolchain::record::CrateIn {
            name: "core",
            version: "0.0.0",
            edition: "2024",
            lib: "core",
            root: root_file,
            dir: "",
            role: blaze_toolchain::Role::Core,
            pack_kind: 3,
            pack_len: must_ok(u64::try_from(pack.len()), "pack length"),
            pack: pack_digest,
        };
        let manifest = must_ok(blaze_toolchain::record::write(&[entry], &[], alloc), "write manifest");
        let manifest = LinearGuard::new(manifest, move |bytes| bytes.drop_with(alloc));
        let id = ToolchainView::id_of_bytes(&manifest);
        let id_hex = id.hex().as_str().to_owned();

        must_ok(std::fs::write(root.join("crates/blaze-toolchain/PINNED"), format!("{id_hex}\n")), "write PINNED");
        must_ok(std::fs::write(src_tc.join(&id_hex), &manifest[..]), "write manifest");
        must_ok(std::fs::write(src_tc.join("unrelated-stale-pack"), b"stale"), "write stale");

        // Missing referenced pack -> returns Ok(false) and leaves dst untouched.
        assert_eq!(seed_pinned_toolchain_shelf(&root, &src_tc, &dst_tc), Ok(false));
        assert!(!dst_tc.exists());

        // Same size and name as the expected pack, with a damaged footer.
        let mut corrupt = pack.as_slice().to_vec();
        *must_ok(corrupt.last_mut().ok_or("empty pack"), "pack footer") ^= 1;
        must_ok(std::fs::write(src_tc.join(&pack_hex), &corrupt), "write corrupt pack");
        let corrupt_dst = tmp.path().join("corrupt-pack");
        assert!(seed_pinned_toolchain_shelf(&root, &src_tc, &corrupt_dst)
            .is_err_and(|why| why.contains("invalid pinned toolchain pack") && why.contains(&pack_hex)));
        assert!(!corrupt_dst.exists());

        // Present referenced pack -> seeds ONLY manifest + referenced pack, never unrelated files.
        must_ok(std::fs::write(src_tc.join(&pack_hex), pack.as_slice()), "write pack");
        assert_eq!(seed_pinned_toolchain_shelf(&root, &src_tc, &dst_tc), Ok(true));
        assert!(seed_pinned_toolchain_shelf(&root, &src_tc, &dst_tc).is_err());
        #[cfg(unix)]
        for name in [&id_hex, &pack_hex] {
            use std::os::unix::fs::PermissionsExt;
            let meta = must_ok(std::fs::metadata(dst_tc.join(name)), "private shelf metadata");
            assert_eq!(meta.permissions().mode() & 0o777, 0o600);
        }

        // In-place changes to either ambient file must not affect the private shelf.
        must_ok(std::fs::write(src_tc.join(&pack_hex), &corrupt), "damage fixture pack");
        must_ok(std::fs::write(src_tc.join(&id_hex), b"bad"), "damage fixture manifest");
        assert_eq!(must_ok(std::fs::read(dst_tc.join(&id_hex)), "read dst manifest"), &manifest[..]);
        assert_eq!(must_ok(std::fs::read(dst_tc.join(&pack_hex)), "read dst pack"), pack.as_slice());
        assert!(!dst_tc.join("unrelated-stale-pack").exists());

        let bad_manifest_dst = tmp.path().join("corrupt-manifest");
        assert!(seed_pinned_toolchain_shelf(&root, &src_tc, &bad_manifest_dst)
            .is_err_and(|why| why.contains("invalid pinned toolchain manifest")));
        assert!(!bad_manifest_dst.exists());
    }
}
