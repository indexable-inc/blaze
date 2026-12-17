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
//! Each project is built in a copy of its fixture (harness/versus/<name>: the manifest and
//! lock files; the source is written here) under a fresh `BLAZE_HOME`, and each step is one
//! child process run with an environment built from nothing, under a deadline at which its
//! whole process group is killed (`blaze_script::child`): a hang ends as `TIMEOUT`, never as a
//! hang of this script. A step that fails is reported with what makes it debuggable without a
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

Per project, in a fresh BLAZE_HOME, each step one child under a deadline (cold 180 s, the rest
60 s; the whole process group is killed at it), with only HOME, PATH, TERM=dumb, LANG=C.UTF-8
and BLAZE_HOME set:

    cold       `blaze run`: exit 0 and the program's line
    no-op      `blaze run` again, nothing changed: the same line
    body-edit  the printed number changed, `blaze run`: the new line
    comment    a comment line added at the top, `blaze run`: the line of the body edit
    check      `blaze check`: exit 0 and the line "0 errors: blaze check"
    test       `blaze test`: exit 0 and a summary reporting one test ran and passed

The four `run` steps are a chain: after one fails, the rest of the chain is skipped (each is an
edit from the state the one before leaves). `check` and `test` always run. Exit 0 only for
`verdict ok`.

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
    verdict ok                     (or: verdict FAILED hello cold: timed out after 180.0s)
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
    child::{self, Ended},
    exit, fail,
    input::{self, Fields, Input, InputError},
    read_text_lossy, run_within,
};
use blaze_sha256::Sha256;
#[cfg(test)]
use blaze_toolchain::ToolchainView;

#[path = "shared/pinned_toolchain.rs"]
mod pinned_toolchain;
use pinned_toolchain::seed_pinned_toolchain_shelf;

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

/// The cold `blaze run`'s deadline: it builds std and the program from nothing. On the
/// 128-core build VM a cold hello-world took 28 to 43 s on the last working builds
/// (2026-11-13); 180 s is a ceiling for "something is wrong", not a performance bar.
const COLD: Duration = Duration::from_secs(180);
/// The ceiling for each subsequent run, check or test of the fixture.
const WARM: Duration = Duration::from_secs(60);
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

    fn limit(self) -> Duration {
        if self == Step::Cold { COLD } else { WARM }
    }

    /// Whether the step is one of the chain of `blaze run`s, each an edit from the last.
    fn in_chain(self) -> bool {
        matches!(self, Step::Cold | Step::NoOp | Step::BodyEdit | Step::Comment)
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

#[derive(Clone, PartialEq, Eq, Debug)]
enum Verdict {
    Ok,
    /// The first failure, `<project> <step>: <why>`, on one line.
    Failed(String),
}

const MAX_STEPS: usize = PROJECTS.len() * STEPS.len();
type StepLines = FixedVec<Line, MAX_STEPS>;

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
            write!(out, "{:<5} {:<9} {:<7} ", line.project, line.step.word(), line.word.word())?;
            match line.tenths {
                Some(tenths) => writeln!(out, "{}.{}s", tenths / 10, tenths % 10)?,
                None => writeln!(out, "-")?,
            }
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
    let all_ok = steps.iter().all(|line| line.word == Word::Ok);
    match (&verdict, all_ok) {
        (Verdict::Ok, false) => return Err("the quote says `verdict ok` over a step that is not ok".to_owned()),
        (Verdict::Failed(_), true) => return Err("the quote says `verdict FAILED` with every step ok".to_owned()),
        (Verdict::Ok, true) | (Verdict::Failed(_), false) => {}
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
    let tenths = match time {
        "-" => None,
        _ => {
            let parsed = time.strip_suffix('s').and_then(|it| it.split_once('.')).and_then(|(whole, tenth)| {
                let tenth = (tenth.len() == 1).then(|| tenth.parse::<u64>().ok()).flatten()?;
                whole.parse::<u64>().ok()?.checked_mul(10)?.checked_add(tenth)
            });
            Some(parsed.ok_or_else(|| format!("the quote's line `{line}` has a time that is not `<seconds>.<tenth>s` or `-`"))?)
        }
    };
    if (word == Word::Skipped) != tenths.is_none() && word != Word::Failed {
        return Err(format!("the quote's line `{line}`: a skipped step has no time, and an ok or timed-out one has one"));
    }
    Ok(Line { project: project.to_owned(), step, word, tenths })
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
const RUN_FIELDS: [&str; 4] = ["blaze", "work", "projects", "tree"];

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
    const FIELDS: &'static [&'static str] = &["blaze", "work", "projects", "tree", "verify"];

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
        Ok(Asked::Run(Run { blaze: f.str("blaze", None)?, work: f.str("work", None)?, projects, tree: f.str("tree", Some("."))? }))
    }
}

/// How one step ended.
enum Outcome {
    Ok,
    Failed(String),
    TimedOut(Duration),
    Skipped,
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
    match project {
        "six" => format!("six: {} 8", 55 + body),
        _ => format!("hello: {}", 55 + body),
    }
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

/// Seeds `dst_toolchain` with ONLY the checkout's `PINNED` toolchain manifest and its verified
/// referenced packs from `src_toolchain` (hardlinking on the same filesystem, falling back to
/// copying across devices so `openat2(RESOLVE_NO_SYMLINKS)` in `HomeShelf` works cleanly).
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
    match src_manifest.symlink_metadata() {
        Ok(meta) if meta.is_file() => {}
        Ok(_) => return Err(format!("{}: expected a regular manifest", src_manifest.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", src_manifest.display())),
    }
    let manifest_bytes = match std::fs::read(&src_manifest) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", src_manifest.display())),
    };
    let view = ToolchainView::open(&manifest_bytes, expected_id)
        .map_err(|e| format!("{}: invalid pinned toolchain manifest: {e:?}", src_manifest.display()))?;
    let mut pack_names = std::collections::BTreeSet::new();
    for krate in view.crates() {
        pack_names.insert(blaze_hex::Hex(&krate.pack).to_string());
    }
    for name in &pack_names {
        let pack = src_toolchain.join(name);
        match pack.symlink_metadata() {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Err(format!("{}: expected a regular pack", pack.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(e) => return Err(format!("{}: {e}", pack.display())),
        }
    }
    std::fs::create_dir_all(dst_toolchain).map_err(|e| format!("{}: {e}", dst_toolchain.display()))?;
    let link_or_copy = |name: &str| -> Result<(), String> {
        let src = src_toolchain.join(name);
        let dst = dst_toolchain.join(name);
        match std::fs::hard_link(&src, &dst) {
            Ok(()) => Ok(()),
            Err(link) => {
                let copy = || -> std::io::Result<u64> {
                    let mut source = File::open(&src)?;
                    let mut target = std::fs::OpenOptions::new().create_new(true).write(true).open(&dst)?;
                    std::io::copy(&mut source, &mut target)
                };
                copy().map(|_| ()).map_err(|e| format!("linking {} to {}: {link}; copying: {e}", src.display(), dst.display()))
            }
        }
    };
    for pack in &pack_names {
        link_or_copy(pack)?;
    }
    // Install the manifest last, matching `ensure.rs`'s atomic ordering invariant.
    link_or_copy(pin_hex)?;
    Ok(true)
}

impl Smoke {
    /// A child's whole environment: nothing inherited but HOME (the toolchain blaze fetched is
    /// the machine's) and PATH (the C driver).
    fn env<'a>(&'a self, home: &'a Path) -> [(&'static str, &'a OsStr); 5] {
        [
            ("HOME", self.home_dir.as_os_str()),
            ("PATH", self.path.as_os_str()),
            ("TERM", OsStr::new("dumb")),
            ("LANG", OsStr::new("C.UTF-8")),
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

    /// One step: its child under its deadline, and how it ended against what it must print.
    fn step(&self, project: &str, step: Step, dir: &Path, home: &Path) -> (Outcome, Option<Duration>) {
        let command = match step {
            Step::Check => "check",
            Step::Test => "test",
            Step::Cold | Step::NoOp | Step::BodyEdit | Step::Comment => "run",
        };
        let argv = [self.blaze.display().to_string(), command.to_owned()];
        let log = self.log(project, step.word());
        let ran = match child::run_logged(&argv, dir, &self.env(home), &log, step.limit()) {
            Ok(ended) => ended,
            Err(why) => return (Outcome::Failed(why), None),
        };
        if let Err(why) = archive_step_traces(dir, &log) {
            eprintln!("{SCRIPT}: {project} {}: {why}", step.word());
        }
        let measured = match ran {
            Ended::TimedOut { after } => return (Outcome::TimedOut(after), Some(after)),
            Ended::Exited(measured) => measured,
        };
        let wall = Duration::from_nanos(measured.wall_ns);
        let outcome = match step {
            Step::Check => match measured.status {
                CHECK_STATUS => Outcome::Ok,
                status => Outcome::Failed(format!("exited {status}, expected {CHECK_STATUS}")),
            },
            Step::Cold | Step::NoOp | Step::BodyEdit | Step::Comment | Step::Test => match measured.status {
                0 => Outcome::Ok,
                -1 => Outcome::Failed("was ended by a signal".to_owned()),
                status => Outcome::Failed(format!("exited {status}")),
            },
        };
        if !matches!(outcome, Outcome::Ok) {
            return (outcome, Some(wall));
        }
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
        let out = log.with_extension("out");
        let outcome = match read_text_lossy(&out) {
            Err(e) => Outcome::Failed(format!("its output {}: {e}", out.display())),
            Ok(text) if text.lines().any(|it| it.trim_end() == line) => Outcome::Ok,
            Ok(text) => Outcome::Failed(format!(
                "exited 0 and printed no line `{line}` (its last line: `{}`)",
                text.lines().last().unwrap_or("").trim_end()
            )),
        };
        (outcome, Some(wall))
    }

    /// What makes a failed step debuggable without a rerun, on standard error: the tails of
    /// its output, of the daemon's log, and of the command's profile (`.blaze/profile.txt`).
    fn diagnose(&self, project: &str, step: Step, dir: &Path, home: &Path) {
        let log = self.log(project, step.word());
        for ext in ["err", "out"] {
            let path = log.with_extension(ext);
            eprintln!("{SCRIPT}: {project} {}: the last {TAIL} lines of {}:", step.word(), path.display());
            print_tail(&path);
        }
        let serve = home.join("serve.log");
        if serve.is_file() {
            eprintln!("{SCRIPT}: {project} {}: the last {TAIL} lines of {}:", step.word(), serve.display());
            print_tail(&serve);
        }
        let profile = dir.join(blaze_paths::checkout::PROFILE);
        eprintln!("{SCRIPT}: {project} {}: the last {TAIL} lines of {}:", step.word(), profile.display());
        print_tail(&profile);
    }

    /// The six steps of `project`, each one's line pushed to `lines` and each failure's
    /// one-line reason to `failures`. A failure of this script's own setup ends it.
    fn project(&self, project: &str, lines: &mut StepLines, failures: &mut FixedVec<String, MAX_STEPS>) {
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
        for step in STEPS {
            let (outcome, wall) = match broken {
                Some(by) if step.in_chain() => {
                    eprintln!(
                        "{SCRIPT}: {project} {} skipped: {} did not pass, and this step is an edit from the state it leaves",
                        step.word(),
                        by.word()
                    );
                    (Outcome::Skipped, None)
                }
                None | Some(_) => {
                    if matches!(step, Step::BodyEdit | Step::Comment) {
                        let (body, comment) = step.source_state();
                        if let Err(why) = write_source(&dir, project, body, comment) {
                            fail(SCRIPT, &format!("{project} {}: the edit: {why}", step.word()));
                        }
                    }
                    self.step(project, step, &dir, &home)
                }
            };
            let why = match &outcome {
                Outcome::Ok | Outcome::Skipped => None,
                Outcome::Failed(why) => Some(why.clone()),
                Outcome::TimedOut(after) => Some(format!("timed out after {}s", tenths_text(*after))),
            };
            if let Some(why) = why {
                let why = why.replace(['\n', '\r'], " ");
                eprintln!("{SCRIPT}: {project} {} FAILED: {why}", step.word());
                self.diagnose(project, step, &dir, &home);
                failures.push(format!("{project} {}: {why}", step.word()))
                    .unwrap_or_else(|e| fail(SCRIPT, &format!("recording smoke failure {}: {e}", e.value)));
                if step.in_chain() && broken.is_none() {
                    broken = Some(step);
                }
            }
            let word = match outcome {
                Outcome::Ok => Word::Ok,
                Outcome::Failed(_) => Word::Failed,
                Outcome::TimedOut(_) => Word::TimedOut,
                Outcome::Skipped => Word::Skipped,
            };
            lines.push(Line { project: project.to_owned(), step, word, tenths: wall.map(tenths) })
                .unwrap_or_else(|e| fail(SCRIPT, &format!("too many smoke steps: {e}")));
        }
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
    for project in &it.projects {
        run.project(project, &mut lines, &mut failures);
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
        Asked, COMMENT_LINE, HEADER, Line, Quote, STEPS, Step, StepLines, Verdict, Word,
        archive_step_traces, expected, one_test_passed, parse_quote, seed_pinned_toolchain_shelf,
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
        Quote { tree: TREE.to_owned(), dirty: None, binary: BINARY.to_owned(), platform: "linux-aarch64".to_owned(), cores: 128, lines, verdict }
    }

    fn all_ok() -> Quote {
        quote([Word::Ok; 6], Verdict::Ok)
    }

    #[test]
    fn the_input_is_typed() {
        let Ok(Asked::Run(run)) = asked(r#"{"blaze": "/b/blaze", "work": "/w"}"#) else { panic!("a run's input is refused") };
        assert_eq!((run.projects.as_slice(), run.tree.as_str()), (["hello".to_owned()].as_slice(), "."));
        assert!(matches!(asked(&format!(r#"{{"verify": {{"quote": "q", "tree": "{TREE}"}}}}"#)), Ok(Asked::Verify(_))));
        for refused in [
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
        let extra = both.replace("verdict ok", "hello cold ok 1.0s\nverdict ok");
        assert!(parse_quote(&extra).is_err());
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

    #[test]
    fn seed_pinned_toolchain_shelf_copies_only_manifest_and_referenced_packs() {
        let tmp = must_ok(blaze_script::TempDir::new("smoke-seed-tc-"), "temp dir");
        let root = tmp.path().join("repo");
        let src_tc = tmp.path().join("ambient-tc");
        let dst_tc = tmp.path().join("fresh-home/toolchain");
        must_ok(std::fs::create_dir_all(root.join("crates/blaze-toolchain")), "pinned dir");
        must_ok(std::fs::create_dir_all(&src_tc), "src tc dir");

        let pack_digest = [0x42u8; 32];
        let pack_hex = blaze_hex::Hex(&pack_digest).to_string();
        let entry = blaze_toolchain::record::CrateIn {
            name: "core",
            version: "0.0.0",
            edition: "2024",
            lib: "core",
            root: "src/lib.rs",
            dir: "",
            role: blaze_toolchain::Role::Core,
            pack_kind: 3,
            pack_len: 4,
            pack: pack_digest,
        };
        let alloc = blaze_own::testing::heap().alloc();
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

        // Present referenced pack -> seeds ONLY manifest + referenced pack, never unrelated files.
        must_ok(std::fs::write(src_tc.join(&pack_hex), b"pack"), "write pack");
        assert_eq!(seed_pinned_toolchain_shelf(&root, &src_tc, &dst_tc), Ok(true));
        assert_eq!(must_ok(std::fs::read(dst_tc.join(&id_hex)), "read dst manifest"), &manifest[..]);
        assert_eq!(must_ok(std::fs::read(dst_tc.join(&pack_hex)), "read dst pack"), b"pack");
        assert!(!dst_tc.join("unrelated-stale-pack").exists());

        must_ok(std::fs::write(src_tc.join(&id_hex), b"bad"), "damage fixture manifest");
        assert!(seed_pinned_toolchain_shelf(&root, &src_tc, &dst_tc).is_err());
    }
}
