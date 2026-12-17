//! `blaze test`'s own arguments into the plan's settings (docs/plan/design/test.md, "End
//! state", "Filters"; piece 7): a pure function from the argument list to [`TestArgs`] (which
//! gives [`blaze_run::plan::Config`]) or a typed [`TestArgsError`] naming the word.
//!
//! The words are the ones after `--` (`blaze test [dir] -- <these>`), in libtest's spelling, the
//! one the design keeps, plus blaze's own:
//!
//! | word | what |
//! |---|---|
//! | `FILTER` | a test runs when its path (`module::name`) holds this text; one at most |
//! | `--exact` | the filter is the whole path |
//! | `--skip FILTER`, `--skip=FILTER` | a test whose path holds this text is left out; repeatable |
//! | `--ignored` | only the `#[ignore]` tests run |
//! | `--include-ignored` | the `#[ignore]` tests run too |
//! | `--list` | the tests the filters let through are listed, none runs |
//! | `--format json`, `--format pretty` | one JSON object a line, or lines (the default) |
//! | `--test-threads N` | at most N tests at once (the default: the machine's cores) |
//! | `--nocapture`, `--no-capture` | one test at a time, showing its output |
//! | `--show-output` | show output from passing and cached tests |
//! | `--benches` | blaze's: each `#[bench]` runs once as a test |
//! | `--all`, `--run-all`, `--no-cache` | every test let through runs; no kept result is used |
//! | `--affected` | reuse valid passes for unaffected tests (the default) |
//! | `--deadline D` | blaze's: each test's bound from its start: `30`, `30s` or `500ms` (default 60 s) |
//!
//! Every other word that starts with `-` is refused BY NAME, with its text: libtest's
//! `--shuffle`, `-q`, `--format terse`, `--bench`, `--logfile`, `--color` (a
//! flag of blaze's before `--`), `-Z ..` and any other; nothing is ignored (rule 3). A
//! `harness = false` target is given the same words as its own arguments ([`TestArgs::passed`]),
//! which are in its result's key.

use blaze_own::Alloc;
use blaze_run::Nanos;
use blaze_run::plan::{Config, FailFast, Filter, Ignored};
use blaze_run::report::Format;
use blaze_run::zygote::{self, PoolError, ProcessMode};

use crate::guarded::Scratch;

/// A test's bound when `--deadline` is not given (test.md, "One process per test": 60 s).
pub(crate) const DEFAULT_DEADLINE: Nanos = Nanos(60_000_000_000);

/// Target-level filter for `blaze test` before `--` (`--lib`, `--doc`, `--test <name>`, `--bin <name>`).
/// Empty (`!lib && !doc && tests.is_empty() && bins.is_empty()`) selects every test target and
/// library doctest of the chosen package(s); non-empty selects ONLY the union of the named
/// target(s) so unchecked sibling targets in the same package are never checked, walked, or built.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct TestTargetFilter<'w> {
    pub lib: bool,
    pub doc: bool,
    pub tests: &'w [&'w str],
    pub bins: &'w [&'w str],
}

impl<'w> TestTargetFilter<'w> {
    pub(crate) const ALL: TestTargetFilter<'static> = TestTargetFilter { lib: false, doc: false, tests: &[], bins: &[] };

    pub(crate) const fn is_empty(self) -> bool {
        !self.lib && !self.doc && self.tests.is_empty() && self.bins.is_empty()
    }

    /// Whether doctests for selected library crates should run: true by default (when no explicit
    /// target flag narrows the run) or whenever `--doc` is passed. Explicitly passing `--lib`,
    /// `--test <name>`, or `--bin <name>` without `--doc` excludes doctests.
    pub(crate) const fn include_doctests(self) -> bool {
        self.is_empty() || self.doc
    }

    /// Whether ONLY doctests were requested (`--doc` without `--lib`, `--test`, or `--bin`).
    pub(crate) const fn doc_only(self) -> bool {
        self.doc && !self.lib && self.tests.is_empty() && self.bins.is_empty()
    }

    /// Single `--bin <name>` tag preserved for `CheckScope::Test::bin` when only one binary target
    /// is asked (no `--lib`, no `--doc`, no `--test`, one `--bin`); `None` otherwise (where
    /// `bin_roots` carries the exact sorted target root paths).
    pub(crate) const fn single_bin(self) -> Option<&'w str> {
        let [bin] = self.bins else { return None };
        if !self.lib && !self.doc && self.tests.is_empty() { Some(*bin) } else { None }
    }

    /// Whether a Cargo test target `(kind, name)` (`"lib"`, `"bin"`, `"test"`, `"example"`,
    /// `"bench"`) passes this target filter.
    pub(crate) fn matches_target(self, kind: &str, name: &str) -> bool {
        if self.is_empty() {
            return true;
        }
        match kind {
            "lib" => self.lib || self.doc,
            "test" => self.tests.contains(&name),
            "bin" => self.bins.contains(&name),
            _ => false,
        }
    }
}

/// The words the design takes, for the refusal's text.
const TAKEN: &str = "FILTER, --exact, --skip, --ignored, --include-ignored, --list, --format json|pretty, --test-threads, --nocapture, --show-output, --benches, --affected, --all, --run-all, --no-cache, --deadline, --fail-fast, --no-fail-fast";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TestSelectionMode {
    SmartAffected,
    ForceAll,
}

fn selection_mode<'w>(affected: bool, all: bool) -> Result<Option<TestSelectionMode>, TestArgsError<'w>> {
    match (affected, all) {
        (true, true) => Err(TestArgsError::SelectionBoth),
        (true, false) => Ok(Some(TestSelectionMode::SmartAffected)),
        (false, true) => Ok(Some(TestSelectionMode::ForceAll)),
        (false, false) => Ok(None),
    }
}

pub(crate) fn parse_pre_dash_selection(
    args: &bstd::args::Args,
    frame: &bstd::mem::Frame,
) -> Result<Option<TestSelectionMode>, crate::CliError> {
    if !args.each().skip(2).take_while(|word| *word != "--").any(|word| matches!(word, "--affected" | "--all")) {
        return Ok(None);
    }
    let erased = blaze_own::Erased::new(frame);
    let mut argv = with alloc = erased.handle() { Scratch::new() };
    with alloc = erased.handle() {
        argv.try_extend_from_iter(args.each().skip(1).take_while(|word| *word != "--"))
            .map_err(|why| crate::CliError::Text {
                what: match why {
                    blaze_own::AllocFailure::CapacityOverflow { .. } => "the test selection argument count exceeds the address space",
                    blaze_own::AllocFailure::Refused { .. } => "the test selection arguments exceeded the command frame",
                },
            })?;
    }
    let parsed = bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice(),
        erased.handle(),
    )
    .map_err(crate::parse_error_to_cli)?;
    match parsed {
        bstd::cli::ParseOutcome::Matched(words) => selection_mode(words.flag("affected"), words.flag("all"))
            .map_err(|_| crate::CliError::Usage(SELECTION_CONFLICT)),
        bstd::cli::ParseOutcome::Help { .. } | bstd::cli::ParseOutcome::Version { .. } => Ok(None),
    }
}

const SELECTION_CONFLICT: &str = "`blaze test` cannot combine `--affected` with `--all` (also `--run-all` or `--no-cache`)";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum OutputMode {
    Quiet,
    Show,
    NoCapture,
}

/// `blaze test`'s arguments, parsed. Borrows the words (`'w`); the skip list is in `'a`.
pub(crate) struct TestArgs<'w, 'a> {
    pub filter: Filter<'w>,
    pub skip: Scratch<'a, &'w str>,
    pub ignored: Ignored,
    pub benches: bool,
    pub selection_mode: Option<TestSelectionMode>,
    pub list: bool,
    pub format: Format,
    /// `--test-threads`: at most this many at once.
    pub threads: Option<u32>,
    /// `--nocapture`: one at a time, showing output.
    pub nocapture: bool,
    /// `--show-output`: show output from passing and cached tests.
    pub show_output: bool,
    pub deadline: Nanos,
    /// Whether `--deadline` was explicitly given on the command line (overrides `BLAZE_TEST_TIMEOUT`).
    pub deadline_explicit: bool,
    /// `--fail-fast` / `--no-fail-fast`: whether a failure stops starting queued tests.
    pub fail_fast: FailFast,
    /// Explicitly chosen `--fail-fast` / `--no-fail-fast` after `--`, for cross-checking against
    /// pre-`--` CLI flags.
    pub fail_fast_explicit: Option<FailFast>,
    /// Process isolation mode (default: [`ProcessMode::PerTest`]; `BLAZE_TEST_PROCESSES=one` opts out).
    pub process_mode: ProcessMode,
    /// An explicit nonempty process-mode environment value.
    pub explicit_process_mode: bool,
    /// Every word, as given: a `harness = false` target's own arguments, in its key.
    pub passed: &'w [&'w str],
}

impl TestArgs<'_, '_> {
    pub(crate) fn run_all(&self) -> bool {
        self.selection_mode == Some(TestSelectionMode::ForceAll)
    }

    pub(crate) fn apply_selection(&mut self, before_dash: Option<TestSelectionMode>) -> Result<(), crate::CliError> {
        match (before_dash, self.selection_mode) {
            (Some(before), Some(after)) if before != after => Err(crate::CliError::Usage(SELECTION_CONFLICT)),
            (Some(before), _) => {
                self.selection_mode = Some(before);
                Ok(())
            }
            (None, _) => Ok(()),
        }
    }

    pub(crate) fn output_mode(&self) -> OutputMode {
        match (self.nocapture, self.show_output) {
            (true, _) => OutputMode::NoCapture,
            (false, true) => OutputMode::Show,
            (false, false) => OutputMode::Quiet,
        }
    }

    /// The width asked for: `--nocapture` or `BLAZE_TEST_PROCESSES=one` asks for one at a time,
    /// `--test-threads N` for `N`, else nothing (`parse` / `apply_env` refuse conflicting settings).
    pub(crate) fn asked_width(&self) -> Option<u32> {
        if self.nocapture || (self.explicit_process_mode && self.process_mode == ProcessMode::One) {
            Some(1)
        } else {
            self.threads
        }
    }

    /// The plan's settings on a machine of `cores` performance cores. The width is
    /// [`zygote::width`]'s, the one rule the test pool uses too.
    pub(crate) fn config(&self, cores: u32) -> Result<Config<'_>, PoolError> {
        Ok(Config {
            width: zygote::width(cores, self.asked_width())?,
            deadline: self.deadline,
            run_all: self.run_all(),
            ignored: self.ignored,
            benches: self.benches,
            filter: self.filter,
            skip: self.skip.as_slice(),
            fail_fast: self.fail_fast,
        })
    }
}

/// Why `blaze test`'s arguments were refused. Each names the word and the rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TestArgsError<'w> {
    /// A flag the design does not take: refused by name, never ignored (rule 3).
    NotTaken { flag: &'w str },
    /// A flag that takes a value came last.
    MissingValue { flag: &'static str },
    /// A flag's value is not one it takes.
    BadValue { flag: &'static str, value: &'w str, want: &'static str },
    /// An environment variable's value is not one it takes (rule 3: never silently ignored).
    BadEnv { var: &'static str, value: &'w str, want: &'static str },
    /// A flag that takes one value was given twice.
    TwoValues { flag: &'static str },
    /// Two filters: the plan takes one (libtest's "any of them" is not taken).
    TwoFilters { first: &'w str, second: &'w str },
    /// `--exact` with no filter to be exact about.
    ExactWithoutFilter,
    /// `--ignored` and `--include-ignored` together: one says only, the other says too.
    IgnoredBoth,
    /// `--fail-fast` and `--no-fail-fast` together.
    FailFastBoth,
    /// Smart selection and forced execution were both requested.
    SelectionBoth,
    /// `--nocapture` runs one at a time, and `--test-threads` asked for more.
    NocaptureThreads { threads: u32 },
    /// `BLAZE_TEST_PROCESSES=one` caps execution to one process slot, and `--test-threads` asked for more.
    ProcessesOneThreads { threads: u32 },
}

impl core::fmt::Display for TestArgsError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            TestArgsError::NotTaken { flag } => write!(f, "`blaze test` does not take `{flag}`: it takes {TAKEN} (test.md, \"Filters\"; rule 3: no flag is ignored)"),
            TestArgsError::MissingValue { flag } => write!(f, "`blaze test`'s `{flag}` takes a value, and none follows it"),
            TestArgsError::BadValue { flag, value, want } => write!(f, "`blaze test`'s `{flag}` takes {want}, not `{value}`"),
            TestArgsError::BadEnv { var, value, want } => write!(f, "`{var}` takes {want}, not `{value}` (rule 3: no setting is ignored)"),
            TestArgsError::TwoValues { flag } => write!(f, "`blaze test`'s `{flag}` is given twice; it takes one value"),
            TestArgsError::TwoFilters { first, second } => {
                write!(f, "`blaze test` takes one filter, and was given `{first}` and `{second}` (test.md, \"Filters\")")
            }
            TestArgsError::ExactWithoutFilter => f.write_str("`blaze test`'s `--exact` needs a filter to match exactly"),
            TestArgsError::IgnoredBoth => f.write_str("`blaze test` takes `--ignored` (only the ignored tests) or `--include-ignored` (them too), not both"),
            TestArgsError::FailFastBoth => f.write_str("`blaze test` takes `--fail-fast` or `--no-fail-fast`, not both"),
            TestArgsError::SelectionBoth => f.write_str(SELECTION_CONFLICT),
            TestArgsError::NocaptureThreads { threads } => {
                write!(f, "`blaze test`'s `--nocapture` runs one test at a time, and `--test-threads {threads}` asks for more")
            }
            TestArgsError::ProcessesOneThreads { threads } => {
                write!(f, "`BLAZE_TEST_PROCESSES=one` runs one test process at a time, and `--test-threads {threads}` asks for more")
            }
        }
    }
}

impl core::error::Error for TestArgsError<'_> {}

/// A flag's value: `--flag=value` in one word, or `--flag value` in two.
fn value<'w>(rest: &mut impl Iterator<Item = &'w str>, word: &'w str, flag: &'static str) -> Result<Option<&'w str>, TestArgsError<'w>> {
    if word == flag {
        // An option-like filter must use `--skip=...` so it cannot hide another flag.
        return rest.next().filter(|next| !next.starts_with('-')).map(Some).ok_or(TestArgsError::MissingValue { flag });
    }
    Ok(word.strip_prefix(flag).and_then(|suffix| suffix.strip_prefix('=')))
}

/// `30`, `30s` (seconds) or `500ms`: at least one millisecond.
pub(crate) fn parse_deadline(text: &str) -> Option<Nanos> {
    let (digits, unit) = match (text.strip_suffix("ms"), text.strip_suffix('s')) {
        (Some(digits), _) => (digits, 1_000_000u64),
        (None, Some(digits)) => (digits, 1_000_000_000),
        (None, None) => (text, 1_000_000_000),
    };
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let Ok(n) = digits.parse::<u64>() else { return None };
    let nanos = n.checked_mul(unit)?;
    (nanos > 0).then_some(Nanos(nanos))
}

/// Sets a one-value flag once.
fn once<'w, T>(slot: &mut Option<T>, value: T, flag: &'static str) -> Result<(), TestArgsError<'w>> {
    match slot {
        Some(_) => Err(TestArgsError::TwoValues { flag }),
        None => {
            *slot = Some(value);
            Ok(())
        }
    }
}

/// Parses `words` (the words after `--`). See the module's table. The skip list is built in
/// `alloc`; everything else borrows `words`.
pub(crate) fn parse<'w, 'a>(words: &'w [&'w str], alloc: Alloc<'a>) -> Result<TestArgs<'w, 'a>, TestArgsError<'w>> {
    let mut filter: Option<&'w str> = None;
    let mut exact = false;
    let mut skip = with alloc = alloc { Scratch::new() };
    let (mut only_ignored, mut include_ignored) = (false, false);
    let (mut fail_fast, mut no_fail_fast) = (false, false);
    let (mut benches, mut run_all, mut list, mut nocapture) = (false, false, false, false);
    let mut affected = false;
    let mut show_output = false;
    let mut format: Option<Format> = None;
    let mut threads: Option<u32> = None;
    let mut bound: Option<Nanos> = None;
    let mut rest = words.iter().copied();
    while let Some(word) = rest.next() {
        match word {
            "--exact" => exact = true,
            "--ignored" => only_ignored = true,
            "--include-ignored" => include_ignored = true,
            "--fail-fast" => fail_fast = true,
            "--no-fail-fast" => no_fail_fast = true,
            "--list" => list = true,
            "--nocapture" | "--no-capture" => nocapture = true,
            "--show-output" => show_output = true,
            "--benches" => benches = true,
            "--affected" => affected = true,
            "--all" | "--run-all" | "--no-cache" => run_all = true,
            _ if !word.starts_with('-') => match filter {
                Some(first) => return Err(TestArgsError::TwoFilters { first, second: word }),
                None => filter = Some(word),
            },
            _ => {
                if let Some(text) = value(&mut rest, word, "--skip")? {
                    if text.is_empty() {
                        return Err(TestArgsError::MissingValue { flag: "--skip" });
                    }
                    with alloc = alloc {
                        skip.push(text);
                    }
                } else if let Some(text) = value(&mut rest, word, "--format")? {
                    let chosen = match text {
                        "json" => Format::Json,
                        "pretty" => Format::Text,
                        _ => return Err(TestArgsError::BadValue { flag: "--format", value: text, want: "`json` or `pretty`" }),
                    };
                    once(&mut format, chosen, "--format")?;
                } else if let Some(text) = value(&mut rest, word, "--test-threads")? {
                    let n = match text.parse::<u32>() {
                        Ok(n) if n > 0 && text.bytes().all(|b| b.is_ascii_digit()) => n,
                        Ok(_) | Err(_) => return Err(TestArgsError::BadValue { flag: "--test-threads", value: text, want: "a count of at least 1" }),
                    };
                    once(&mut threads, n, "--test-threads")?;
                } else if let Some(text) = value(&mut rest, word, "--deadline")? {
                    let Some(nanos) = parse_deadline(text) else {
                        return Err(TestArgsError::BadValue { flag: "--deadline", value: text, want: "a time of at least 1 ms: `30`, `30s` or `500ms`" });
                    };
                    once(&mut bound, nanos, "--deadline")?;
                } else {
                    return Err(TestArgsError::NotTaken { flag: word });
                }
            }
        }
    }
    let ignored = match (only_ignored, include_ignored) {
        (true, true) => return Err(TestArgsError::IgnoredBoth),
        (true, false) => Ignored::Only,
        (false, true) => Ignored::Include,
        (false, false) => Ignored::Skip,
    };
    let fail_fast_explicit = match (fail_fast, no_fail_fast) {
        (true, true) => return Err(TestArgsError::FailFastBoth),
        (true, false) => Some(FailFast::On),
        (false, true) => Some(FailFast::Off),
        (false, false) => None,
    };
    let filter = match (filter, exact) {
        (None, true) => return Err(TestArgsError::ExactWithoutFilter),
        (None, false) => Filter::All,
        (Some(text), false) => Filter::Substring(text),
        (Some(text), true) => Filter::Exact(text),
    };
    if let (true, Some(n)) = (nocapture, threads.filter(|&n| n > 1)) {
        return Err(TestArgsError::NocaptureThreads { threads: n });
    }
    Ok(TestArgs {
        filter,
        skip,
        ignored,
        benches,
        selection_mode: selection_mode(affected, run_all)?,
        list,
        format: format.unwrap_or(Format::Text),
        threads,
        nocapture,
        show_output,
        deadline: bound.unwrap_or(DEFAULT_DEADLINE),
        deadline_explicit: bound.is_some(),
        fail_fast: fail_fast_explicit.unwrap_or(FailFast::Off),
        fail_fast_explicit,
        process_mode: ProcessMode::PerTest,
        explicit_process_mode: false,
        passed: words,
    })
}

/// Applies command-edge environment variables (`BLAZE_TEST_PROCESSES`, `BLAZE_TEST_TIMEOUT`) and
/// pre-`--` CLI `--fail-fast` / `--no-fail-fast` flags to parsed [`TestArgs`] (Rule 75: read once
/// at the command edge, never ambiently). Refuses invalid env values and conflicting flags by name
/// (Rule 3).
pub(crate) fn apply_env<'w>(
    args: &mut TestArgs<'_, '_>,
    processes_env: Option<&'w str>,
    timeout_env: Option<&'w str>,
    cli_fail_fast: Option<FailFast>,
) -> Result<ProcessMode, TestArgsError<'w>> {
    let mode = match processes_env {
        None => ProcessMode::PerTest,
        Some(raw) => ProcessMode::parse(raw).ok_or(TestArgsError::BadEnv {
            var: "BLAZE_TEST_PROCESSES",
            value: raw,
            want: "`per-test` or `one`",
        })?,
    };
    if mode == ProcessMode::One {
        if let Some(n) = args.threads.filter(|&n| n > 1) {
            return Err(TestArgsError::ProcessesOneThreads { threads: n });
        }
    }
    args.process_mode = mode;
    args.explicit_process_mode = processes_env.map_or(false, |raw| !raw.is_empty());
    if let Some(raw) = timeout_env.filter(|raw| !raw.is_empty()) {
        let nanos = parse_deadline(raw).ok_or(TestArgsError::BadEnv {
            var: "BLAZE_TEST_TIMEOUT",
            value: raw,
            want: "a time of at least 1 ms: `30`, `30s` or `500ms`",
        })?;
        if !args.deadline_explicit {
            args.deadline = nanos;
        }
    }
    match (cli_fail_fast, args.fail_fast_explicit) {
        (Some(a), Some(b)) if a != b => return Err(TestArgsError::FailFastBoth),
        (Some(chosen), _) | (None, Some(chosen)) => args.fail_fast = chosen,
        (None, None) => {}
    }
    Ok(mode)
}

#[cfg(test)]
mod tests {
    use blaze_run::Nanos;
    use blaze_run::plan::{FailFast, Filter, Ignored};
    use blaze_run::report::Format;
    use blaze_run::zygote::ProcessMode;

    use super::{DEFAULT_DEADLINE, OutputMode, TestArgsError, TestSelectionMode, apply_env, parse};

    #[test]
    fn selection_modes_merge_across_passthrough_boundary() {
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut args = parse(&[], alloc).expect("empty");
        args.apply_selection(Some(TestSelectionMode::ForceAll)).expect("pre-dash --all");
        assert!(args.config(1).expect("test config").run_all);

        let mut args = parse(&["--affected"], alloc).expect("post-dash --affected");
        match bstd::test::expect_err(args.apply_selection(Some(TestSelectionMode::ForceAll))) {
            crate::CliError::Usage(super::SELECTION_CONFLICT) => {}
            other => panic!("expected selection conflict, got {other:?}"),
        }

        let mut args = parse(&["--all"], alloc).expect("post-dash --all");
        match bstd::test::expect_err(args.apply_selection(Some(TestSelectionMode::SmartAffected))) {
            crate::CliError::Usage(super::SELECTION_CONFLICT) => {}
            other => panic!("expected selection conflict, got {other:?}"),
        }
    }

    /// What one argument list must give: the settings that matter, or the refusal.
    struct Row {
        words: &'static [&'static str],
        want: Result<Want, TestArgsError<'static>>,
    }

    #[derive(PartialEq, Eq, Debug)]
    struct Want {
        filter: Filter<'static>,
        skip: &'static [&'static str],
        ignored: Ignored,
        benches: bool,
        run_all: bool,
        list: bool,
        format: Format,
        output: OutputMode,
        /// The plan's width on an 8-core machine.
        width: u32,
        deadline: Nanos,
        fail_fast: FailFast,
    }

    const PLAIN: Want = Want {
        filter: Filter::All,
        skip: &[],
        ignored: Ignored::Skip,
        benches: false,
        run_all: false,
        list: false,
        format: Format::Text,
        output: OutputMode::Quiet,
        width: 8,
        deadline: DEFAULT_DEADLINE,
        fail_fast: FailFast::Off,
    };

    /// The table: every word the design takes, in each spelling, and a refusal by name for each
    /// libtest or cargo flag it does not take (test.md, "End state", "Filters": "libtest's flags
    /// (`--nocapture` runs one at a time, `--test-threads`, `--list`, `--format json`) are
    /// blaze's; any other is refused by name"). A parser that ignores an unknown flag fails the
    /// `--shuffle` row; one that takes the last of two filters fails the `TwoFilters` row.
    ///
    /// Expected, from `LANECHECK_WAIT=540 bash /Volumes/Projects/blaze-int-1112-notes/lanecheck.sh
    /// blaze-cli test test_args`: `test test_args::tests::the_argument_table ... ok`.
    #[test]
    fn the_argument_table() {
        // The test's one frame, made at its top (its memory the OS's), handed down as a handle.
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let rows = [
            Row { words: &[], want: Ok(PLAIN) },
            Row { words: &["parse"], want: Ok(Want { filter: Filter::Substring("parse"), ..PLAIN }) },
            Row { words: &["m::a", "--exact"], want: Ok(Want { filter: Filter::Exact("m::a"), ..PLAIN }) },
            Row { words: &["--exact", "m::a"], want: Ok(Want { filter: Filter::Exact("m::a"), ..PLAIN }) },
            Row { words: &["--skip", "slow", "--skip=net"], want: Ok(Want { skip: &["slow", "net"], ..PLAIN }) },
            Row { words: &["--ignored"], want: Ok(Want { ignored: Ignored::Only, ..PLAIN }) },
            Row { words: &["--include-ignored"], want: Ok(Want { ignored: Ignored::Include, ..PLAIN }) },
            Row { words: &["--list"], want: Ok(Want { list: true, ..PLAIN }) },
            Row { words: &["--format", "json"], want: Ok(Want { format: Format::Json, ..PLAIN }) },
            Row { words: &["--format=pretty"], want: Ok(PLAIN) },
            Row { words: &["--test-threads", "3"], want: Ok(Want { width: 3, ..PLAIN }) },
            Row { words: &["--test-threads=1"], want: Ok(Want { width: 1, ..PLAIN }) },
            Row { words: &["--nocapture"], want: Ok(Want { width: 1, output: OutputMode::NoCapture, ..PLAIN }) },
            Row { words: &["--show-output"], want: Ok(Want { output: OutputMode::Show, ..PLAIN }) },
            Row { words: &["--no-capture", "--test-threads", "1"], want: Ok(Want { width: 1, output: OutputMode::NoCapture, ..PLAIN }) },
            Row { words: &["--benches"], want: Ok(Want { benches: true, ..PLAIN }) },
            Row { words: &["--run-all"], want: Ok(Want { run_all: true, ..PLAIN }) },
            Row { words: &["--all"], want: Ok(Want { run_all: true, ..PLAIN }) },
            Row { words: &["--affected"], want: Ok(PLAIN) },
            Row { words: &["--affected", "--all"], want: Err(TestArgsError::SelectionBoth) },
            Row { words: &["--no-cache"], want: Ok(Want { run_all: true, ..PLAIN }) },
            Row { words: &["--deadline", "5"], want: Ok(Want { deadline: Nanos(5_000_000_000), ..PLAIN }) },
            Row { words: &["--deadline=2s"], want: Ok(Want { deadline: Nanos(2_000_000_000), ..PLAIN }) },
            Row { words: &["--deadline", "250ms"], want: Ok(Want { deadline: Nanos(250_000_000), ..PLAIN }) },
            Row { words: &["--fail-fast"], want: Ok(Want { fail_fast: FailFast::On, ..PLAIN }) },
            Row { words: &["--no-fail-fast"], want: Ok(Want { fail_fast: FailFast::Off, ..PLAIN }) },
            // Refused by name, each with its own text.
            Row { words: &["--shuffle"], want: Err(TestArgsError::NotTaken { flag: "--shuffle" }) },
            Row { words: &["-q"], want: Err(TestArgsError::NotTaken { flag: "-q" }) },
            Row { words: &["--color", "never"], want: Err(TestArgsError::NotTaken { flag: "--color" }) },
            Row { words: &["-Zunstable-options"], want: Err(TestArgsError::NotTaken { flag: "-Zunstable-options" }) },
            Row { words: &["--bench"], want: Err(TestArgsError::NotTaken { flag: "--bench" }) },
            Row { words: &["--skipper"], want: Err(TestArgsError::NotTaken { flag: "--skipper" }) },
            Row { words: &["--lib"], want: Err(TestArgsError::NotTaken { flag: "--lib" }) },
            Row { words: &["--test", "smoke"], want: Err(TestArgsError::NotTaken { flag: "--test" }) },
            Row { words: &["--bin", "app"], want: Err(TestArgsError::NotTaken { flag: "--bin" }) },
            Row { words: &["--format", "terse"], want: Err(TestArgsError::BadValue { flag: "--format", value: "terse", want: "`json` or `pretty`" }) },
            Row { words: &["--format=junit"], want: Err(TestArgsError::BadValue { flag: "--format", value: "junit", want: "`json` or `pretty`" }) },
            Row { words: &["--format", "json", "--format", "json"], want: Err(TestArgsError::TwoValues { flag: "--format" }) },
            Row { words: &["--skip"], want: Err(TestArgsError::MissingValue { flag: "--skip" }) },
            Row { words: &["--test-threads", "0"], want: Err(TestArgsError::BadValue { flag: "--test-threads", value: "0", want: "a count of at least 1" }) },
            Row { words: &["--test-threads", "+2"], want: Err(TestArgsError::BadValue { flag: "--test-threads", value: "+2", want: "a count of at least 1" }) },
            Row {
                words: &["--deadline", "0ms"],
                want: Err(TestArgsError::BadValue { flag: "--deadline", value: "0ms", want: "a time of at least 1 ms: `30`, `30s` or `500ms`" }),
            },
            Row {
                words: &["--deadline", "1m"],
                want: Err(TestArgsError::BadValue { flag: "--deadline", value: "1m", want: "a time of at least 1 ms: `30`, `30s` or `500ms`" }),
            },
            Row { words: &["a", "b"], want: Err(TestArgsError::TwoFilters { first: "a", second: "b" }) },
            Row { words: &["--exact"], want: Err(TestArgsError::ExactWithoutFilter) },
            Row { words: &["--ignored", "--include-ignored"], want: Err(TestArgsError::IgnoredBoth) },
            Row { words: &["--fail-fast", "--no-fail-fast"], want: Err(TestArgsError::FailFastBoth) },
            Row { words: &["--nocapture", "--test-threads", "4"], want: Err(TestArgsError::NocaptureThreads { threads: 4 }) },
        ];
        for row in rows {
            let got = parse(row.words, alloc).map(|args| {
                let config = args.config(8).expect("a parsed width is at least 1");
                Want {
                    // `args.filter` is `Filter<'static>`; `config.filter` would borrow `args`,
                    // which ends with this closure.
                    filter: args.filter,
                    skip: &[],
                    ignored: config.ignored,
                    benches: config.benches,
                    run_all: config.run_all,
                    list: args.list,
                    format: args.format,
                    output: args.output_mode(),
                    width: config.width,
                    deadline: config.deadline,
                    fail_fast: config.fail_fast,
                }
                .with_skip(args.skip.as_slice(), row.words)
            });
            assert_eq!(got, row.want, "the words {:?}", row.words);
        }
        // Every word is handed on as given, for a `harness = false` target's key.
        let words: &'static [&'static str] = &["x", "--list"];
        let args = parse(words, alloc).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(args.passed, words);
        // A refusal's words name the flag.
        let refused = parse(&["--shuffle"], alloc).map(|_| ()).unwrap_err();
        let text = crate::guarded::format_scratch(alloc, format_args!("{refused}"));
        let text = text.0.as_str();
        assert!(text.starts_with("`blaze test` does not take `--shuffle`"), "{text}");
    }

    impl Want {
        /// The parsed skip list, checked against the row's words: equal values are given the
        /// row's static slice so the whole `Want` compares with `==`.
        fn with_skip(self, got: &[&str], words: &'static [&'static str]) -> Want {
            const SKIPS: [&[&str]; 2] = [&["slow", "net"], &[]];
            for skips in SKIPS {
                if skips == got {
                    return Want { skip: skips, ..self };
                }
            }
            panic!("the words {words:?} gave the skip list {got:?}, which no row expects")
        }
    }

    #[test]
    fn test_target_filter_parses_cli_flags_and_matches_targets() {
        use super::TestTargetFilter;
        use bstd::io::{Io, Limits, SimWorld};

        let args_of = |words: &[&str]| {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.args = words.iter().map(|&s| s.into()).collect();
            Io::simulated(world).need_args().expect("args")
        };

        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("test frame");
        let a = args_of(&[
            "blaze",
            "test",
            "-p",
            "blaze-ladder",
            "--lib",
            "--test",
            "it_a",
            "--test",
            "it_b",
            "--bin",
            "tool",
            "--",
            "poly_canon",
        ]);
        let mut pkgs = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
        let parsed = match crate::parse_flags_in(&a, &frame, |p| pkgs.push(p)) {
            Ok(p) => p,
            Err(e) => panic!("test target flags: {e}"),
        };
        assert_eq!(pkgs.as_slice(), &["blaze-ladder"]);
        assert!(parsed.test_lib);
        assert_eq!(parsed.test_targets.as_slice(), &["it_a", "it_b"]);
        assert_eq!(parsed.test_bins.as_slice(), &["tool"]);
        assert_eq!(parsed.select.bin, Some("tool"));
        assert_eq!(parsed.program.as_slice(), &["poly_canon"]);

        let filter = TestTargetFilter {
            lib: parsed.test_lib,
            doc: parsed.test_doc,
            tests: parsed.test_targets.as_slice(),
            bins: parsed.test_bins.as_slice(),
        };
        assert!(!filter.is_empty());
        assert!(!filter.include_doctests());
        assert!(!filter.doc_only());
        assert_eq!(filter.single_bin(), None);
        assert!(filter.matches_target("lib", ""));
        assert!(filter.matches_target("test", "it_a"));
        assert!(filter.matches_target("test", "it_b"));
        assert!(!filter.matches_target("test", "it_other"));
        assert!(filter.matches_target("bin", "tool"));
        assert!(!filter.matches_target("bin", "other"));
        assert!(!filter.matches_target("example", "ex"));

        let only_lib = TestTargetFilter { lib: true, doc: false, tests: &[], bins: &[] };
        assert!(only_lib.matches_target("lib", ""));
        assert!(!only_lib.matches_target("test", "it_a"));
        assert!(!only_lib.matches_target("bin", "tool"));
        assert!(!only_lib.include_doctests());
        assert!(!only_lib.doc_only());
        assert_eq!(only_lib.single_bin(), None);

        let only_doc = TestTargetFilter { lib: false, doc: true, tests: &[], bins: &[] };
        assert!(only_doc.matches_target("lib", ""));
        assert!(!only_doc.matches_target("test", "it_a"));
        assert!(!only_doc.matches_target("bin", "tool"));
        assert!(only_doc.include_doctests());
        assert!(only_doc.doc_only());

        let only_bin = TestTargetFilter { lib: false, doc: false, tests: &[], bins: &["tool"] };
        assert_eq!(only_bin.single_bin(), Some("tool"));
        assert!(only_bin.matches_target("bin", "tool"));
        assert!(!only_bin.matches_target("lib", ""));
        assert!(!only_bin.include_doctests());

        assert!(TestTargetFilter::ALL.is_empty());
        assert!(TestTargetFilter::ALL.include_doctests());
        assert!(!TestTargetFilter::ALL.doc_only());
        assert!(TestTargetFilter::ALL.matches_target("lib", ""));
        assert!(TestTargetFilter::ALL.matches_target("test", "anything"));
        assert!(TestTargetFilter::ALL.matches_target("example", "ex"));
    }

    #[test]
    fn blaze_test_processes_and_timeout_env_apply_and_refuse_conflicts() {
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("test frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Default: process-per-test across all 8 cores, keep-going (FailFast::Off).
        let mut args = parse(&[], alloc).expect("empty");
        let mode = apply_env(&mut args, None, None, None).expect("default env");
        assert_eq!(mode, ProcessMode::PerTest);
        assert!(!args.explicit_process_mode);
        let cfg = args.config(8).expect("config");
        assert_eq!(cfg.width, 8);
        assert_eq!(cfg.fail_fast, FailFast::Off);
        assert_eq!(cfg.deadline, DEFAULT_DEADLINE);

        // Explicit `BLAZE_TEST_PROCESSES=per-test` keeps full multi-core width.
        let mut args = parse(&[], alloc).expect("empty");
        let mode = apply_env(&mut args, Some("per-test"), None, None).expect("per-test");
        assert_eq!(mode, ProcessMode::PerTest);
        assert!(args.explicit_process_mode);
        assert_eq!(args.config(8).expect("config").width, 8);

        // Opt-out `BLAZE_TEST_PROCESSES=one` caps execution to width 1.
        let mut args = parse(&[], alloc).expect("empty");
        let mode = apply_env(&mut args, Some("one"), Some("15s"), Some(FailFast::On)).expect("one");
        assert_eq!(mode, ProcessMode::One);
        let cfg = args.config(8).expect("config");
        assert_eq!(cfg.width, 1);
        assert_eq!(cfg.deadline, Nanos(15_000_000_000));
        assert_eq!(cfg.fail_fast, FailFast::On);

        let mode = apply_env(&mut args, Some(""), None, None).expect("empty process env");
        assert_eq!(mode, ProcessMode::PerTest);
        assert!(!args.explicit_process_mode);
        assert_eq!(args.config(8).expect("config").width, 8);

        // Explicit `--deadline` overrides `BLAZE_TEST_TIMEOUT`, while invalid `BLAZE_TEST_TIMEOUT` is still refused (Rule 3).
        let mut args = parse(&["--deadline", "500ms"], alloc).expect("deadline");
        apply_env(&mut args, None, Some("15s"), None).expect("explicit deadline wins");
        assert_eq!(args.deadline, Nanos(500_000_000));
        assert_eq!(
            apply_env(&mut args, None, Some("0ms"), None),
            Err(TestArgsError::BadEnv {
                var: "BLAZE_TEST_TIMEOUT",
                value: "0ms",
                want: "a time of at least 1 ms: `30`, `30s` or `500ms`",
            })
        );

        // `BLAZE_TEST_PROCESSES=one` + `--test-threads 4` is refused by name, never silently ignored.
        let mut args = parse(&["--test-threads", "4"], alloc).expect("threads 4");
        assert_eq!(
            apply_env(&mut args, Some("one"), None, None),
            Err(TestArgsError::ProcessesOneThreads { threads: 4 })
        );

        // Unknown `BLAZE_TEST_PROCESSES` value is refused by name.
        let mut args = parse(&[], alloc).expect("empty");
        assert_eq!(
            apply_env(&mut args, Some("threads"), None, None),
            Err(TestArgsError::BadEnv {
                var: "BLAZE_TEST_PROCESSES",
                value: "threads",
                want: "`per-test` or `one`",
            })
        );

        // Conflicting pre-`--` `--fail-fast` and post-`--` `--no-fail-fast` is refused by name.
        let mut args = parse(&["--no-fail-fast"], alloc).expect("no-fail-fast");
        assert_eq!(
            apply_env(&mut args, None, None, Some(FailFast::On)),
            Err(TestArgsError::FailFastBoth)
        );
    }
}
