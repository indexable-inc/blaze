//! lint_ratchet: single unified gate ratchet runner over `crates/blaze-lint` rules & pure-syntax
//! scanners.
//!
//! Absorbs the former standalone `discarded.rs`, `spelling.rs`, `casts.rs`, `clones.rs`,
//! `stops.rs`, `recursion.rs`, `fmts.rs`, `magic.rs`, and `rustcsites.rs` scripts into one
//! data-driven runner over `blaze_lint` and `blaze_script::ratchet`:
//! - `suite = "discarded"`: `blaze-lint`'s `discarded-error` (`tools/ratchets/discarded-errors.txt`).
//! - `suite = "spelling"`: `blaze-lint`'s four identity rules (`path-by-spelling`,
//!   `host-target-fact`, `capability-shadowed`, `core-assert-eq`).
//! - `suite = "casts"`: `blaze-lint`'s `Rule::Casts` (`tools/ratchets/casts.txt`).
//! - `suite = "clones"`: `blaze-lint`'s `Rule::Clones` (`tools/ratchets/clones.txt`).
//! - `suite = "stops"`: `blaze-lint`'s `Rule::Stops` (`tools/ratchets/stops.txt`).
//! - `suite = "recursion"`: `blaze-lint`'s `Rule::Recursion` (`tools/ratchets/recursion.txt`).
//! - `suite = "fmt"`: `blaze_lint::scan::core_fmt` 5-column `core::fmt` ratchet (`tools/ratchets/fmt.txt`).
//! - `suite = "magic"`: `blaze_lint::scan::magic` cross-file unique binary magic check.
//! - `suite = "rustcsites"`: `harness/norustc/sites.json` check (`docs/no-rustc.md`).
//! - `suite = "all"`: runs all suites.
//!
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "casts", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "write", "suite": "all"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "findings", "suite": "stops"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- selftest

#![forbid(unsafe_code)]

const DOC: &str = r#"lint_ratchet: unified per-crate ratchet runner over `crates/blaze-lint` rules & scanners.

    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "<suite>", "base": "<rev>"}'
    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "write", "suite": "<suite>"}'
    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "findings", "suite": "<suite>"}'
    blaze run -q -p scripts --bin lint_ratchet -- selftest

    command   check     verify the selected suite(s) against their ratchet list / sites record
              write     write the selected suite's ratchet list(s) / sites record from the tree
              findings  print every site as a `blaze_script::finding` document
    suite     all | discarded | spelling | casts | clones | stops | recursion | fmt | magic | rustcsites ("all")
    root      the checkout (".")
    base      the commit the change is against, or null
"#;

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/walk.rs"]
mod walk;
#[path = "thirdparty/checkout.rs"]
mod checkout;
#[path = "thirdparty/base_list.rs"]
mod base_list;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::Path,
};

use blaze_lint::{
    Findings, RootMarks, Rule, RuleSet, Scope, Scratch, TestBits, Unit, Variants, kind_of, lint, lint_in_with,
    scan::{
        core_fmt::{self, CoreFmtKind},
        magic,
    },
};
use blaze_own::Alloc;
use blaze_script::{
    Map, TempDir, Value, fail,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    json,
    pyjson::dumps_indent,
    pystr::{is_space, is_word, lstrip},
    ratchet::{self, Counts, CrateScope, Hit, MovedCount, Moves, Policy, Tests, Workspaces},
    read_text,
    regex::Regex,
    universal_newlines,
};

const SCRIPT: &str = "lint_ratchet";

const DISCARDED_AT_ZERO: [&str; 1] = ["blaze-cas"];

const RECURSION_NEW_LAYER: [&str; 15] = [
    "blaze-surface",
    "blaze-zir",
    "blaze-scope",
    "blaze-impls",
    "blaze-expand",
    "blaze-typeck",
    "blaze-drive",
    "blaze-run",
    "blaze-data",
    "blaze-json",
    "blaze-cbor",
    "blaze-toml",
    "blaze-own",
    "blaze-kit",
    "blaze-text",
];

const COMPILER: &[&str] = &[
    "blaze-zir",
    "blaze-scope",
    "blaze-expand",
    "blaze-typeck",
    "blaze-solve",
    "blaze-borrow",
    "blaze-flow",
    "blaze-build",
    "blaze-ladder",
    "blaze-emit",
    "blaze-lir",
    "blaze-export",
    "blaze-lint",
    "blaze-proc-macro",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Suite {
    Discarded,
    Spelling,
    Casts,
    Clones,
    Stops,
    Recursion,
}

#[derive(Clone, Copy)]
enum Held {
    /// Every workspace member under `crates/`, outside test code (`ratchet::walk`).
    MembersNonTest,
    /// Every directory under `crates/`, outside test code (`CrateScope::AllDirs`).
    AllDirsNonTest,
    /// Compiler crates, outside test code.
    Compiler,
    /// Compiler crates and blaze-cli's `engine_*.rs`, outside test code.
    CompilerAndEngine,
    /// Every workspace member, test code too.
    Everywhere,
    /// Every workspace member that depends on bstd (`blaze-std`), test code too.
    OnBstd,
}

struct LintSpec {
    suite: Suite,
    rule: Rule,
    held: Held,
    read_marks: bool,
    /// When `true` (`clones`), a crate with no row in the list starts at its count instead of 0.
    new_crate_at_count: bool,
    /// When `true`, this rule is burned to 0: no ratchet file exists and any finding is a refusal.
    hard_zero: bool,
    policy: Policy<'static>,
    header: &'static str,
}

const SPECS: [LintSpec; 9] = [
    LintSpec {
        suite: Suite::Discarded,
        rule: Rule::DiscardedError,
        held: Held::MembersNonTest,
        read_marks: false,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/discarded-errors.txt",
            noun: "errors dropped silently",
            instead: "propagate it (`?`), match it by variant, `bstd::error::Absent::absent_if` its named variants, \
                      or `bstd::error::ignored(err, Why::..)` (counted in the profile)",
            rule: "errors-must-be-handled.md (class 1; AGENTS.md no-fallback, rule 3): an error dropped where nothing \
                   says so is a failure the program goes on past",
            at_zero: &DISCARDED_AT_ZERO,
        },
        header: "# The errors dropped where nothing says so, outside test code, by crate (its directory under\n\
                 # crates/): blaze-lint's `discarded-error` findings (errors-must-be-handled.md). Only\n\
                 # shrinks; a crate with no row is held to 0, and a crate that denies the lint is held to 0\n\
                 # whatever it says. Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"discarded\"}`),\n\
                 # checked in CI.\n\
                 # crate\tsites\n",
    },
    LintSpec {
        suite: Suite::Spelling,
        rule: Rule::PathBySpelling,
        held: Held::Compiler,
        read_marks: true,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/path-by-spelling.txt",
            noun: "names decided by spelling",
            instead: "decide by what the name resolves to (a lang item, a def id, a built-in's id); a spelling the language defines goes in a `#![blaze::spelling_table = \"<why>\"]` file",
            rule: "identity-not-spelling.md (21 keys-cover-every-input, 55 own-the-language): `extern crate x as core` and a user's `macro_rules! format_args` change what a spelling names",
            at_zero: &[],
        },
        header: "# The names decided by their spelling in the compiler crates, outside test code, by crate (its\n\
                 # directory under crates/): blaze-lint's `path-by-spelling` findings (identity-not-spelling.md).\n\
                 # Only shrinks; a crate with no row is held to 0. Written by scripts/src/bin/lint_ratchet.rs\n\
                 # (`{\"command\": \"write\", \"suite\": \"spelling\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    LintSpec {
        suite: Suite::Spelling,
        rule: Rule::HostTargetFact,
        held: Held::CompilerAndEngine,
        read_marks: true,
        new_crate_at_count: false,
        hard_zero: true,
        policy: Policy {
            list: "tools/ratchets/host-target-fact.txt",
            noun: "program facts read from the host",
            instead: "read the fact from the `Machine` the build is for; a file that selects blaze's own host system calls is `#![blaze::host_glue]`",
            rule: "identity-not-spelling.md (21 keys-cover-every-input): the host's cfg is in no key, so a cross build gets the host's answer",
            at_zero: &[],
        },
        header: "# The program facts read from the host's cfg in the compiler crates and blaze-cli's engine\n\
                 # modules, outside test code, by crate (its directory under crates/): blaze-lint's\n\
                 # `host-target-fact` findings (identity-not-spelling.md). Only shrinks; a crate with no row is\n\
                 # held to 0. Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"spelling\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    LintSpec {
        suite: Suite::Spelling,
        rule: Rule::CapabilityShadowed,
        held: Held::Everywhere,
        read_marks: true,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/capability-shadowed.txt",
            noun: "capabilities hidden by a binding",
            instead: "name the binding apart from the capability",
            rule: "identity-not-spelling.md (75 nothing-ambient): a capability hidden by a binding is reached by the wrong value",
            at_zero: &[],
        },
        header: "# The bindings that hide a capability parameter, test code too, by crate (its directory under\n\
                 # crates/): blaze-lint's `capability-shadowed` findings (identity-not-spelling.md). Only\n\
                 # shrinks; a crate with no row is held to 0. Written by scripts/src/bin/lint_ratchet.rs\n\
                 # (`{\"command\": \"write\", \"suite\": \"spelling\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    LintSpec {
        suite: Suite::Spelling,
        rule: Rule::CoreAssertEq,
        held: Held::OnBstd,
        read_marks: true,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/core-assert-eq.txt",
            noun: "core asserts",
            instead: "`bstd::test::assert_eq!` / `assert_ne!` (reflection, no `Debug` bound); `bstd::test::expect_err` for `unwrap_err`",
            rule: "identity-not-spelling.md (11 bump-allocate's bstd, 73 type-then-lint): a `Debug` derive kept only for a test's message",
            at_zero: &[],
        },
        header: "# core's assert_eq!/assert_ne! in the crates on bstd, test code too, by crate (its directory\n\
                 # under crates/): blaze-lint's `core-assert-eq` findings (identity-not-spelling.md). Only\n\
                 # shrinks; a crate with no row is held to 0. Written by scripts/src/bin/lint_ratchet.rs\n\
                 # (`{\"command\": \"write\", \"suite\": \"spelling\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    LintSpec {
        suite: Suite::Casts,
        rule: Rule::Casts,
        held: Held::AllDirsNonTest,
        read_marks: false,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/casts.txt",
            noun: "integer `as` casts",
            instead: "write the conversion that says what it does, from blaze-int (`use blaze_int::Int`): \
                      `x.widen_to::<u64>()`, `x.narrow::<u32>()?`, `x.narrow_or_stop::<u32>()`, \
                      `x.truncate_to::<u8>()`, `x.saturate::<u8>()`, `cast_signed()`/`cast_unsigned()`",
            rule: "AGENTS.md correct-by-construction (rule 76): a conversion says what happens to a value that does \
                   not fit; `as` says nothing, and drops bits silently",
            at_zero: &[],
        },
        header: "# The integer `as` casts outside test code, by crate (its directory under crates/): blaze-lint's\n\
                 # `Rule::Casts` findings (`as` followed by a primitive integer type, not in a `use` item). Only\n\
                 # shrinks; a crate with no row is held to 0, except by a file moved in whole from another crate\n\
                 # (AGENTS.md correct-by-construction; the conversions are crates/blaze-int's).\n\
                 # Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"casts\"}`), checked in CI.\n\
                 # crate\tcasts\n",
    },
    LintSpec {
        suite: Suite::Clones,
        rule: Rule::Clones,
        held: Held::AllDirsNonTest,
        read_marks: false,
        new_crate_at_count: true,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/clones.txt",
            noun: "`.clone()` calls",
            instead: "say what the duplicate is, from blaze-own: `x.share()` (`Share`) where it is an O(1) duplicate \
                      of a handle that allocates nothing (`Arc`, `Rc`, `&T`), `x.clone_in(alloc)` (`CloneIn`) for a \
                      deep copy that allocates, its allocator named",
            rule: "AGENTS.md bump-allocate (rule 11) and correct-by-construction (rule 76): a copy that allocates \
                   names its allocator, and a duplicate that does not says so; `.clone()` says neither",
            at_zero: &[],
        },
        header: "# The `.clone()` and `Clone::clone(..)` calls outside test code, by crate (its directory under\n\
                 # crates/): blaze-lint's `Rule::Clones` findings. Only shrinks; a crate with no row is asked for\n\
                 # one, so a new crate starts at its count; a crate with a row rises only by a file moved in whole\n\
                 # from another crate (AGENTS.md bump-allocate, correct-by-construction).\n\
                 # Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"clones\"}`), checked in CI.\n\
                 # crate\tcalls\n",
    },
    LintSpec {
        suite: Suite::Stops,
        rule: Rule::Stops,
        held: Held::MembersNonTest,
        read_marks: false,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/stops.txt",
            noun: "places that can stop the program (`unwrap` and `expect` calls, `panic!`-likes, unchecked indexes)",
            instead: "return a typed error (`?`) where the caller can meet the case; where it cannot, make the \
                      invariant a type (a checked index, a non-empty collection, a proof the function takes), and \
                      `.get(i)` with the error where an index can miss",
            rule: "AGENTS.md panics-fail-one-job (rule 20) and no-fallback (rule 3): a library stops nobody's program; \
                   it returns an error naming what and where, or takes a proof that the case cannot happen (rule 74)",
            at_zero: &[],
        },
        header: "# The places a library can stop the program, outside test code, by crate (its directory under\n\
                 # crates/): blaze-lint's `Rule::Stops` findings (`.unwrap()`, `.expect(..)`, `panic!`,\n\
                 # `unreachable!`, `todo!`, `unimplemented!`, and non-literal indexes). Only shrinks; a crate with\n\
                 # no row is held to 0, except by a file moved in whole from another crate (AGENTS.md panics-fail-one-job).\n\
                 # Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"stops\"}`), checked in CI.\n\
                 # crate\tstops\n",
    },
    LintSpec {
        suite: Suite::Recursion,
        rule: Rule::Recursion,
        held: Held::MembersNonTest,
        read_marks: false,
        new_crate_at_count: false,
        hard_zero: false,
        policy: Policy {
            list: "tools/ratchets/recursion.txt",
            noun: "functions that call themselves directly",
            instead: "walk with an explicit worklist (a `Vec` stack in the task's frame, pushed and popped in a loop), \
                      or bound the depth and return a typed error at the bound",
            rule: "AGENTS.md bounded-progress (rule 18): a recursion on its input's depth has no bound but the stack, \
                   and overflows it on deep input",
            at_zero: &RECURSION_NEW_LAYER,
        },
        header: "# The functions that call themselves directly, outside test code, by crate (its directory under\n\
                 # crates/): blaze-lint's `Rule::Recursion` findings. Only shrinks; a crate with no row is held to\n\
                 # 0, except by a file moved in whole from another crate; the new layer's crates are held to 0\n\
                 # whatever it says (AGENTS.md bounded-progress).\n\
                 # Written by scripts/src/bin/lint_ratchet.rs (`{\"command\": \"write\", \"suite\": \"recursion\"}`), checked in CI.\n\
                 # crate\tfunctions\n",
    },
];

struct Args {
    command: String,
    suite: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "suite", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["check", "write", "findings"], None)?,
            suite: f.one_of(
                "suite",
                &[
                    "all",
                    "discarded",
                    "spelling",
                    "casts",
                    "clones",
                    "stops",
                    "recursion",
                    "fmt",
                    "magic",
                    "rustcsites",
                    "host-target-fact",
                    "path-by-spelling",
                    "capability-shadowed",
                ],
                Some("all"),
            )?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

struct LineCursor<'a> {
    source: &'a str,
    counted: usize,
    line: usize,
}

impl<'a> LineCursor<'a> {
    #[inline]
    fn new(text: &'a str) -> Self {
        if u32::try_from(text.len()).is_err() {
            fail(SCRIPT, "source exceeds the 32-bit lint span limit");
        }
        Self { source: text, counted: 0, line: 1 }
    }

    fn site(&mut self, span: blaze_lint::Span) -> (usize, &'a str) {
        let start = usize::try_from(span.start).unwrap_or_else(|e| fail(SCRIPT, &format!("lint start: {e}")));
        let end = usize::try_from(span.end).unwrap_or_else(|e| fail(SCRIPT, &format!("lint end: {e}")));
        let text = self.source.get(start..end)
            .unwrap_or_else(|| fail(SCRIPT, &format!("invalid source range for lint span {span:?}")));
        (self.line_of(start), text)
    }

    #[inline]
    fn line_of(&mut self, byte: usize) -> usize {
        let bytes = self.source.as_bytes();
        let at = byte.min(bytes.len());
        if at >= self.counted {
            self.line += bytes.iter().take(at).skip(self.counted).filter(|b| **b == b'\n').count();
        } else {
            self.line = 1 + bytes.iter().take(at).filter(|b| **b == b'\n').count();
        }
        self.counted = at;
        self.line
    }
}

/// One rule's findings in one file's text, as `(line, kind, detail)`.
fn sites_rich(rule: Rule, text: &str, read_marks: bool, alloc: Alloc<'_>) -> Vec<(usize, &'static str, String)> {
    let mut cursor = LineCursor::new(text);
    let rules = RuleSet::only(&[rule]);
    let mut out = Findings::new_in(alloc);
    let base_scope = Scope::file(TestBits::NONE, false, false);
    let scope = if read_marks { RootMarks::read(text).scope(base_scope) } else { base_scope };
    let unit = Unit { text, holes: &[], scope };
    if let Err(error) = lint(&rules, &unit, alloc, &mut out) {
        fail(SCRIPT, &format!("blaze-lint refused a file: {error:?}"));
    }
    out.list
        .iter()
        .map(|f| {
            let (line, snippet) = cursor.site(f.range);
            let kind = kind_of(f.template, out.args_of(f)).unwrap_or_else(|| f.template.kind());
            let detail = format!("{kind} `{snippet}`");
            (line, kind, detail)
        })
        .collect()
}

fn sites(rule: Rule, text: &str, read_marks: bool, alloc: Alloc<'_>) -> Vec<(usize, String)> {
    sites_rich(rule, text, read_marks, alloc)
        .into_iter()
        .map(|(line, _, detail)| (line, detail))
        .collect()
}

fn manifest_on_bstd(root: &Path, dir: &str) -> bool {
    let path = root.join(dir).join("Cargo.toml");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", path.display())));
    text.split('\n').any(|line| {
        let key = line.trim_start();
        key.starts_with("bstd ")
            || key.starts_with("bstd=")
            || key.starts_with("bstd.")
            || key.starts_with("blaze-std ")
            || key.starts_with("blaze-std=")
            || key.starts_with("blaze-std.")
    })
}

fn held_file(parts: &[String], engine: bool, compilers: &[&str]) -> bool {
    let crate_seg = parts
        .iter()
        .position(|p| matches!(p.as_str(), "src" | "tests" | "benches" | "examples" | "build.rs"))
        .and_then(|idx| idx.checked_sub(1))
        .and_then(|idx| parts.get(idx))
        .map(String::as_str);
    if let Some(krate) = crate_seg {
        if compilers.contains(&krate) {
            return true;
        }
        if engine
            && krate == "blaze-cli"
            && matches!(parts, [.., k, src, file] if k == "blaze-cli" && src == "src" && file.starts_with("engine"))
        {
            return true;
        }
    }
    false
}

fn every_file(rule: Rule, read_marks: bool, root: &Path, only_bstd: bool, alloc: Alloc<'_>) -> Counts<String> {
    let members = Workspaces::load(SCRIPT, root);
    let mut manifests = BTreeMap::new();
    let mut pkg_cache = BTreeMap::new();
    let mut bstd_cache: BTreeMap<String, bool> = BTreeMap::new();
    let mut counts: Counts<String> = BTreeMap::new();
    for parts in walk::rust_files(root, |_| false) {
        if parts.len() < 2 || !members.holds_file(&parts) {
            continue;
        }
        if only_bstd {
            let Some(dir) = ratchet::crate_dir_of(root, &parts, &mut manifests) else { continue };
            let uses_bstd = *bstd_cache.entry(dir.clone()).or_insert_with(|| manifest_on_bstd(root, &dir));
            if !uses_bstd {
                continue;
            }
        }
        let full = parts.iter().fold(root.to_path_buf(), |path, part| path.join(part));
        let Some(text) = read_text(&full) else {
            fail(SCRIPT, &format!("{} could not be read", full.display()))
        };
        let found = sites(rule, &text, read_marks, alloc);
        if found.is_empty() {
            continue;
        }
        let krate = ratchet::package_of(root, &parts, &mut pkg_cache);
        let path = parts.join("/");
        let row = counts.entry(krate).or_default();
        row.extend(found.into_iter().map(|(line, what)| Hit { path: path.clone(), line, what }));
    }
    counts
}

fn count(spec: &LintSpec, root: &Path, tests: &Tests, alloc: Alloc<'_>) -> Counts<String> {
    let mut counts = match spec.held {
        Held::MembersNonTest => ratchet::walk(SCRIPT, root, tests, |text| sites(spec.rule, text, spec.read_marks, alloc)),
        Held::AllDirsNonTest => ratchet::walk_with(
            SCRIPT,
            root,
            CrateScope::AllDirs,
            tests,
            |_| false,
            |file, emit| {
                for (line, what) in sites(spec.rule, file.text, spec.read_marks, alloc) {
                    emit(line, what);
                }
            },
        ),
        Held::Compiler | Held::CompilerAndEngine => {
            let engine = matches!(spec.held, Held::CompilerAndEngine);
            ratchet::walk_with(
                SCRIPT,
                root,
                CrateScope::Members,
                tests,
                |file| !held_file(file.parts, engine, COMPILER),
                |file, emit| {
                    for (line, what) in sites(spec.rule, file.text, spec.read_marks, alloc) {
                        emit(line, what);
                    }
                },
            )
        }
        Held::Everywhere => every_file(spec.rule, spec.read_marks, root, false, alloc),
        Held::OnBstd => every_file(spec.rule, spec.read_marks, root, true, alloc),
    };
    if matches!(spec.held, Held::Compiler | Held::CompilerAndEngine) {
        let engine = matches!(spec.held, Held::CompilerAndEngine);
        counts.retain(|krate, _| {
            let leaf = krate.rsplit('/').next().unwrap_or(krate);
            COMPILER.contains(&leaf) || (engine && leaf == "blaze-cli")
        });
    }
    counts
}

fn named(it: &Hit<String>) -> String {
    format!("{}:{} {}", it.path, it.line, it.what)
}

/// Ratchet check for `clones`, where a new crate starts at its count rather than 0.
fn clones_problems(
    policy: &Policy<'_>,
    counts: &Counts<String>,
    rows: &BTreeMap<String, usize>,
    base_rows: Option<&BTreeMap<String, usize>>,
    added: Option<&BTreeMap<String, BTreeSet<usize>>>,
    moves: &Moves<1>,
) -> Vec<String> {
    let mut out = Vec::new();
    let crates: BTreeSet<&String> = counts.keys().chain(rows.keys()).collect();
    for krate in crates {
        let sites = counts.get(krate).map(Vec::as_slice).unwrap_or_default();
        let now = sites.len();
        let Some(held) = rows.get(krate).copied() else {
            out.push(format!(
                "`{krate}` has {now} {} outside tests and no row in {}: a new crate starts at its count, \
                 so add its row (command `write`); it only falls from there",
                policy.noun, policy.list
            ));
            continue;
        };
        if now > held {
            let new = match added {
                Some(added) => {
                    let new: Vec<String> = sites
                        .iter()
                        .filter(|it| added.get(&it.path).is_some_and(|lines| lines.contains(&it.line)))
                        .map(named)
                        .collect();
                    if new.is_empty() {
                        "none is on a line added since the base: a call moved in from another crate, or a file git does not track".to_owned()
                    } else {
                        format!("new: {}", new.join(", "))
                    }
                }
                None => "give `base`, the commit the change is against, to have the new ones named".to_owned(),
            };
            out.push(format!(
                "`{krate}` has {now} {} outside tests, over its row's {held} in {} ({new}): {} ({})",
                policy.noun, policy.list, policy.instead, policy.rule
            ));
        } else if now < held {
            let lower = if now == 0 { "remove the row".to_owned() } else { format!("lower it to {now}") };
            out.push(format!(
                "`{krate}` has {now} {} outside tests, under its row's {held} in {}: {lower} (command `write`); the list only shrinks",
                policy.noun, policy.list
            ));
        }
    }
    if let Some(base) = base_rows {
        let crates: BTreeSet<String> = rows.keys().cloned().chain(moves.crates()).collect();
        for krate in &crates {
            let Some(then) = base.get(krate).copied() else { continue };
            let now = rows.get(krate).copied().unwrap_or(0);
            out.extend(moves.rise(policy.list, krate, 0, None, now, then, policy.rule));
        }
        out.extend(moves.grown(policy.list, &[], policy.rule));
    }
    out
}

// ---- findings documents -----------------------------------------------------

fn emit_findings(suite: &str, root: &Path, tests: &Tests, alloc: Alloc<'_>) {
    let (source, spec_idx, kinds): (&str, usize, Vec<finding::Kind>) = match suite {
        "discarded" => (
            SCRIPT,
            0,
            vec![finding::Kind {
                name: "discarded-error",
                label: "errors dropped silently",
                rule: "3 no-fallback; errors-must-be-handled.md",
                instead: "`?`, a variant match, `absent_if`, or `ignored(err, why)`",
                mechanical: false,
            }],
        ),
        "casts" => (
            "casts",
            5,
            vec![finding::Kind {
                name: "cast",
                label: "bare casts",
                rule: "76 correct-by-construction",
                instead: "the blaze-int conversion that says what happens: `widen_to`, `narrow`, `narrow_or_stop`, `truncate_to`, `saturate`",
                mechanical: false,
            }],
        ),
        "clones" => (
            "clones",
            6,
            vec![
                finding::Kind {
                    name: "handle",
                    label: "handle clones",
                    rule: "11 bump-allocate, 76 correct-by-construction",
                    instead: "`x.share()` (blaze-own's `Share`): an O(1) duplicate that allocates nothing",
                    mechanical: true,
                },
                finding::Kind {
                    name: "error-path",
                    label: "error-path clones",
                    rule: "11 bump-allocate, 76 correct-by-construction",
                    instead: "`x.clone_in(alloc)` with the error's allocator, or move the value into the error",
                    mechanical: false,
                },
                finding::Kind {
                    name: "deep",
                    label: "deep clones",
                    rule: "11 bump-allocate, 76 correct-by-construction",
                    instead: "`x.clone_in(alloc)` (blaze-own's `CloneIn`), the allocator named, or a borrow",
                    mechanical: false,
                },
                finding::Kind {
                    name: "unknown",
                    label: "unexplained clones",
                    rule: "11 bump-allocate, 76 correct-by-construction",
                    instead: "`x.share()` for a handle, `x.clone_in(alloc)` for a deep copy, a borrow where one does",
                    mechanical: false,
                },
            ],
        ),
        "stops" => (
            "stops",
            7,
            vec![
                finding::Kind { name: "unwrap", label: "`unwrap` calls", rule: "20 panics-fail-one-job", instead: "`?` with a typed error, or a type that holds the value", mechanical: false },
                finding::Kind { name: "expect", label: "`expect` calls", rule: "20 panics-fail-one-job", instead: "`?` with a typed error naming what and where", mechanical: false },
                finding::Kind { name: "panic", label: "`panic!`s", rule: "20 panics-fail-one-job", instead: "return a typed error; a broken invariant is a type, not a panic", mechanical: false },
                finding::Kind { name: "unreachable", label: "`unreachable!`s", rule: "20 panics-fail-one-job", instead: "a type or a match that makes the case unwritable", mechanical: false },
                finding::Kind { name: "todo", label: "`todo!`s", rule: "20 panics-fail-one-job", instead: "build the case, or refuse it with a typed error naming the rule", mechanical: false },
                finding::Kind { name: "unimplemented", label: "`unimplemented!`s", rule: "20 panics-fail-one-job", instead: "build the case, or refuse it with a typed error", mechanical: false },
                finding::Kind { name: "index", label: "unchecked indexes", rule: "20 panics-fail-one-job", instead: "`.get(i)` with a typed error, or an index type whose bound is proved once", mechanical: false },
            ],
        ),
        "recursion" => (
            "recursion",
            8,
            vec![finding::Kind {
                name: "direct",
                label: "direct recursions",
                rule: "18 bounded-progress",
                instead: "an explicit worklist in the task's frame, or a depth bound with a typed error",
                mechanical: false,
            }],
        ),
        "path-by-spelling" => (
            "path-by-spelling",
            1,
            vec![finding::Kind {
                name: "path-by-spelling",
                label: "names decided by spelling",
                rule: "identity-not-spelling.md",
                instead: "decide by DefId/lang item/built-in id, or mark `#![blaze::spelling_table = \"...\"]`",
                mechanical: false,
            }],
        ),
        "host-target-fact" => (
            "host-target-fact",
            2,
            vec![finding::Kind {
                name: "host-target-fact",
                label: "program facts read from the host",
                rule: "identity-not-spelling.md",
                instead: "read from `Machine`, or mark host syscall glue `#![blaze::host_glue]`",
                mechanical: false,
            }],
        ),
        "capability-shadowed" => (
            "capability-shadowed",
            3,
            vec![finding::Kind {
                name: "capability-shadowed",
                label: "capabilities hidden by a binding",
                rule: "identity-not-spelling.md",
                instead: "name the binding apart from the capability",
                mechanical: false,
            }],
        ),
        other => fail(SCRIPT, &format!("`findings` does not support suite {other:?} (use discarded|casts|clones|stops|recursion|path-by-spelling|host-target-fact|capability-shadowed)")),
    };
    let spec = SPECS.get(spec_idx).unwrap_or_else(|| fail(SCRIPT, "invalid findings suite index"));
    let default_kind = kinds.first().unwrap_or_else(|| fail(SCRIPT, "empty findings kind list")).name;
    let raw_counts = count(spec, root, tests, alloc);
    let fixed_kind = match suite {
        "recursion" => Some("direct"),
        "path-by-spelling" => Some("path-by-spelling"),
        "host-target-fact" => Some("host-target-fact"),
        "capability-shadowed" => Some("capability-shadowed"),
        _ => None,
    };
    let mut found = Vec::new();
    for (krate, hits) in &raw_counts {
        for h in hits {
            let kind = fixed_kind.unwrap_or_else(|| {
                h.what.split_whitespace().next().unwrap_or(suite)
            });
            let kind_static: &'static str = kinds.iter().find(|k| k.name == kind).map_or(default_kind, |k| k.name);
            found.push(Finding {
                krate: krate.clone(),
                file: h.path.clone(),
                line: h.line,
                kind: kind_static,
                detail: Some(h.what.clone()),
            });
        }
    }
    finding::print(source, &kinds, found);
}

// ---- suite = "fmt" (`blaze_lint::scan::core_fmt`, 5-column ratchet) ------------------------

const FMT_LIST: &str = "tools/ratchets/fmt.txt";
const FMT_BRIDGE: [&str; 4] = ["crates", "blaze-text", "src", "adapt.rs"];
const FMT_RULE: &str = "AGENTS.md bump-allocate (rule 11): text goes through blaze-text, never `core::fmt`, whose \
                        `fmt::Arguments`, `dyn Write` and function pointer per argument are slow, large and opaque";
const FMT_HEADER: &str = "# What still formats through `core::fmt` outside test code, by crate (its directory under\n\
                          # crates/), read from `blaze_lint::scan::core_fmt`: `impl .. Display for`, `impl .. Debug for`,\n\
                          # `Debug` in a `derive(..)`, format macros, and `core::fmt`/`std::fmt` paths.\n\
                          # crates/blaze-text/src/adapt.rs, the one bridge, is exempt by path. Only falls; a crate with\n\
                          # no row is held to 0 in every column. Written by scripts/src/bin/lint_ratchet.rs\n\
                          # (`{\"command\": \"write\", \"suite\": \"fmt\"}`), checked in CI.\n\
                          # crate\tdisplay\tdebug_impl\tdebug_derive\tmacros\tfmt_paths\n";

type FmtRow = [usize; 5];
type FmtSite = Hit<CoreFmtKind>;

fn fmt_kind_meta(kind: CoreFmtKind) -> (&'static str, &'static str, &'static str) {
    match kind {
        CoreFmtKind::Display => (
            "display",
            "`impl Display` blocks",
            "`impl Show for T` (`blaze_text::Writes`); use `blaze_text::adapt::Shown` only at a foreign border",
        ),
        CoreFmtKind::DebugImpl => (
            "debug_impl",
            "`impl Debug` blocks",
            "`impl DebugForm for T`, or `out.debug(&x)` via compile-time reflection",
        ),
        CoreFmtKind::DebugDerive => (
            "debug_derive",
            "`derive(Debug)`s",
            "drop the derive: `out.debug(&x)` (`Writes::debug`, `Dbg`) reads any type by compile-time reflection",
        ),
        CoreFmtKind::Macro => (
            "macros",
            "`core::fmt` macros (`format!`, `write!`, `println!`, `panic!` with arguments, ..)",
            "a `Writes` chain, `text_in(alloc, |out| ..)` for `format!`, `show_with`, or a bare `panic!` literal",
        ),
        CoreFmtKind::FmtPath => (
            "fmt_paths",
            "paths naming `core::fmt`",
            "blaze-text's names (`Put`, `Writes`, `Show`, `DebugForm`); `core::fmt` only in crates/blaze-text/src/adapt.rs",
        ),
    }
}

fn is_fmt_bridge(parts: &[String]) -> bool {
    let [.., file] = FMT_BRIDGE;
    let dir = file.trim_end_matches(".rs");
    match parts {
        [a, b, c, file] => [a, b, c, file].iter().zip(FMT_BRIDGE).all(|(p, w)| *p == w),
        [a, b, c, d, _, ..] => [a, b, c].iter().zip(FMT_BRIDGE).all(|(p, w)| *p == w) && d == dir,
        _ => false,
    }
}

fn fmt_sites(text: &str, alloc: Alloc<'_>) -> Vec<(usize, CoreFmtKind)> {
    let mut cursor = LineCursor::new(text);
    let mut out: Vec<(usize, CoreFmtKind)> = core_fmt::scan(text, alloc)
        .iter()
        .map(|h| (cursor.line_of(h.byte), h.kind))
        .collect();
    out.sort();
    out
}

fn fmt_tally(sites: &[FmtSite]) -> FmtRow {
    let mut row = [0; 5];
    for s in sites {
        *row.get_mut(s.what.column()).unwrap_or_else(|| fail(SCRIPT, "invalid format column")) += 1;
    }
    row
}

fn fmt_render(counts: &BTreeMap<String, Vec<FmtSite>>) -> String {
    let mut out = FMT_HEADER.to_owned();
    for (krate, sites) in counts.iter().filter(|(_, s)| !s.is_empty()) {
        let [d, di, dd, m, p] = fmt_tally(sites);
        out.push_str(&format!("{krate}\t{d}\t{di}\t{dd}\t{m}\t{p}\n"));
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FmtListError {
    NotARow { line: usize, text: String },
    TwoRows { line: usize, krate: String },
}

impl fmt::Display for FmtListError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FmtListError::NotARow { line, text } => write!(
                f,
                "{FMT_LIST}:{line}: {text:?} is not `<crate><TAB><display><TAB><debug_impl><TAB><debug_derive><TAB><macros><TAB><fmt_paths>`"
            ),
            FmtListError::TwoRows { line, krate } => write!(f, "{FMT_LIST}:{line}: `{krate}` has two rows"),
        }
    }
}

fn fmt_parse_rows(text: &str) -> Result<BTreeMap<String, FmtRow>, FmtListError> {
    let mut rows = BTreeMap::new();
    for (at, line) in text.split('\n').enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = match fields.as_slice() {
            [krate, rest @ ..] if !krate.is_empty() && rest.len() == 5 => {
                let mut n: FmtRow = [0; 5];
                let ok = rest.iter().zip(&mut n).all(|(field, slot)| field.parse::<usize>().map(|v| *slot = v).is_ok());
                ok.then_some((*krate, n))
            }
            _ => None,
        };
        let Some((krate, n)) = row else {
            return Err(FmtListError::NotARow { line: at + 1, text: line.to_owned() });
        };
        if rows.insert(krate.to_owned(), n).is_some() {
            return Err(FmtListError::TwoRows { line: at + 1, krate: krate.to_owned() });
        }
    }
    Ok(rows)
}

fn fmt_problems(
    counts: &BTreeMap<String, Vec<FmtSite>>,
    rows: &BTreeMap<String, FmtRow>,
    base_rows: Option<&BTreeMap<String, FmtRow>>,
    added: Option<&BTreeMap<String, BTreeSet<usize>>>,
    moves: &Moves<5>,
) -> Vec<String> {
    let mut out = Vec::new();
    for kind in CoreFmtKind::ALL {
        let (col_name, noun, instead) = fmt_kind_meta(kind);
        let list = format!("{FMT_LIST} (column `{col_name}`)");
        let policy = Policy { list: &list, noun, instead, rule: FMT_RULE, at_zero: &[] };
        let column = |row: &FmtRow| {
            row.get(kind.column()).copied().unwrap_or_else(|| fail(SCRIPT, "invalid format column"))
        };
        let sites: BTreeMap<String, Vec<FmtSite>> = counts
            .iter()
            .map(|(k, s)| (k.clone(), s.iter().filter(|it| it.what == kind).cloned().collect::<Vec<_>>()))
            .filter(|(_, s)| !s.is_empty())
            .collect();
        let col_rows: BTreeMap<String, usize> = rows.iter().map(|(k, r)| (k.clone(), column(r))).collect();
        let base_col: Option<BTreeMap<String, usize>> =
            base_rows.map(|br| br.iter().map(|(k, r)| (k.clone(), column(r))).collect());
        let col_moves = Moves {
            files: moves
                .files
                .iter()
                .map(|m| MovedCount { moved: m.moved.clone(), then: [column(&m.then)], now: [column(&m.now)] })
                .filter(|m| m.then != [0] || m.now != [0])
                .collect(),
        };
        out.extend(ratchet::problems(&policy, &sites, &col_rows, base_col.as_ref(), added, &col_moves, |it| {
            format!("{}:{}", it.path, it.line)
        }));
    }
    out
}

// ---- suite = "magic" (`blaze_lint::scan::magic`, cross-file uniqueness) --------------------

fn is_magic_test_path(parts: &[String]) -> bool {
    const TEST_DIRS: [&str; 4] = ["tests", "benches", "test_data", "fixtures"];
    const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
    let Some((file, dirs)) = parts.split_last() else { return false };
    let name = file.as_str();
    dirs.iter().any(|p| TEST_DIRS.contains(&p.as_str()) || p.ends_with("_tests") || p.ends_with("_test") || p == "testing")
        || TEST_FILES.contains(&name)
        || name.ends_with("_tests.rs")
        || name.ends_with("_test.rs")
        || name == "testing.rs"
}

fn format_magic(bytes: &[u8]) -> String {
    let mut out = String::from("b\"");
    for &b in bytes {
        match b {
            0 => out.push_str("\\0"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            0x20..=0x7E => out.push(char::from(b)),
            _ => {
                out.push_str("\\x");
                out.extend(blaze_hex::byte(b).map(char::from));
            }
        }
    }
    out.push('"');
    out
}

fn check_magic_tree(root: &Path, alloc: Alloc<'_>) -> (usize, Vec<String>) {
    let mut found: BTreeMap<Vec<u8>, Vec<(String, usize)>> = BTreeMap::new();
    for parts in walk::rust_files(root, |_| false) {
        if is_magic_test_path(&parts) {
            continue;
        }
        let rel = parts.join("/");
        let full = parts.iter().fold(root.to_path_buf(), |p, part| p.join(part));
        let text = blaze_script::read_text_lossy(&full)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", full.display())));
        let mut cursor = LineCursor::new(&text);
        let scanned = magic::scan(&text, alloc);
        for &hit in scanned.hits.iter() {
            let line = cursor.line_of(hit.byte);
            found.entry(scanned.bytes_of(hit).to_vec()).or_default().push((rel.clone(), line));
        }
    }
    let mut problems = Vec::new();
    for (bytes, sites) in &found {
        if sites.len() >= 2 {
            let where_ = sites.iter().map(|(p, l)| format!("{p}:{l}")).collect::<Vec<_>>().join(", ");
            problems.push(format!(
                "magic {} appears in {} non-test files ({where_}): define ONE `pub const` in its owning crate and import it everywhere else",
                format_magic(bytes),
                sites.len()
            ));
        }
    }
    (found.len(), problems)
}

// ---- suite = "rustcsites" (`harness/norustc/sites.json`, docs/no-rustc.md) -----------------

fn rustcsites_regex() -> &'static Regex {
    static RE: std::sync::OnceLock<Regex> = std::sync::OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(concat!(
            r"(?i)Command::new\([^)]*(rustc|rustdoc|cargo|rustup)",
            r"|toolchain::command\([^,]*(rustc|rustdoc|cargo|rustup)",
            r#"|var(_os)?\("(RUSTC|RUSTDOC|CARGO)"\)"#,
            r"|MetadataCommand::new\(\)",
            r"|\.tool\(Tool::(Rustc|Cargo)",
        ))
        .unwrap_or_else(|e| fail(SCRIPT, &e.to_string()))
    })
}

fn raw_at(text: &str, at: usize) -> Option<(usize, usize, usize)> {
    if text.get(..at)?.chars().next_back().is_some_and(|c| is_word(c) || c == '"' || c == '\'') {
        return None;
    }
    let bytes = text.as_bytes();
    let mut i = at;
    if matches!(bytes.get(i), Some(b'b' | b'c')) {
        i += 1;
    }
    if bytes.get(i) != Some(&b'r') {
        return None;
    }
    i += 1;
    let hashes = bytes.get(i..)?.iter().take_while(|b| **b == b'#').count();
    i += hashes;
    if bytes.get(i) != Some(&b'"') {
        return None;
    }
    let body = i + 1;
    let close = format!("\"{}", "#".repeat(hashes));
    let end = body + text.get(body..)?.find(&close)?;
    Some((end + close.len(), body, end))
}

fn blank_multiline_raw(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    let mut at = 0;
    while at < text.len() {
        match raw_at(text, at) {
            Some((end, body, body_end)) => {
                let inner = text.get(body..body_end).unwrap_or_else(|| fail(SCRIPT, "invalid raw string body"));
                if inner.contains('\n') {
                    out.push_str(text.get(copied..body).unwrap_or_else(|| fail(SCRIPT, "invalid raw string prefix")));
                    out.extend(inner.chars().map(|c| if c == '\n' { '\n' } else { ' ' }));
                    copied = body_end;
                }
                at = end;
            }
            None => at += text.get(at..).and_then(|tail| tail.chars().next())
                .unwrap_or_else(|| fail(SCRIPT, "invalid raw string cursor")).len_utf8(),
        }
    }
    out.push_str(text.get(copied..).unwrap_or_else(|| fail(SCRIPT, "invalid raw string suffix")));
    out
}

fn asks_blaze(lines: &[&str], index: usize) -> bool {
    lines.iter().take(index).rev().take_while(|it| lstrip(it).starts_with("//")).any(|it| {
        lstrip(it).strip_prefix("// asks blaze: ").and_then(|rest| rest.chars().next()).is_some_and(|c| !is_space(c))
    })
}

fn contains_rustcsites_keyword(text: &str) -> bool {
    let mut bytes = text.as_bytes();
    while let Some((&first, rest)) = bytes.split_first() {
        let starts = |word: &[u8]| bytes.get(..word.len()).is_some_and(|s| s.eq_ignore_ascii_case(word));
        let found = match first {
            b'r' | b'R' => starts(b"rustc") || starts(b"rustup") || starts(b"rustdoc"),
            b'c' | b'C' => starts(b"cargo"),
            b'm' | b'M' => starts(b"metadatacommand"),
            _ => false,
        };
        if found {
            return true;
        }
        bytes = rest;
    }
    false
}

fn scan_rustcsites_text(text: &str, place: &Regex) -> (Vec<usize>, Vec<usize>) {
    if !contains_rustcsites_keyword(text) {
        return (Vec::new(), Vec::new());
    }
    let raw_lines: Vec<&str> = text.split('\n').collect();
    let (mut lines, mut asked) = (Vec::new(), Vec::new());
    for (idx, line) in blank_multiline_raw(text).split('\n').enumerate() {
        if !contains_rustcsites_keyword(line) {
            continue;
        }
        let cleaned = if line.contains("CARGO_BIN_EXE_") {
            std::borrow::Cow::Owned(line.replace("CARGO_BIN_EXE_", ""))
        } else {
            std::borrow::Cow::Borrowed(line)
        };
        if !place.is_match(&cleaned) {
            continue;
        }
        if asks_blaze(&raw_lines, idx) { asked.push(idx + 1) } else { lines.push(idx + 1) }
    }
    (lines, asked)
}

fn check_rustcsites_results(_root: &Path, _write: bool, found: &[(String, Vec<usize>)], asks: &[(String, Vec<usize>)]) -> bool {
    let joined = |ls: &[usize]| ls.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
    for (path, lines) in asks {
        println!("{path}: {} place(s) ask blaze as `rustc`, not rustc (lines {})", lines.len(), joined(lines));
    }
    let total = found.iter().try_fold(0usize, |sum, (_, ls)| sum.checked_add(ls.len()))
        .unwrap_or_else(|| fail(SCRIPT, "rustcsites count overflow"));
    if total > 0 {
        for (path, lines) in found {
            println!("NEW: {path}: {} places, held at hard zero (lines {})", lines.len(), joined(lines));
        }
        println!("a place starts rustc, rustdoc, cargo or rustup: docs/no-rustc.md says why that is refused (held at hard zero)");
        return false;
    }
    println!("0 places start rustc, rustdoc, cargo or rustup, held at hard zero");
    true
}

// ---- single-pass parallel multi-suite engine -----------------------------------------------

#[derive(Clone, Copy)]
struct ScanPlan {
    spec_mask: u16,
    want_fmt: bool,
    want_magic: bool,
    want_rustcsites: bool,
}

impl ScanPlan {
    fn for_suite(suite: &str) -> ScanPlan {
        let mut spec_mask = 0u16;
        for (i, spec) in SPECS.iter().enumerate() {
            let want = match suite {
                "all" => true,
                "discarded" => spec.suite == Suite::Discarded,
                "spelling" => spec.suite == Suite::Spelling,
                "casts" => spec.suite == Suite::Casts,
                "clones" => spec.suite == Suite::Clones,
                "stops" => spec.suite == Suite::Stops,
                "recursion" => spec.suite == Suite::Recursion,
                _ => false,
            };
            if want {
                spec_mask |= 1u16 << i;
            }
        }
        ScanPlan {
            spec_mask,
            want_fmt: suite == "all" || suite == "fmt",
            want_magic: suite == "all" || suite == "magic",
            want_rustcsites: suite == "all" || suite == "rustcsites",
        }
    }

    fn wants_spec(&self, idx: usize) -> bool {
        (self.spec_mask & (1u16 << idx)) != 0
    }

    fn wants_non_test_walk(&self) -> bool {
        self.want_fmt || (self.spec_mask & ((1 << 0) | (1 << 1) | (1 << 2) | (1 << 5) | (1 << 6) | (1 << 7) | (1 << 8))) != 0
    }

    fn wants_all_dirs_walk(&self) -> bool {
        self.want_fmt || self.wants_spec(5) || self.wants_spec(6)
    }
}

fn spec_index_for_rule(rule: Rule) -> Option<usize> {
    SPECS.iter().position(|spec| spec.rule == rule)
}

#[derive(Default)]
struct FileScanResult {
    whole_test: bool,
    mods: Vec<(String, bool)>,
    spec_hits: [Vec<(usize, String)>; 9],
    fmt_hits: Vec<(usize, CoreFmtKind)>,
    magic_hits: Vec<(Vec<u8>, usize)>,
    rustcsites_found: Vec<usize>,
    rustcsites_asks: Vec<usize>,
}

struct TreeScan {
    specs: [Counts<String>; 9],
    fmt: BTreeMap<String, Vec<FmtSite>>,
    magic: BTreeMap<Vec<u8>, Vec<(String, usize)>>,
    rustcsites_found: Vec<(String, Vec<usize>)>,
    rustcsites_asks: Vec<(String, Vec<usize>)>,
}

fn propagate_skipped(mut skipped: BTreeSet<String>, children: &BTreeMap<String, Vec<String>>) -> BTreeSet<String> {
    let mut todo: Vec<String> = skipped.iter().cloned().collect();
    while let Some(path) = todo.pop() {
        for child in children.get(&path).into_iter().flatten() {
            if skipped.insert(child.clone()) {
                todo.push(child.clone());
            }
        }
    }
    skipped
}

fn is_harness_vendor(parts: &[String]) -> bool {
    matches!(parts, [a, b, c, ..] if a == "crates" && b == "harness" && c == "vendor")
}

/// A deleted compiler crate is absent from COMPILER at the head. Recover its
/// membership from the archived spelling rows so moved files are scanned on
/// both sides. Only the source scan uses these names, never their counts.
fn scan_base(root: &Path, tests: &Tests, plan: ScanPlan) -> TreeScan {
    let plan = ScanPlan { want_magic: false, want_rustcsites: false, ..plan };
    let [_, spelling, ..] = &SPECS;
    let list = spelling.policy.list;
    if !plan.wants_spec(1) || !root.join(list).try_exists().unwrap_or_else(|e| fail(SCRIPT, &format!("archived {list}: {e}"))) {
        return scan_tree(root, tests, plan, COMPILER);
    }
    let text = read_text(&root.join(list)).unwrap_or_else(|| fail(SCRIPT, &format!("cannot read archived {list}")));
    let rows = ratchet::parse_rows(list, &text).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let compilers: Vec<&str> = COMPILER.iter().copied().chain(rows.keys().map(String::as_str)).collect();
    scan_tree(root, tests, plan, &compilers)
}

fn scan_tree(root: &Path, tests: &Tests, plan: ScanPlan, compilers: &[&str]) -> TreeScan {
    let members = Workspaces::load(SCRIPT, root);
    let all_files = walk::rust_files(root, |_| false);
    let n = all_files.len();
    let is_member: Vec<bool> = all_files.iter().map(|parts| parts.len() < 2 || members.holds_file(parts)).collect();
    let is_bstd: Vec<bool> = if plan.wants_spec(4) {
        let mut manifests = BTreeMap::new();
        let mut bstd_cache: BTreeMap<String, bool> = BTreeMap::new();
        all_files
            .iter()
            .zip(&is_member)
            .map(|(parts, &member)| {
                if !member || parts.len() < 2 {
                    return false;
                }
                let Some(dir) = ratchet::crate_dir_of(root, parts, &mut manifests) else { return false };
                *bstd_cache.entry(dir.clone()).or_insert_with(|| manifest_on_bstd(root, &dir))
            })
            .collect()
    } else {
        vec![false; n]
    };

    let want_tests = plan.wants_non_test_walk();
    let want_all_dirs = plan.wants_all_dirs_walk();
    let place = plan.want_rustcsites.then(rustcsites_regex);

    let workers = std::thread::available_parallelism().map_or(4, |p| p.get()).clamp(1, 4).min(n.max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut slots: Vec<Option<FileScanResult>> = (0..n).map(|_| None).collect();
    let slots_mutex = std::sync::Mutex::new(&mut slots);

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let all_files_ref = &all_files;
            let is_member_ref = &is_member;
            let is_bstd_ref = &is_bstd;
            let next_ref = &next;
            let slots_ref = &slots_mutex;
            let place_ref = place;
            let handle = std::thread::Builder::new().spawn_scoped(scope, move || {
                let heap = blaze_own::Heap::process();
                let alloc = heap.alloc();
                let mut scratch = Scratch::new_in(alloc);
                let mut out = Findings::new_in(alloc);
                let empty_variants = Variants::new_in(alloc);
                let mut local: Vec<(usize, FileScanResult)> = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(parts) = all_files_ref.get(idx) else { break };
                    let Some((&in_member, &on_bstd)) = is_member_ref.get(idx).zip(is_bstd_ref.get(idx)) else {
                        fail(SCRIPT, "missing file membership flags");
                    };
                    let need_magic = plan.want_magic && !is_magic_test_path(parts);
                    let need_rustcsites = plan.want_rustcsites && !is_harness_vendor(parts);
                    let need_member_or_all = want_all_dirs || (in_member && (want_tests || plan.wants_spec(3) || (plan.wants_spec(4) && on_bstd)));
                    if !need_magic && !need_rustcsites && !need_member_or_all {
                        continue;
                    }
                    let full = parts.iter().fold(root.to_path_buf(), |p, part| p.join(part));
                    let bytes = match std::fs::read(&full) {
                        Ok(b) => b,
                        Err(e) => fail(SCRIPT, &blaze_script::os_error(&e, &full.to_string_lossy())),
                    };
                    let raw = match String::from_utf8(bytes) {
                        Ok(s) => s,
                        Err(e) => {
                            if need_rustcsites {
                                fail(SCRIPT, &format!("{} is not UTF-8", full.display()));
                            }
                            String::from_utf8_lossy(e.as_bytes()).into_owned()
                        }
                    };
                    let text = universal_newlines(raw);
                    let mut cursor = LineCursor::new(&text);
                    let mut res = FileScanResult::default();

                    let file_tests = if want_tests && (want_all_dirs || in_member) {
                        let ft = tests.of(&text);
                        res.whole_test = ft.whole;
                        res.mods = ft.mods.clone();
                        Some(ft)
                    } else {
                        None
                    };
                    let is_test_file = ratchet::test_path(parts) || res.whole_test;

                    let [discarded, spelling, host, shadowed, asserts, casts, clones, stops, recursion] = &SPECS;
                    let mut rules = RuleSet::only(&[]);
                    let mut any_marks = false;
                    if !is_test_file {
                        if plan.wants_spec(0) && in_member {
                            rules = rules.with(discarded.rule);
                        }
                        if plan.wants_spec(1) && in_member && held_file(parts, false, compilers) {
                            rules = rules.with(spelling.rule);
                            any_marks = true;
                        }
                        if plan.wants_spec(2) && in_member && held_file(parts, true, compilers) {
                            rules = rules.with(host.rule);
                            any_marks = true;
                        }
                        if plan.wants_spec(5) {
                            rules = rules.with(casts.rule);
                        }
                        if plan.wants_spec(6) {
                            rules = rules.with(clones.rule);
                        }
                        if plan.wants_spec(7) && in_member {
                            rules = rules.with(stops.rule);
                        }
                        if plan.wants_spec(8) && in_member {
                            rules = rules.with(recursion.rule);
                        }
                    }
                    if plan.wants_spec(3) && in_member && parts.len() >= 2 {
                        rules = rules.with(shadowed.rule);
                        any_marks = true;
                    }
                    if plan.wants_spec(4) && in_member && on_bstd && parts.len() >= 2 {
                        rules = rules.with(asserts.rule);
                        any_marks = true;
                    }

                    if !rules.is_empty() {
                        out.clear();
                        let base_scope = Scope::file(TestBits::NONE, false, false);
                        let scope = if any_marks { RootMarks::read(&text).scope(base_scope) } else { base_scope };
                        let unit = Unit { text: &text, holes: &[], scope };
                        if let Err(error) = lint_in_with(&rules, &unit, &empty_variants, 0, &mut scratch, &mut out) {
                            fail(SCRIPT, &format!("blaze-lint refused a file: {error:?}"));
                        }
                        if !out.list.is_empty() {
                            for f in out.list.iter() {
                                let Some(sidx) = spec_index_for_rule(f.template.rule()) else { continue };
                                let (line, snippet) = cursor.site(f.range);
                                let non_test_spec = !matches!(sidx, 3 | 4);
                                if non_test_spec
                                    && file_tests.as_ref().is_some_and(|ft| ft.test.get(line - 1).copied().unwrap_or(false))
                                {
                                    continue;
                                }
                                let kind = kind_of(f.template, out.args_of(f)).unwrap_or_else(|| f.template.kind());
                                let detail = format!("{kind} `{snippet}`");
                                res.spec_hits.get_mut(sidx)
                                    .unwrap_or_else(|| fail(SCRIPT, "invalid lint rule index"))
                                    .push((line, detail));
                            }
                        }
                    }

                    if plan.want_fmt && !is_test_file && !is_fmt_bridge(parts) {
                        for (line, kind) in fmt_sites(&text, alloc) {
                            if file_tests.as_ref().is_some_and(|ft| ft.test.get(line - 1).copied().unwrap_or(false))
                            {
                                continue;
                            }
                            res.fmt_hits.push((line, kind));
                        }
                    }

                    if need_magic {
                        let scanned = magic::scan(&text, alloc);
                        if !scanned.hits.is_empty() {
                            for &hit in scanned.hits.iter() {
                                let line = cursor.line_of(hit.byte);
                                res.magic_hits.push((scanned.bytes_of(hit).to_vec(), line));
                            }
                        }
                    }

                    if let Some(re) = place_ref.filter(|_| need_rustcsites) {
                        let (found_lines, asked_lines) = scan_rustcsites_text(&text, re);
                        res.rustcsites_found = found_lines;
                        res.rustcsites_asks = asked_lines;
                    }

                    local.push((idx, res));
                }
                let mut guard = slots_ref.lock().unwrap_or_else(|e| fail(SCRIPT, &format!("scan results: {e}")));
                for (idx, res) in local {
                    *guard.get_mut(idx).unwrap_or_else(|| fail(SCRIPT, "invalid scan result index")) = Some(res);
                }
            }).unwrap_or_else(|e| fail(SCRIPT, &format!("starting scan worker: {e}")));
            handles.push(handle);
        }
        for handle in handles {
            if handle.join().is_err() {
                fail(SCRIPT, "lint scan worker panicked");
            }
        }
    });

    // Phase 2: build module-skip sets & group hits in exact deterministic sorted file order.
    let paths: Vec<String> = all_files.iter().map(|p| p.join("/")).collect();
    let known_all: BTreeSet<String> = paths.iter().cloned().collect();
    let known_members: BTreeSet<String> = paths.iter().zip(&is_member).filter(|(_, member)| **member).map(|(p, _)| p.clone()).collect();

    let mut children_all: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut children_members: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut init_all: BTreeSet<String> = BTreeSet::new();
    let mut init_fmt: BTreeSet<String> = BTreeSet::new();
    let mut init_members: BTreeSet<String> = BTreeSet::new();
    let mut init_comp: BTreeSet<String> = BTreeSet::new();
    let mut init_comp_eng: BTreeSet<String> = BTreeSet::new();

    if want_tests {
        for ((parts, path), (slot, &member)) in all_files.iter().zip(&paths).zip(slots.iter().zip(&is_member)) {
            let Some(res) = slot else { continue };
            let base_skip = ratchet::test_path(parts) || res.whole_test;
            if want_all_dirs {
                if base_skip {
                    init_all.insert(path.clone());
                    init_fmt.insert(path.clone());
                } else if is_fmt_bridge(parts) {
                    init_fmt.insert(path.clone());
                }
                for (name, in_test) in &res.mods {
                    for child in ratchet::module_files(parts, name) {
                        if !known_all.contains(&child) {
                            continue;
                        }
                        if *in_test {
                            init_all.insert(child.clone());
                            init_fmt.insert(child.clone());
                        }
                        children_all.entry(path.clone()).or_default().push(child);
                    }
                }
            }
            if member {
                if base_skip {
                    init_members.insert(path.clone());
                    init_comp.insert(path.clone());
                    init_comp_eng.insert(path.clone());
                } else {
                    if !held_file(parts, false, compilers) {
                        init_comp.insert(path.clone());
                    }
                    if !held_file(parts, true, compilers) {
                        init_comp_eng.insert(path.clone());
                    }
                }
                for (name, in_test) in &res.mods {
                    for child in ratchet::module_files(parts, name) {
                        if !known_members.contains(&child) {
                            continue;
                        }
                        if *in_test {
                            init_members.insert(child.clone());
                            init_comp.insert(child.clone());
                            init_comp_eng.insert(child.clone());
                        }
                        children_members.entry(path.clone()).or_default().push(child);
                    }
                }
            }
        }
    }

    let skip_all = if want_all_dirs { propagate_skipped(init_all, &children_all) } else { BTreeSet::new() };
    let skip_fmt = if plan.want_fmt { propagate_skipped(init_fmt, &children_all) } else { BTreeSet::new() };
    let skip_members = if want_tests { propagate_skipped(init_members, &children_members) } else { BTreeSet::new() };
    let skip_comp = if plan.wants_spec(1) { propagate_skipped(init_comp, &children_members) } else { BTreeSet::new() };
    let skip_comp_eng = if plan.wants_spec(2) { propagate_skipped(init_comp_eng, &children_members) } else { BTreeSet::new() };

    let mut specs: [Counts<String>; 9] = Default::default();
    let mut fmt_counts: BTreeMap<String, Vec<FmtSite>> = BTreeMap::new();
    let mut magic_found: BTreeMap<Vec<u8>, Vec<(String, usize)>> = BTreeMap::new();
    let mut rustcsites_found: Vec<(String, Vec<usize>)> = Vec::new();
    let mut rustcsites_asks: Vec<(String, Vec<usize>)> = Vec::new();

    let mut manifests: BTreeMap<Vec<String>, bool> = BTreeMap::new();
    let mut pkg_cache: BTreeMap<Vec<String>, Option<String>> = BTreeMap::new();

    for ((parts, path), slot) in all_files.iter().zip(&paths).zip(slots) {
        let Some(res) = slot else { continue };
        for ((spec, counts), hits) in SPECS.iter().zip(&mut specs).zip(res.spec_hits) {
            if hits.is_empty() {
                continue;
            }
            let is_skipped = match spec.held {
                Held::MembersNonTest => skip_members.contains(path),
                Held::AllDirsNonTest => skip_all.contains(path),
                Held::Compiler => skip_comp.contains(path),
                Held::CompilerAndEngine => skip_comp_eng.contains(path),
                Held::Everywhere | Held::OnBstd => false,
            };
            if is_skipped {
                continue;
            }
            let krate = match spec.held {
                Held::Everywhere | Held::OnBstd => ratchet::package_of(root, parts, &mut pkg_cache),
                Held::MembersNonTest | Held::AllDirsNonTest | Held::Compiler | Held::CompilerAndEngine => ratchet::crate_of(root, parts, &mut manifests),
            };
            let row = counts.entry(krate).or_default();
            row.extend(hits.into_iter().map(|(line, what)| Hit { path: path.clone(), line, what }));
        }
        if !res.fmt_hits.is_empty() && !skip_fmt.contains(path) {
            let krate = ratchet::crate_of(root, parts, &mut manifests);
            fmt_counts
                .entry(krate)
                .or_default()
                .extend(res.fmt_hits.into_iter().map(|(line, what)| Hit { path: path.clone(), line, what }));
        }
        for (bytes, line) in res.magic_hits {
            magic_found.entry(bytes).or_default().push((path.clone(), line));
        }
        if !res.rustcsites_found.is_empty() {
            rustcsites_found.push((path.clone(), res.rustcsites_found));
        }
        if !res.rustcsites_asks.is_empty() {
            rustcsites_asks.push((path.clone(), res.rustcsites_asks));
        }
    }

    for (spec, counts) in SPECS.iter().zip(&mut specs) {
        if matches!(spec.held, Held::Compiler | Held::CompilerAndEngine) {
            let engine = matches!(spec.held, Held::CompilerAndEngine);
            counts.retain(|krate, _| {
                let leaf = krate.rsplit('/').next().unwrap_or(krate);
                compilers.contains(&leaf) || (engine && leaf == "blaze-cli")
            });
        }
    }

    TreeScan { specs, fmt: fmt_counts, magic: magic_found, rustcsites_found, rustcsites_asks }
}

fn check_spec_counts(
    spec: &LintSpec,
    spec_idx: usize,
    counts: &Counts<String>,
    root: &Path,
    write: bool,
    base: Option<&str>,
    since: Option<&ratchet::Since>,
    base_scan: &mut Option<TreeScan>,
    tests: &Tests,
    plan: ScanPlan,
) -> bool {
    let total = counts.values().try_fold(0usize, |sum, sites| sum.checked_add(sites.len()))
        .unwrap_or_else(|| fail(SCRIPT, "lint count overflow"));
    let summary = format!("{total} {} ({}), in {} crates", spec.policy.noun, spec.rule.name(), counts.len());
    if spec.hard_zero {
        if total == 0 {
            println!("{SCRIPT}: 0 {} ({}), held at hard zero", spec.policy.noun, spec.rule.name());
            return true;
        }
        for (krate, sites) in counts {
            let preview = sites.iter().take(5).map(named).collect::<Vec<_>>().join(", ");
            eprintln!(
                "{SCRIPT}: `{krate}` has {} {} ({}), held at hard zero (e.g. {preview}): {} ({})",
                sites.len(),
                spec.policy.noun,
                spec.rule.name(),
                spec.policy.instead,
                spec.policy.rule
            );
        }
        return false;
    }
    let text = ratchet::render(spec.header, counts, spec.policy.at_zero);
    if write {
        if let Err(e) = atomic::write(&root.join(spec.policy.list), text.as_bytes()) {
            fail(SCRIPT, &format!("{} is not written: {e}", spec.policy.list));
        }
        println!("{SCRIPT}: wrote {}: {summary}", spec.policy.list);
        return true;
    }
    let Some(listed) = read_text(&root.join(spec.policy.list)) else {
        fail(SCRIPT, &format!("{} could not be read", spec.policy.list));
    };
    let rows = ratchet::parse_rows(spec.policy.list, &listed).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let (base_rows, moves) = match base {
        Some(b) => {
            let base_rows = base_rows_only(root, b, spec.policy.list);
            let moves = match (&base_rows, since) {
                (Some(_), Some(s)) => ratchet::moves_since(root, b, s, &ratchet::by_file(counts, |_| 0), |at| {
                    let bs = base_scan.get_or_insert_with(|| scan_base(at, tests, plan));
                    let counts = bs.specs.get(spec_idx).unwrap_or_else(|| fail(SCRIPT, "invalid base scan rule index"));
                    ratchet::by_file(counts, |_| 0)
                })
                .unwrap_or_else(|e| fail(SCRIPT, &e.to_string())),
                (None, _) | (Some(_), None) => Moves::none(),
            };
            (base_rows, moves)
        }
        None => (None, Moves::none()),
    };
    let added = since.map(|it| &it.added);
    let mut wrong = if spec.new_crate_at_count {
        clones_problems(&spec.policy, counts, &rows, base_rows.as_ref(), added, &moves)
    } else {
        ratchet::problems(&spec.policy, counts, &rows, base_rows.as_ref(), added, &moves, named)
    };
    if wrong.is_empty() && listed != text {
        wrong.push(format!("{} is not as command `write` writes it: run it", spec.policy.list));
    }
    if !wrong.is_empty() {
        for w in &wrong {
            eprintln!("{SCRIPT}: {w}");
        }
        return false;
    }
    println!("{SCRIPT}: {summary}, each crate at its row in {}", spec.policy.list);
    true
}

fn base_table(root: &Path, base: &str, list: &str) -> Option<String> {
    base_list::read(root, base, list).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()))
}

fn base_rows_only(root: &Path, base: &str, list: &str) -> Option<BTreeMap<String, usize>> {
    let text = base_table(root, base, list)?;
    Some(ratchet::parse_rows(list, &text).unwrap_or_else(|e| fail(SCRIPT, &format!("at base {base}: {e}"))))
}

fn check_fmt_counts(
    counts: &BTreeMap<String, Vec<FmtSite>>,
    root: &Path,
    write: bool,
    base: Option<&str>,
    since: Option<&ratchet::Since>,
    base_scan: &mut Option<TreeScan>,
    tests: &Tests,
    plan: ScanPlan,
) -> bool {
    let text = fmt_render(counts);
    let mut totals = [0usize; 5];
    for sites in counts.values() {
        for (sum, n) in totals.iter_mut().zip(fmt_tally(sites)) {
            *sum = sum.checked_add(n).unwrap_or_else(|| fail(SCRIPT, "format site count overflow"));
        }
    }
    let [d, di, dd, m, p] = totals;
    let summary = format!(
        "{d} `impl Display`, {di} `impl Debug`, {dd} `derive(Debug)`, {m} format macros and {p} `core::fmt` paths, outside tests, in {} crates",
        counts.len()
    );
    if write {
        if let Err(e) = atomic::write(&root.join(FMT_LIST), text.as_bytes()) {
            fail(SCRIPT, &format!("{FMT_LIST} is not written: {e}"));
        }
        println!("{SCRIPT}: wrote {FMT_LIST}: {summary}");
        return true;
    }
    let Some(listed) = read_text(&root.join(FMT_LIST)) else {
        fail(SCRIPT, &format!("{FMT_LIST} could not be read"));
    };
    let rows = fmt_parse_rows(&listed).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let (base_rows, moves) = match base {
        Some(b) => {
            let br = base_table(root, b, FMT_LIST)
                .map(|text| fmt_parse_rows(&text).unwrap_or_else(|e| fail(SCRIPT, &format!("at base {b}: {e}"))));
            let moves = match (&br, since) {
                (Some(_), Some(s)) => ratchet::moves_since(root, b, s, &ratchet::by_file(counts, |it| it.column()), |at| {
                    let bs = base_scan.get_or_insert_with(|| scan_base(at, tests, plan));
                    ratchet::by_file(&bs.fmt, |it| it.column())
                })
                .unwrap_or_else(|e| fail(SCRIPT, &e.to_string())),
                (None, _) | (Some(_), None) => Moves::none(),
            };
            (br, moves)
        }
        None => (None, Moves::none()),
    };
    let mut wrong = fmt_problems(counts, &rows, base_rows.as_ref(), since.map(|it| &it.added), &moves);
    if wrong.is_empty() && listed != text {
        wrong.push(format!("{FMT_LIST} is not as command `write` writes it: run it"));
    }
    if !wrong.is_empty() {
        for w in &wrong {
            eprintln!("{SCRIPT}: {w}");
        }
        return false;
    }
    println!("{SCRIPT}: {summary}, each crate at its row in {FMT_LIST}");
    true
}

fn check_magic_found(found: &BTreeMap<Vec<u8>, Vec<(String, usize)>>) -> bool {
    let mut problems = Vec::new();
    for (bytes, sites) in found {
        if sites.len() >= 2 {
            let where_ = sites.iter().map(|(p, l)| format!("{p}:{l}")).collect::<Vec<_>>().join(", ");
            problems.push(format!(
                "magic {} appears in {} non-test files ({where_}): define ONE `pub const` in its owning crate and import it everywhere else",
                format_magic(bytes),
                sites.len()
            ));
        }
    }
    for problem in &problems {
        println!("{SCRIPT}: {problem}");
    }
    if !problems.is_empty() {
        return false;
    }
    println!("{SCRIPT}: magic: {} unique magic headers, 0 cross-file duplicates", found.len());
    true
}

// ---- driver --------------------------------------------------------------------------------

fn main_with(tests: &Tests, it: &Args, alloc: Alloc<'_>) {
    let (root, base) = checkout::resolve(SCRIPT, &it.root, it.base.as_deref());
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    if it.command == "findings" {
        emit_findings(&it.suite, &root, tests, alloc);
        return;
    }
    let write = it.command == "write";
    let base = base.as_deref();
    let plan = ScanPlan::for_suite(&it.suite);
    let scan = scan_tree(&root, tests, plan, COMPILER);

    let since = base
        .filter(|_| !write && (plan.spec_mask != 0 || plan.want_fmt))
        .map(|b| ratchet::since(&root, b).unwrap_or_else(|e| fail(SCRIPT, &e.to_string())));
    let mut base_scan: Option<TreeScan> = None;

    let mut failed: Vec<&'static str> = Vec::new();
    for (idx, (spec, counts)) in SPECS.iter().zip(&scan.specs).enumerate() {
        if plan.wants_spec(idx)
            && !check_spec_counts(spec, idx, counts, &root, write, base, since.as_ref(), &mut base_scan, tests, plan)
        {
            failed.push(spec.rule.name());
        }
    }
    if plan.want_fmt && !check_fmt_counts(&scan.fmt, &root, write, base, since.as_ref(), &mut base_scan, tests, plan) {
        failed.push("fmt");
    }
    if plan.want_magic && !check_magic_found(&scan.magic) {
        failed.push("magic");
    }
    if plan.want_rustcsites && !check_rustcsites_results(&root, write, &scan.rustcsites_found, &scan.rustcsites_asks) {
        failed.push("rustcsites");
    }
    if !failed.is_empty() {
        fail(SCRIPT, &format!("{} suite(s) failed: {}", failed.len(), failed.join(", ")));
    }
}

// ---- selftest ------------------------------------------------------------------------------

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

const DISCARDED_FIXTURE: &str = r#"fn a() { let m = fs.stat(p).ok(); }
fn b() -> Result<u8, E> { r.ok().ok_or(E::Gone) }
fn c() -> Option<usize> { v.binary_search(&k).ok() }
fn d() { let _ = fs.remove(p); }
fn e() -> Result<(), E> { fs.remove(p)?; Ok(()) }
fn f() -> u8 { match r { Ok(v) => v, Err(_) => 0 } }
fn g() -> u8 { match r { Ok(v) => v, Err(_) => panic!("no") } }
fn h(len: usize) -> u32 { u32::try_from(len).unwrap_or(u32::MAX) }
#[test]
fn t() { let m = fs.stat(p).ok(); }
"#;

const DISCARDED_FIXTURE_LINES: [usize; 4] = [1, 4, 6, 8];

fn selftest(tests: &Tests, alloc: Alloc<'_>) {
    // 1. DiscardedError + AT_ZERO ratchet enforcement.
    let [disc, spelling_spec, ..] = &SPECS;
    let lines: Vec<usize> = sites(Rule::DiscardedError, DISCARDED_FIXTURE, false, alloc).into_iter().map(|it| it.0).collect();
    expect(lines == DISCARDED_FIXTURE_LINES, &format!("discarded fixture sites: {lines:?}, wanted {DISCARDED_FIXTURE_LINES:?}"));
    expect(
        !sites(Rule::DiscardedError, &DISCARDED_FIXTURE.replace("p).ok();", "p)?;"), false, alloc).iter().any(|it| it.0 == 1),
        "`?` in place of `.ok()` is no site",
    );

    let tmp = TempDir::new("lint-ratchet-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let write_fixture = |root: &Path, path: &str, text: &str| {
        let full = root.join(path);
        let made = full.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&full, text));
        made.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("{path} is not written: {e}")));
    };
    let put = |path: &str, text: &str| write_fixture(tmp.path(), path, text);
    put("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    put("crates/a/Cargo.toml", "[package]\nname = \"a\"\n");
    put("crates/a/src/lib.rs", DISCARDED_FIXTURE);
    put("crates/a/tests/it.rs", "fn r() { let _ = g(); }\n");
    put("crates/blaze-cas/Cargo.toml", "[package]\nname = \"blaze-cas\"\n");
    put("crates/blaze-cas/src/lib.rs", "fn s() { let t = clock.now().ok(); }\n");
    let counts = count(disc, tmp.path(), tests, alloc);
    let single = scan_tree(tmp.path(), tests, ScanPlan::for_suite("all"), COMPILER);
    expect(single.specs.first() == Some(&counts), "single-pass scan_tree matches legacy single-suite count for discarded");
    let at = |krate: &str| counts.get(krate).map(|it| it.iter().map(|h| h.line).collect::<Vec<usize>>()).unwrap_or_default();
    expect(at("a") == DISCARDED_FIXTURE_LINES && at("blaze-cas") == [1], &format!("the tree's sites: {counts:?}"));
    let rows = ratchet::parse_rows(disc.policy.list, &ratchet::render(disc.header, &counts, &DISCARDED_AT_ZERO))
        .unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    expect(rows == BTreeMap::from([("a".to_owned(), 4)]), &format!("rows: {rows:?}"));
    let said = ratchet::problems(&disc.policy, &counts, &rows, Some(&rows), None, &Moves::none(), named);
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("`blaze-cas` is held at 0") && msg.contains("crates/blaze-cas/src/lib.rs:1 ok")),
        &format!("zero crate named: {said:?}"),
    );
    for failed in ratchet::move_cases(&disc.policy, "f".to_owned()) {
        expect(false, &failed);
    }

    // 2. Spelling/identity rules + file marks + held_file nesting.
    let spelled = "fn a(name: &str) -> bool { name == \"format_args\" }\n";
    expect(sites(Rule::PathBySpelling, spelled, true, alloc).len() == 1, "path-by-spelling fires");
    expect(sites(Rule::PathBySpelling, &format!("#![blaze::spelling_table = \"names\"]\n{spelled}"), true, alloc).is_empty(), "spelling_table mark silences");
    put("crates/a/src/lib.rs", spelled);
    put(spelling_spec.policy.list, "a\t1\n");
    let spelling = ScanPlan::for_suite("spelling");
    let archived = scan_base(tmp.path(), tests, spelling);
    let current = scan_tree(tmp.path(), tests, spelling, COMPILER);
    expect(archived.specs.get(1).and_then(|rows| rows.get("a")).map(Vec::len) == Some(1), "retired compiler counted at base");
    expect(current.specs.get(1).is_some_and(|rows| !rows.contains_key("a")), "archived membership does not affect the current scan");
    let host = "fn b() -> bool { cfg!(target_os = \"macos\") }\n";
    expect(sites(Rule::HostTargetFact, host, true, alloc).len() == 1, "host-target-fact fires");
    expect(sites(Rule::HostTargetFact, &format!("#![blaze::host_glue]\n{host}"), true, alloc).is_empty(), "host_glue silences");
    expect(sites(Rule::CapabilityShadowed, "fn c(a: Alloc<'_>, ops: &[(u8, u8)]) { for &(a, b) in ops {} }\n", true, alloc).len() == 1, "capability-shadowed fires");
    expect(sites(Rule::CoreAssertEq, "#[test]\nfn d() { assert_eq!(1, 1); bstd::test::assert_eq!(1, 1); }\n", true, alloc).len() == 1, "core-assert-eq fires");
    expect(held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "engine_export.rs".into()], true, COMPILER), "engine module held");
    expect(!held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "main.rs".into()], true, COMPILER), "main.rs not held");

    // 3. Casts, Clones, Stops, Recursion via blaze-lint.
    expect(sites(Rule::Casts, "use a::b as u8;\nfn f(x: u64) -> u32 { x as u32 }\n", false, alloc).len() == 1, "Rule::Casts fires on as u32, skips use");
    expect(sites(Rule::Clones, "fn f(x: &S) -> S { x.clone() }\n", false, alloc).len() == 1, "Rule::Clones fires on .clone()");
    expect(sites(Rule::Stops, "fn f(v: &[u8], i: usize) -> u8 { v[i] + Some(1).unwrap() }\n", false, alloc).len() == 2, "Rule::Stops fires on index + unwrap");
    expect(sites(Rule::Recursion, "fn fact(n: u32) -> u32 { if n == 0 { 1 } else { fact(n - 1) } }\n", false, alloc).len() == 1, "Rule::Recursion fires on direct recursion");
    expect(
        sites(Rule::Recursion, "// recursion: calls another impl\nfn fact(n: u32) -> u32 { fact(n - 1) }\n", false, alloc).is_empty(),
        "Rule::Recursion honors mark",
    );

    // 4. Fmt 5-column scanner & bridge exemption.
    let fmt_src = "use core::fmt;\n#[derive(Debug)]\nstruct A;\nimpl fmt::Display for A { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, \"a\") } }\n";
    let fhits = fmt_sites(fmt_src, alloc);
    expect(
        fhits.iter().any(|(_, k)| *k == CoreFmtKind::Display)
            && fhits.iter().any(|(_, k)| *k == CoreFmtKind::DebugDerive)
            && fhits.iter().any(|(_, k)| *k == CoreFmtKind::Macro)
            && fhits.iter().any(|(_, k)| *k == CoreFmtKind::FmtPath),
        &format!("fmt sites: {fhits:?}"),
    );
    expect(is_fmt_bridge(&["crates".into(), "blaze-text".into(), "src".into(), "adapt.rs".into()]), "adapt.rs is bridge");
    expect(!is_fmt_bridge(&["crates".into(), "blaze-text".into(), "src".into(), "adapter.rs".into()]), "adapter.rs is not bridge");

    // 5. Magic cross-file collision detection (clean + planted duplicate).
    let mtmp = TempDir::new("lint-ratchet-magic-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let mroot = mtmp.path();
    write_fixture(mroot, "crates/a/src/lib.rs", "pub const M: [u8; 4] = *b\"BZAA\";\n");
    write_fixture(mroot, "crates/b/src/lib.rs", "pub const N: [u8; 4] = *b\"BZBB\";\n");
    let (mc, mp) = check_magic_tree(mroot, alloc);
    expect(mc == 2 && mp.is_empty(), &format!("magic clean: count={mc}, problems={mp:?}"));
    write_fixture(mroot, "crates/b/src/lib.rs", "pub const N: [u8; 4] = *b\"BZAA\";\n");
    let (_, mp2) = check_magic_tree(mroot, alloc);
    expect(matches!(mp2.as_slice(), [msg] if msg.contains("b\"BZAA\"")), &format!("magic collision caught: {mp2:?}"));

    // 6. Rustcsites raw-string blanking & `asks blaze:` comment.
    expect(blank_multiline_raw("let a = r#\"x\ncargo\"#;") == "let a = r#\" \n     \"#;", "multiline raw string blanked");
    expect(rustcsites_regex().is_match("Command::new(\"CARGO\")"), "rustcsites regex matches Command::new(CARGO)");
    expect(!rustcsites_regex().is_match(&"Command::new(env!(\"CARGO_BIN_EXE_blaze\"))".replace("CARGO_BIN_EXE_", "")), "CARGO_BIN_EXE_blaze ignored");
    expect(asks_blaze(&["    // asks blaze: its rustc", "x"], 1), "asks blaze comment recognized");

    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let tests = Tests::new(SCRIPT);
    let heap = blaze_own::Heap::process();
    match args {
        [one] if one == "selftest" => selftest(&tests, heap.alloc()),
        [one] => main_with(&tests, &input::parse::<Args>(one, SCRIPT), heap.alloc()),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))))
        .collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::{SCRIPT, Tests, selftest};

    #[test]
    fn the_selftest_holds() {
        selftest(&Tests::new(SCRIPT), blaze_own::testing::heap().alloc());
    }
}
