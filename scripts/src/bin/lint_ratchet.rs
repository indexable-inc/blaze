//! lint_ratchet: single unified gate ratchet runner over `crates/blaze-lint` rules.
//!
//! Absorbs the former standalone `discarded.rs` and `spelling.rs` scripts into one data-driven
//! runner over `blaze_lint::lint` and `blaze_script::ratchet`:
//! - `suite = "discarded"`: `blaze-lint`'s `discarded-error` (`tools/ratchets/discarded-errors.txt`).
//! - `suite = "spelling"`: `blaze-lint`'s four identity rules (`path-by-spelling`,
//!   `host-target-fact`, `capability-shadowed`, `core-assert-eq`).
//! - `suite = "all"`: runs both suites.
//!
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "discarded", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "spelling", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "write", "suite": "all"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- '{"command": "findings", "suite": "discarded"}'
//!     blaze run -q -p scripts --bin lint_ratchet -- selftest

const DOC: &str = r#"lint_ratchet: unified per-crate ratchet runner over `crates/blaze-lint` rules.

    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "discarded", "base": "<rev>"}'
    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "check", "suite": "spelling", "base": "<rev>"}'
    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "write", "suite": "all"}'
    blaze run -q -p scripts --bin lint_ratchet -- '{"command": "findings", "suite": "discarded"}'
    blaze run -q -p scripts --bin lint_ratchet -- selftest

    command   check     each crate's count equals its row in the list (over -> refused, under -> write)
              write     write the selected suite's ratchet list(s) from the tree as it is
              findings  print every site as a `blaze_script::finding` document (`suite: "discarded"`)
    suite     all | discarded | spelling ("all")
    root      the checkout (".")
    base      the commit the change is against, or null
"#;

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

use blaze_lint::{Findings, RootMarks, Rule, RuleSet, Scope, TestBits, Unit, kind_of, lint};
use blaze_own::Alloc;
use blaze_script::{
    TempDir, fail,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    ratchet::{self, Counts, CrateScope, Hit, Moves, Policy, Run, Tests, Workspaces},
};

const SCRIPT: &str = "lint_ratchet";

const DISCARDED_AT_ZERO: [&str; 1] = ["blaze-cas"];

const DISCARDED_KIND: finding::Kind = finding::Kind {
    name: "discarded-error",
    label: "errors dropped silently",
    rule: "3 no-fallback; errors-must-be-handled.md",
    instead: "`?`, a variant match, `absent_if`, or `ignored(err, why)`",
    mechanical: false,
};

/// The crates the front end and codegen are (`blaze-body*` by prefix): where a name's identity,
/// the target's facts and the program's keys are decided.
const COMPILER: [&str; 15] = [
    "blaze-lower",
    "blaze-scope",
    "blaze-expand",
    "blaze-typeck",
    "blaze-solve",
    "blaze-borrow",
    "blaze-flow-lower",
    "blaze-build",
    "blaze-ladder",
    "blaze-emit",
    "blaze-lir",
    "blaze-export",
    "blaze-lint",
    "blaze-proc-macro",
    "blaze-body",
];

fn compiler(krate: &str) -> bool {
    COMPILER.contains(&krate) || krate.starts_with("blaze-body-")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Suite {
    Discarded,
    Spelling,
}

#[derive(Clone, Copy)]
enum Held {
    /// Every crate under `crates/`, outside test code (`ratchet::walk`).
    AllNonTest,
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
    policy: Policy<'static>,
    header: &'static str,
}

const SPECS: [LintSpec; 5] = [
    LintSpec {
        suite: Suite::Discarded,
        rule: Rule::DiscardedError,
        held: Held::AllNonTest,
        read_marks: false,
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
            suite: f.one_of("suite", &["all", "discarded", "spelling"], Some("all"))?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

/// One rule's findings in one file's text, as (line, kind and text).
fn sites(rule: Rule, text: &str, read_marks: bool, alloc: Alloc<'_>) -> Vec<(usize, String)> {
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
            let start = f.range.start as usize;
            let line = 1 + text.as_bytes()[..start.min(text.len())].iter().filter(|b| **b == b'\n').count();
            let kind = kind_of(f.template, out.args_of(f)).unwrap_or("?");
            (line, format!("{kind} `{}`", f.range.of(text)))
        })
        .collect()
}

fn manifest_on_bstd(root: &Path, dir: &str) -> bool {
    let Some(text) = blaze_script::read_text(&root.join(dir).join("Cargo.toml")) else { return false };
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

fn held_file(parts: &[String], engine: bool) -> bool {
    let crate_seg = parts
        .iter()
        .position(|p| matches!(p.as_str(), "src" | "tests" | "benches" | "examples" | "build.rs"))
        .and_then(|idx| idx.checked_sub(1))
        .and_then(|idx| parts.get(idx))
        .map(String::as_str);
    if let Some(krate) = crate_seg {
        if compiler(krate) {
            return true;
        }
        if engine
            && krate == "blaze-cli"
            && let [.., k, src, file] = parts
            && k == "blaze-cli"
            && src == "src"
            && file.starts_with("engine")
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
    for parts in ratchet::rust_files(root) {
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
        let Some(text) = blaze_script::read_text(&full) else {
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
        Held::AllNonTest => ratchet::walk(SCRIPT, root, tests, |text| sites(spec.rule, text, spec.read_marks, alloc)),
        Held::Compiler | Held::CompilerAndEngine => {
            let engine = matches!(spec.held, Held::CompilerAndEngine);
            ratchet::walk_with(
                SCRIPT,
                root,
                CrateScope::Members,
                tests,
                |file| !held_file(file.parts, engine),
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
            compiler(leaf) || (engine && leaf == "blaze-cli")
        });
    }
    counts
}

fn named(it: &Hit<String>) -> String {
    format!("{}:{} {}", it.path, it.line, it.what)
}

fn main_with(tests: &Tests, it: &Args, alloc: Alloc<'_>) {
    let Ok(root) = std::fs::canonicalize(&it.root) else {
        fail(SCRIPT, &format!("{} does not exist", it.root))
    };
    let root: PathBuf = root;
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    if it.command == "findings" {
        let spec = &SPECS[0];
        let counts = count(spec, &root, tests, alloc);
        let found = counts.iter().flat_map(|(krate, hits)| {
            hits.iter().map(|h| Finding {
                krate: krate.clone(),
                file: h.path.clone(),
                line: h.line,
                kind: DISCARDED_KIND.name,
                detail: Some(h.what.clone()),
            })
        });
        finding::print(SCRIPT, &[DISCARDED_KIND], found.collect());
        return;
    }
    for spec in &SPECS {
        let want = match it.suite.as_str() {
            "all" => true,
            "discarded" => spec.suite == Suite::Discarded,
            "spelling" => spec.suite == Suite::Spelling,
            _ => false,
        };
        if !want {
            continue;
        }
        let counts = count(spec, &root, tests, alloc);
        let total: usize = counts.values().map(Vec::len).sum();
        let summary = format!("{total} {} ({}), in {} crates", spec.policy.noun, spec.rule.name(), counts.len());
        let run = Run {
            script: SCRIPT,
            policy: &spec.policy,
            header: spec.header,
            root: &root,
            write: it.command == "write",
            base: it.base.as_deref(),
            summary: &summary,
        };
        ratchet::write_or_check(&run, &counts, named, |at| count(spec, at, tests, alloc));
    }
}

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
    // 1. DiscardedError fixture + planted-bug controls + AT_ZERO ratchet enforcement.
    let disc = &SPECS[0];
    let lines: Vec<usize> = sites(Rule::DiscardedError, DISCARDED_FIXTURE, false, alloc).into_iter().map(|it| it.0).collect();
    expect(lines == DISCARDED_FIXTURE_LINES, &format!("discarded fixture sites: {lines:?}, wanted {DISCARDED_FIXTURE_LINES:?}"));
    expect(
        !sites(Rule::DiscardedError, &DISCARDED_FIXTURE.replace("p).ok();", "p)?;"), false, alloc).iter().any(|it| it.0 == 1),
        "`?` in place of `.ok()` is no site",
    );
    expect(
        sites(Rule::DiscardedError, &DISCARDED_FIXTURE.replace("binary_search", "lookup"), false, alloc).iter().any(|it| it.0 == 3),
        "`.ok()` of another call is a site",
    );

    let tmp = TempDir::new("lint-ratchet-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let put = |path: &str, text: &str| {
        let full = tmp.path().join(path);
        let made = full.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&full, text));
        made.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("{path} is not written: {e}")));
    };
    put("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    put("crates/a/Cargo.toml", "[package]\nname = \"a\"\n");
    put("crates/a/src/lib.rs", DISCARDED_FIXTURE);
    put("crates/a/tests/it.rs", "fn r() { let _ = g(); }\n");
    put("crates/blaze-cas/Cargo.toml", "[package]\nname = \"blaze-cas\"\n");
    put("crates/blaze-cas/src/lib.rs", "fn s() { let t = clock.now().ok(); }\n");
    let counts = count(disc, tmp.path(), tests, alloc);
    let at = |krate: &str| counts.get(krate).map(|it| it.iter().map(|h| h.line).collect::<Vec<usize>>()).unwrap_or_default();
    expect(at("a") == DISCARDED_FIXTURE_LINES && at("blaze-cas") == [1], &format!("the tree's sites: {counts:?}"));
    let rows = ratchet::parse_rows(disc.policy.list, &ratchet::render(disc.header, &counts, &DISCARDED_AT_ZERO))
        .unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    expect(rows == BTreeMap::from([("a".to_owned(), 4)]), &format!("the rows, the zero crates left out: {rows:?}"));
    let said = ratchet::problems(&disc.policy, &counts, &rows, Some(&rows), None, &Moves::none(), named);
    expect(
        said.len() == 1 && said[0].contains("`blaze-cas` is held at 0") && said[0].contains("crates/blaze-cas/src/lib.rs:1 ok"),
        &format!("the zero crate's site is named: {said:?}"),
    );
    let fewer = BTreeMap::from([("a".to_owned(), 3)]);
    let said = ratchet::problems(&disc.policy, &counts, &fewer, None, None, &Moves::none(), named);
    expect(said.iter().any(|it| it.contains("`a` has 4 errors dropped silently outside tests, over its row's 3")), &format!("a rise: {said:?}"));
    for failed in ratchet::move_cases(&disc.policy, "f".to_owned()) {
        expect(false, &failed);
    }

    // 2. Spelling/identity rules + file-mark escape controls + held_file nesting.
    let spelled = "fn a(name: &str) -> bool { name == \"format_args\" }\n";
    expect(sites(Rule::PathBySpelling, spelled, true, alloc).len() == 1, "a name compared to its spelling is a site");
    expect(
        sites(Rule::PathBySpelling, &format!("#![blaze::spelling_table = \"the built-ins' names\"]\n{spelled}"), true, alloc).is_empty(),
        "the file mark takes the site away",
    );
    let host = "fn b() -> bool { cfg!(target_os = \"macos\") }\n";
    expect(sites(Rule::HostTargetFact, host, true, alloc).len() == 1, "a host cfg is a site");
    expect(sites(Rule::HostTargetFact, &format!("#![blaze::host_glue]\n{host}"), true, alloc).is_empty(), "host_glue takes it away");
    let hidden = "fn c(a: Alloc<'_>, ops: &[(u8, u8)]) { for &(a, b) in ops {} }\n";
    expect(sites(Rule::CapabilityShadowed, hidden, true, alloc).len() == 1, "the loop that hides the allocator is a site");
    let asserted = "#[test]\nfn d() { assert_eq!(1, 1); bstd::test::assert_eq!(1, 1); }\n";
    expect(sites(Rule::CoreAssertEq, asserted, true, alloc).len() == 1, "core's assert in a test is a site, bstd's is not");
    expect(held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "engine_export.rs".into()], true), "an engine module is held");
    expect(!held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "main.rs".into()], true), "blaze-cli's other files are not");
    expect(
        held_file(&["crates".into(), "blaze".into(), "cli".into(), "blaze-cli".into(), "src".into(), "engine_export.rs".into()], true),
        "a nested 4-level engine module is held",
    );
    expect(
        held_file(&["crates".into(), "blaze".into(), "front".into(), "blaze-scope".into(), "src".into(), "lib.rs".into()], false),
        "a nested 4-level compiler crate is held",
    );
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

#[allow(dead_code, reason = "entry point when built standalone; unused when included in blaze-scripts")]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_selftest_holds() {
        selftest(&Tests::new(SCRIPT), blaze_own::testing::heap().alloc());
    }
}
