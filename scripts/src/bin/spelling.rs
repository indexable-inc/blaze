//! spelling: the four identity lints of docs/plan/design/identity-not-spelling.md only go
//! down, per crate, each against its own list. `DOC` below is what its usage error prints.
//!
//!     blaze run -q -p scripts --bin spelling -- '{"command": "check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin spelling -- '{"command": "write"}'
//!     blaze run -q -p scripts --bin spelling -- selftest
//!
//! The sites are blaze-lint's findings of the module rules `path-by-spelling`,
//! `host-target-fact`, `capability-shadowed` and `core-assert-eq` (crates/blaze-lint/src/rules/,
//! the one definition of each shape, each file linted under its own top's file marks): this
//! script only picks the crates each is held in, counts per crate and holds each crate to its
//! row. The walk, the list and test code are `blaze_script::ratchet`'s; the two rules that read
//! test code (`capability-shadowed`, `core-assert-eq`) count every file of a member, tests too.

/// What the usage error prints.
const DOC: &str = r#"spelling: the identity lints only go down, per crate (identity-not-spelling.md).

    blaze run -q -p scripts --bin spelling -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin spelling -- '{"command": "write"}'
    blaze run -q -p scripts --bin spelling -- selftest

    command   check   each crate's count of each lint equals its row in that lint's list: one
                      over is refused (its new sites named given `base`), one under must be
                      lowered with `write`; a crate with no row is held to 0
              write   write the four lists from the tree as it is
    root      the checkout (".")
    base      the commit the change is against, or null

The lists, a row `<crate><TAB><sites>` each:
  tools/ratchets/path-by-spelling.txt     the compiler crates, outside test code
  tools/ratchets/host-target-fact.txt     the compiler crates and blaze-cli's engine_*.rs, outside
                                          test code
  tools/ratchets/capability-shadowed.txt  every member, test code too
  tools/ratchets/core-assert-eq.txt       every member that depends on bstd, test code too
A file marked `#![blaze::spelling_table = "<why>"]` has no path-by-spelling site; one marked
`#![blaze::host_glue]` no host-target-fact site (`rg 'blaze::spelling_table|blaze::host_glue'`
counts the escapes).
"#;

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

use blaze_lint::{Findings, RootMarks, Rule, RuleSet, Scope, TestBits, Unit, kind_of, lint};
use blaze_own::Alloc;
use blaze_script::{
    fail,
    input::{self, Fields, Input, InputError},
    ratchet::{self, Counts, CrateScope, Hit, Policy, Run, Tests, Workspaces},
};

const SCRIPT: &str = "spelling";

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

/// Which files of which crates a lint is held in.
#[derive(Clone, Copy)]
enum Held {
    /// The compiler crates, outside test code.
    Compiler,
    /// The compiler crates and blaze-cli's `engine_*.rs`, outside test code.
    CompilerAndEngine,
    /// Every member, test code too.
    Everywhere,
    /// Every member that depends on bstd (`blaze-std`), test code too.
    OnBstd,
}

struct Lint {
    rule: Rule,
    held: Held,
    policy: Policy<'static>,
    header: &'static str,
}

const LINTS: [Lint; 4] = [
    Lint {
        rule: Rule::PathBySpelling,
        held: Held::Compiler,
        policy: Policy {
            list: "tools/ratchets/path-by-spelling.txt",
            noun: "names decided by spelling",
            instead: "decide by what the name resolves to (a lang item, a def id, a built-in's id); a spelling the language defines goes in a `#![blaze::spelling_table = \"<why>\"]` file",
            rule: "identity-not-spelling.md (21 keys-cover-every-input, 55 own-the-language): `extern crate x as core` and a user's `macro_rules! format_args` change what a spelling names",
            at_zero: &[],
        },
        header: "# The names decided by their spelling in the compiler crates, outside test code, by crate (its\n\
                 # directory under crates/): blaze-lint's `path-by-spelling` findings (identity-not-spelling.md).\n\
                 # Only shrinks; a crate with no row is held to 0. Written by scripts/src/bin/spelling.rs\n\
                 # (`{\"command\": \"write\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    Lint {
        rule: Rule::HostTargetFact,
        held: Held::CompilerAndEngine,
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
                 # held to 0. Written by scripts/src/bin/spelling.rs (`{\"command\": \"write\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    Lint {
        rule: Rule::CapabilityShadowed,
        held: Held::Everywhere,
        policy: Policy {
            list: "tools/ratchets/capability-shadowed.txt",
            noun: "capabilities hidden by a binding",
            instead: "name the binding apart from the capability",
            rule: "identity-not-spelling.md (75 nothing-ambient): a capability hidden by a binding is reached by the wrong value",
            at_zero: &[],
        },
        header: "# The bindings that hide a capability parameter, test code too, by crate (its directory under\n\
                 # crates/): blaze-lint's `capability-shadowed` findings (identity-not-spelling.md). Only\n\
                 # shrinks; a crate with no row is held to 0. Written by scripts/src/bin/spelling.rs\n\
                 # (`{\"command\": \"write\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
    Lint {
        rule: Rule::CoreAssertEq,
        held: Held::OnBstd,
        policy: Policy {
            list: "tools/ratchets/core-assert-eq.txt",
            noun: "core asserts",
            instead: "`bstd::test::assert_eq!` / `assert_ne!` (reflection, no `Debug` bound); `bstd::test::expect_err` for `unwrap_err`",
            rule: "identity-not-spelling.md (11 bump-allocate's bstd, 73 type-then-lint): a `Debug` derive kept only for a test's message",
            at_zero: &[],
        },
        header: "# core's assert_eq!/assert_ne! in the crates on bstd, test code too, by crate (its directory\n\
                 # under crates/): blaze-lint's `core-assert-eq` findings (identity-not-spelling.md). Only\n\
                 # shrinks; a crate with no row is held to 0. Written by scripts/src/bin/spelling.rs\n\
                 # (`{\"command\": \"write\"}`), checked in CI.\n\
                 # crate\tsites\n",
    },
];

struct Args {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["check", "write"], None)?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

/// `rule`'s findings in one file's text, as (line, kind and text): the whole file linted as one
/// unit under its own top's file marks (`#![blaze::spelling_table = ".."]`, `#![blaze::host_glue]`).
fn sites(rule: Rule, text: &str, alloc: Alloc<'_>) -> Vec<(usize, String)> {
    let rules = RuleSet::only(&[rule]);
    let mut out = Findings::new_in(alloc);
    let scope = RootMarks::read(text).scope(Scope::file(TestBits::NONE, false, false));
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

/// The manifest at `dir` (path from `root`) names bstd as a dependency.
fn manifest_on_bstd(root: &Path, dir: &str) -> bool {
    let Some(text) = blaze_script::read_text(&root.join(dir).join("Cargo.toml")) else { return false };
    text.split('\n').any(|line| {
        let key = line.trim_start();
        key.starts_with("bstd ") || key.starts_with("bstd=") || key.starts_with("bstd.") || key.starts_with("blaze-std ") || key.starts_with("blaze-std=") || key.starts_with("blaze-std.")
    })
}

/// `lint`'s sites in the tree at `root`, by crate.
fn count(lint: &Lint, root: &Path, tests: &Tests, alloc: Alloc<'_>) -> Counts<String> {
    let mut counts = match lint.held {
        Held::Compiler | Held::CompilerAndEngine => {
            let engine = matches!(lint.held, Held::CompilerAndEngine);
            ratchet::walk_with(
                SCRIPT,
                root,
                CrateScope::Members,
                tests,
                |file| !held_file(file.parts, engine),
                |file, emit| {
                    for (line, what) in sites(lint.rule, file.text, alloc) {
                        emit(line, what);
                    }
                },
            )
        }
        Held::Everywhere => every_file(lint.rule, root, false, alloc),
        Held::OnBstd => every_file(lint.rule, root, true, alloc),
    };
    match lint.held {
        Held::Compiler | Held::CompilerAndEngine => {
            let engine = matches!(lint.held, Held::CompilerAndEngine);
            counts.retain(|krate, _| {
                let leaf = krate.rsplit('/').next().unwrap_or(krate);
                compiler(leaf) || (engine && leaf == "blaze-cli")
            });
        }
        Held::OnBstd | Held::Everywhere => {}
    }
    counts
}

/// The file `parts` is one a compiler-crate lint reads: under a compiler crate (at any nesting
/// depth under `crates/`), or (`engine`) blaze-cli's `src/engine*.rs`.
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
        if engine && krate == "blaze-cli" {
            if let [.., k, src, file] = parts {
                if k == "blaze-cli" && src == "src" && file.starts_with("engine") {
                    return true;
                }
            }
        }
    }
    false
}

/// Every member's `.rs` file, test code too: the count of a rule that reads tests.
fn every_file(rule: Rule, root: &Path, only_bstd: bool, alloc: Alloc<'_>) -> Counts<String> {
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
        let Some(text) = blaze_script::read_text(&full) else { fail(SCRIPT, &format!("{} could not be read", full.display())) };
        let found = sites(rule, &text, alloc);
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

fn named(it: &Hit<String>) -> String {
    format!("{}:{} {}", it.path, it.line, it.what)
}

fn main_with(tests: &Tests, it: &Args, alloc: Alloc<'_>) {
    let Ok(root) = std::fs::canonicalize(&it.root) else { fail(SCRIPT, &format!("{} does not exist", it.root)) };
    let root: PathBuf = root;
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    for lint in &LINTS {
        let counts = count(lint, &root, tests, alloc);
        let total: usize = counts.values().map(Vec::len).sum();
        let summary = format!("{total} {} ({}), in {} crates", lint.policy.noun, lint.rule.name(), counts.len());
        let run = Run {
            script: SCRIPT,
            policy: &lint.policy,
            header: lint.header,
            root: &root,
            write: it.command == "write",
            base: it.base.as_deref(),
            summary: &summary,
        };
        ratchet::write_or_check(&run, &counts, named, |at| count(lint, at, tests, alloc));
    }
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

/// The selftest: each lint finds its fixture's site, and the file mark takes it away.
fn selftest(alloc: Alloc<'_>) {
    let spelled = "fn a(name: &str) -> bool { name == \"format_args\" }\n";
    expect(sites(Rule::PathBySpelling, spelled, alloc).len() == 1, "a name compared to its spelling is a site");
    let marked = format!("#![blaze::spelling_table = \"the built-ins' names\"]\n{spelled}");
    expect(sites(Rule::PathBySpelling, &marked, alloc).is_empty(), "the file mark takes the site away");
    let host = "fn b() -> bool { cfg!(target_os = \"macos\") }\n";
    expect(sites(Rule::HostTargetFact, host, alloc).len() == 1, "a host cfg is a site");
    expect(sites(Rule::HostTargetFact, &format!("#![blaze::host_glue]\n{host}"), alloc).is_empty(), "host_glue takes it away");
    let hidden = "fn c(a: Alloc<'_>, ops: &[(u8, u8)]) { for &(a, b) in ops {} }\n";
    expect(sites(Rule::CapabilityShadowed, hidden, alloc).len() == 1, "the loop that hides the allocator is a site");
    let asserted = "#[test]\nfn d() { assert_eq!(1, 1); bstd::test::assert_eq!(1, 1); }\n";
    expect(sites(Rule::CoreAssertEq, asserted, alloc).len() == 1, "core's assert in a test is a site, bstd's is not");
    expect(held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "engine_export.rs".into()], true), "an engine module is held");
    expect(!held_file(&["crates".into(), "blaze-cli".into(), "src".into(), "main.rs".into()], true), "blaze-cli's other files are not");
    expect(
        held_file(&["crates".into(), "blaze".into(), "cli".into(), "blaze-cli".into(), "src".into(), "engine_export.rs".into()], true),
        "a nested 4-level engine module is held",
    );
    expect(
        !held_file(&["crates".into(), "blaze".into(), "cli".into(), "blaze-cli".into(), "src".into(), "main.rs".into()], true),
        "a nested 4-level blaze-cli main is not",
    );
    expect(
        held_file(&["crates".into(), "blaze".into(), "front".into(), "blaze-scope".into(), "src".into(), "lib.rs".into()], false),
        "a nested 4-level compiler crate is held",
    );
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let tests = Tests::new(SCRIPT);
    // A plain `fn main`'s one heap, handed down (discarded.rs does the same).
    let heap = blaze_own::Heap::process();
    match args {
        [one] if one == "selftest" => selftest(heap.alloc()),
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

    /// The script's own cases run under `blaze test` too.
    #[test]
    fn the_selftest_holds() {
        selftest(blaze_own::testing::heap().alloc());
    }
}
