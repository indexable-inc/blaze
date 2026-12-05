//! discarded: the errors dropped where nothing says so only go down, per crate
//! (docs/plan/design/errors-must-be-handled.md, class 1). `DOC` below is what its usage
//! error prints.
//!
//!     blaze run -q -p scripts --bin discarded -- '{"command": "check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin discarded -- '{"command": "write"}'
//!     blaze run -q -p scripts --bin discarded -- '{"command": "findings"}'
//!     blaze run -q -p scripts --bin discarded -- selftest
//!
//! The sites are blaze-lint's `discarded-error` findings (crates/blaze-lint/src/rules/
//! discarded_error.rs, the one definition of the shapes): this script only counts them per crate
//! and holds each crate's count to its row. Test code, the walk and the list are
//! `blaze_script::ratchet`'s.

/// What the usage error prints.
const DOC: &str = r#"discarded: the errors dropped where nothing says so only go down, per crate (errors-must-be-handled.md).

    blaze run -q -p scripts --bin discarded -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin discarded -- '{"command": "write"}'
    blaze run -q -p scripts --bin discarded -- '{"command": "findings"}'
    blaze run -q -p scripts --bin discarded -- selftest

    command   check     each crate's count equals its row's in the list: one over its row is
                        refused (its new sites named given `base`), one under it must be lowered
                        with `write`; a crate with no row is held to 0; a crate that denies
                        `blaze::discarded_error` (blaze-cas) is held to 0 whatever the list says
              write     write the list from the tree as it is
              findings  print every site as a `blaze_script::finding` document (`advise`)
    root      the checkout (".")
    base      the commit the change is against, or null

The list's row is `<crate><TAB><sites>`. A site is one finding of blaze-lint's rule
`discarded-error` outside test code: `.ok()`, `let _ = <call>;`, a `|_|` closure of
`unwrap_or_else`/`map_or_else`/`or_else`, a pattern `Err(_)`, `if let Ok(..)` with no `else`,
`.is_ok();` as a statement, or a conversion (`try_from`, `parse`, ...) then `unwrap_or`/`map_or`.
What it skips and misses is that rule's module doc. Instead: `?`, a variant match,
`bstd::error::Absent::absent_if`, or `bstd::error::ignored(err, Why::..)`.
"#;

use std::{collections::BTreeMap, path::PathBuf};

use blaze_lint::{Findings, Rule, RuleSet, Scope, TestBits, Unit, kind_of, lint};
use blaze_own::Alloc;
use blaze_script::{
    TempDir, fail,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    ratchet::{self, Hit, Moves, Policy, Run, Tests},
};

const SCRIPT: &str = "discarded";
/// The list, from the root.
const LIST: &str = "tools/ratchets/discarded-errors.txt";
/// The crates that deny the lint: held at 0.
const AT_ZERO: [&str; 1] = ["blaze-cas"];
const RULE: &str = "errors-must-be-handled.md (class 1; AGENTS.md no-fallback, rule 3): an error dropped where nothing \
                    says so is a failure the program goes on past";
const INSTEAD: &str = "propagate it (`?`), match it by variant, `bstd::error::Absent::absent_if` its named variants, \
                       or `bstd::error::ignored(err, Why::..)` (counted in the profile)";
const KIND: finding::Kind = finding::Kind {
    name: "discarded-error",
    label: "errors dropped silently",
    rule: "3 no-fallback; errors-must-be-handled.md",
    instead: "`?`, a variant match, `absent_if`, or `ignored(err, why)`",
    mechanical: false,
};
/// The list's first lines.
const HEADER: &str = "# The errors dropped where nothing says so, outside test code, by crate (its directory under\n\
                      # crates/): blaze-lint's `discarded-error` findings (errors-must-be-handled.md). Only\n\
                      # shrinks; a crate with no row is held to 0, and a crate that denies the lint is held to 0\n\
                      # whatever it says. Written by scripts/src/bin/discarded.rs (`{\"command\": \"write\"}`),\n\
                      # checked in CI.\n\
                      # crate\tsites\n";

struct Args {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["check", "write", "findings"], None)?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

/// The `discarded-error` findings of one file's text, as (line, kind and text): the whole file
/// linted as one unit, outside test code by the scope (the walk drops test lines besides).
fn discarded(text: &str, alloc: Alloc<'_>) -> Vec<(usize, String)> {
    let rules = RuleSet::only(&[Rule::DiscardedError]);
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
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

fn named(it: &Hit<String>) -> String {
    format!("{}:{} {}", it.path, it.line, it.what)
}

fn summary(counts: &BTreeMap<String, Vec<Hit<String>>>) -> String {
    let total: usize = counts.values().map(Vec::len).sum();
    format!("{total} errors dropped silently outside tests, in {} crates", counts.len())
}

const POLICY: Policy<'static> = Policy {
    list: LIST,
    noun: "errors dropped silently",
    instead: INSTEAD,
    rule: RULE,
    at_zero: &AT_ZERO,
};

fn main_with(tests: &Tests, it: &Args, alloc: Alloc<'_>) {
    let Ok(root) = std::fs::canonicalize(&it.root) else { fail(SCRIPT, &format!("{} does not exist", it.root)) };
    let root: PathBuf = root;
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    let counts = ratchet::walk(SCRIPT, &root, tests, |text| discarded(text, alloc));
    if it.command == "findings" {
        let found = counts.iter().flat_map(|(krate, sites)| {
            sites.iter().map(|it| Finding { krate: krate.clone(), file: it.path.clone(), line: it.line, kind: KIND.name, detail: Some(it.what.clone()) })
        });
        finding::print(SCRIPT, &[KIND], found.collect());
        return;
    }
    let summary = summary(&counts);
    let run = Run { script: SCRIPT, policy: &POLICY, header: HEADER, root: &root, write: it.command == "write", base: it.base.as_deref(), summary: &summary };
    ratchet::write_or_check(&run, &counts, named, |at| ratchet::walk(SCRIPT, at, tests, |text| discarded(text, alloc)));
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

/// The selftest's file. Line by line:
/// - 1, `.ok()`: a site;
/// - 2, `.ok().ok_or(..)`: the error replaced and propagated, not;
/// - 3, `binary_search(..).ok()`: an insertion point, not;
/// - 4, `let _ = <call>;`: a site;
/// - 5, `?`: not;
/// - 6, `Err(_) =>` going on: a site;
/// - 7, `Err(_) => panic!`: a stop, not;
/// - 8, `try_from(..).unwrap_or(..)`: a site;
/// - 9 and 10, test code.
const FIXTURE: &str = r#"fn a() { let m = fs.stat(p).ok(); }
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

/// [`FIXTURE`]'s sites outside test code.
const FIXTURE_LINES: [usize; 4] = [1, 4, 6, 8];

fn selftest(tests: &Tests, alloc: Alloc<'_>) {
    let lines: Vec<usize> = discarded(FIXTURE, alloc).into_iter().map(|it| it.0).collect();
    expect(lines == FIXTURE_LINES, &format!("the fixture's sites: {lines:?}, wanted {FIXTURE_LINES:?}"));
    // Planted: each cause removed, its effect goes.
    expect(!discarded(&FIXTURE.replace("p).ok();", "p)?;"), alloc).iter().any(|it| it.0 == 1), "`?` in place of `.ok()` is no site");
    expect(discarded(&FIXTURE.replace("binary_search", "lookup"), alloc).iter().any(|it| it.0 == 3), "`.ok()` of another call is a site");

    // A tree: a crate held to its row, the crate that denies the lint held at 0.
    let tmp = TempDir::new("discarded-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let put = |path: &str, text: &str| {
        let full = tmp.path().join(path);
        let made = full.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&full, text));
        made.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("{path} is not written: {e}")));
    };
    put("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    put("crates/a/Cargo.toml", "[package]\nname = \"a\"\n");
    put("crates/a/src/lib.rs", FIXTURE);
    put("crates/a/tests/it.rs", "fn r() { let _ = g(); }\n");
    put("crates/blaze-cas/Cargo.toml", "[package]\nname = \"blaze-cas\"\n");
    put("crates/blaze-cas/src/lib.rs", "fn s() { let t = clock.now().ok(); }\n");
    let counts = ratchet::walk(SCRIPT, tmp.path(), tests, |text| discarded(text, alloc));
    let at = |krate: &str| counts.get(krate).map(|it| it.iter().map(|it| it.line).collect::<Vec<usize>>()).unwrap_or_default();
    expect(at("a") == FIXTURE_LINES && at("blaze-cas") == [1], &format!("the tree's sites: {counts:?}"));
    let rows = ratchet::parse_rows(LIST, &ratchet::render(HEADER, &counts, &AT_ZERO)).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    expect(rows == BTreeMap::from([("a".to_owned(), 4)]), &format!("the rows, the zero crates left out: {rows:?}"));
    let said = ratchet::problems(&POLICY, &counts, &rows, Some(&rows), None, &Moves::none(), named);
    expect(
        said.len() == 1 && said[0].contains("`blaze-cas` is held at 0") && said[0].contains("crates/blaze-cas/src/lib.rs:1 ok"),
        &format!("the zero crate's site is named: {said:?}"),
    );
    let fewer = BTreeMap::from([("a".to_owned(), 3)]);
    let said = ratchet::problems(&POLICY, &counts, &fewer, None, None, &Moves::none(), named);
    expect(said.iter().any(|it| it.contains("`a` has 4 errors dropped silently outside tests, over its row's 3")), &format!("a rise: {said:?}"));
    for failed in ratchet::move_cases(&POLICY, "f".to_owned()) {
        expect(false, &failed);
    }
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let tests = Tests::new(SCRIPT);
    // A plain `fn main`'s one heap, handed down (proc_macro_modules does the same).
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

    /// The script's own cases run under `blaze test` too.
    #[test]
    fn the_selftest_holds() {
        selftest(&Tests::new(SCRIPT), blaze_own::testing::heap().alloc());
    }
}
