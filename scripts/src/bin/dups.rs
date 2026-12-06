//! dups: workspace duplication & closed-vocabulary drift checker backed by `crates/blaze-lint::dup`.
//!
//! Thin driver over `blaze_lint::dup::{fingerprint_file, find_duplicates, scan_vocab_literals}`
//! and `blaze_script::ratchet` (replaces the former 6.8K-LOC standalone AST/shingle engine):
//! - `vocab-check` / `vocab-write`: cross-crate repeated `BLAZE_*`/`CARGO_*` env vars, target
//!   triples, and `--flag-name` CLI flags (`tools/ratchets/vocab.txt`, run in `tools/gate.txt`).
//! - `check` / `write` / `summary` / `findings`: alpha-normalized exact clones & MinHash near
//!   clones across workspace crates (`tools/ratchets/dups.txt`, run in `dedup-audit.yaml`).
//! - `selftest`: planted-bug controls for clones and vocab drift.
//!
//!     blaze run -q -p scripts --bin dups -- '{"command": "vocab-check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "check"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
//!     blaze run -q -p scripts --bin dups -- selftest

const DOC: &str = r#"dups: workspace duplication & closed-vocabulary drift checker (`blaze-lint::dup`).

    blaze run -q -p scripts --bin dups -- '{"command": "vocab-check", "base": "<rev>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "vocab-write"}'
    blaze run -q -p scripts --bin dups -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "write"}'
    blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
    blaze run -q -p scripts --bin dups -- '{"command": "findings"}'
    blaze run -q -p scripts --bin dups -- selftest

    command   vocab-check | vocab-write | check | write | summary | findings
    root      the checkout (".")
    base      the commit the change is against, or null
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use blaze_lint::{
    dup::{CloneKind, HealthLimits, find_duplicates, fingerprint_file},
    scan::vocab,
};
use blaze_own::Alloc;
use blaze_script::{
    TempDir, fail,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    ratchet::{self, Hit, Policy, Run, Tests, Workspaces},
    universal_newlines,
};

const SCRIPT: &str = "dups";
const RATCHET_LIST: &str = "tools/ratchets/dups.txt";
const VOCAB_RATCHET_LIST: &str = "tools/ratchets/vocab.txt";
const TEST_DIRS: [&str; 4] = ["tests", "benches", "test_data", "fixtures"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
const ROOT_FILES: [&str; 4] = ["lib.rs", "main.rs", "mod.rs", "build.rs"];

const RULE_MSG: &str =
    "AGENTS.md one-concept-one-home (rule 30): each concept has one home; merge duplicates or define closed vocabularies once";
const INSTEAD_MSG: &str = "extract one shared helper/type/const and delete the copy";
const VOCAB_INSTEAD_MSG: &str =
    "define each env var, target triple, or CLI flag once in a `bstd::vocab!` enum or shared `pub const` and import it everywhere else";

const RATCHET_HEADER: &str = "# Duplicate functions outside test code (`blaze_lint::dup`: alpha-normalized exact clones\n\
                              # and MinHash near clones), by crate (its directory under crates/)\n\
                              # (AGENTS.md one-concept-one-home, rule 30).\n\
                              # Written by scripts/src/bin/dups.rs (`{\"command\": \"write\"}`).\n\
                              # crate\titems\n";

const VOCAB_RATCHET_HEADER: &str = "# Cross-crate repeated closed-vocabulary literals (`BLAZE_*`/`CARGO_*` env vars,\n\
                                    # target triples, and `--flag-name` flags) outside test code, by crate\n\
                                    # (AGENTS.md one-concept-one-home, rule 30).\n\
                                    # Written by scripts/src/bin/dups.rs (`{\"command\": \"vocab-write\"}`).\n\
                                    # crate\tvocab_dups\n";

struct Args {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of(
                "command",
                &["check", "write", "summary", "findings", "vocab-check", "vocab-write"],
                None,
            )?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

struct SourceFile {
    krate: String,
    rel_path: String,
    text: String,
    test_lines: Vec<bool>,
}

#[inline]
fn byte_to_line(text: &str, byte: usize) -> usize {
    1 + text.as_bytes()[..byte.min(text.len())].iter().filter(|b| **b == b'\n').count()
}

fn is_test_path(parts: &[String]) -> bool {
    if parts.iter().any(|p| TEST_DIRS.contains(&p.as_str())) {
        return true;
    }
    let Some(file) = parts.last().map(String::as_str) else { return false };
    TEST_FILES.contains(&file) || file.ends_with("_tests.rs") || file.ends_with("_test.rs")
}

fn module_files(parts: &[String], name: &str) -> Vec<String> {
    let Some((file, dir)) = parts.split_last() else { return Vec::new() };
    let is_root = ROOT_FILES.contains(&file.as_str()) || dir.last().map(String::as_str) == Some("bin");
    let mut base = dir.to_vec();
    if !is_root {
        base.push(file.trim_end_matches(".rs").to_owned());
    }
    let prefix = if base.is_empty() { String::new() } else { format!("{}/", base.join("/")) };
    vec![format!("{prefix}{name}.rs"), format!("{prefix}{name}/mod.rs")]
}

fn walk_rs_files(dir: &Path, prefix: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut names: Vec<String> = entries
        .filter_map(Result::ok)
        .filter_map(|e| e.file_name().into_string().ok())
        .collect();
    names.sort();
    for name in names {
        if name == "target" || name == ".git" {
            continue;
        }
        let path = dir.join(&name);
        let Ok(meta) = fs::symlink_metadata(&path) else { continue };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            if TEST_DIRS.contains(&name.as_str()) || name == "examples" || name == "generated" {
                continue;
            }
            prefix.push(name);
            walk_rs_files(&path, prefix, out);
            prefix.pop();
        } else if name.ends_with(".rs") {
            if name == "generated.rs" || name.ends_with("_generated.rs") || name.ends_with(".gen.rs") {
                continue;
            }
            let mut p = prefix.clone();
            p.push(name);
            out.push(p);
        }
    }
}

fn collect_sources(root: &Path, tests: &Tests) -> Vec<SourceFile> {
    let top = root.join("crates");
    if !top.is_dir() {
        fail(SCRIPT, &format!("directory {} does not exist", top.display()));
    }
    let workspace_members = fs::read_to_string(root.join("Cargo.toml")).ok().map(|text| {
        let apps_text = fs::read_to_string(root.join(ratchet::APPS_MANIFEST)).ok();
        Workspaces::of(&text, apps_text.as_deref())
    });
    let mut all_paths = Vec::new();
    walk_rs_files(&top, &mut vec!["crates".to_owned()], &mut all_paths);
    all_paths.sort();

    if let Some(ref members) = workspace_members
        && (!members.root.globs.is_empty() || members.apps.as_ref().is_some_and(|a| !a.globs.is_empty()))
    {
        all_paths.retain(|parts| {
            if parts.first().map(String::as_str) != Some("crates") || parts.len() < 2 {
                return true;
            }
            members.holds_file(parts)
        });
    }

    let known: BTreeSet<String> = all_paths.iter().map(|p| p.join("/")).collect();
    let mut manifests = BTreeMap::new();
    let mut test_files: BTreeSet<String> = BTreeSet::new();
    let mut children: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut loaded = Vec::with_capacity(all_paths.len());

    for parts in all_paths {
        let rel = parts.join("/");
        let krate = ratchet::package_of(root, &parts, &mut manifests);
        let full = parts.iter().fold(root.to_path_buf(), |p, s| p.join(s));
        let Ok(bytes) = fs::read(&full) else {
            fail(SCRIPT, &format!("{} could not be read", full.display()));
        };
        let text = universal_newlines(String::from_utf8_lossy(&bytes).into_owned());
        let found = tests.of(&text);
        if is_test_path(&parts) || found.whole {
            test_files.insert(rel.clone());
        }
        for (mod_name, in_test) in &found.mods {
            for target in module_files(&parts, mod_name) {
                if !known.contains(&target) {
                    continue;
                }
                if *in_test {
                    test_files.insert(target.clone());
                }
                children.entry(rel.clone()).or_default().push(target);
            }
        }
        loaded.push((krate, rel, text, found.test));
    }

    let mut todo: Vec<String> = test_files.iter().cloned().collect();
    while let Some(path) = todo.pop() {
        for child in children.get(&path).into_iter().flatten() {
            if test_files.insert(child.clone()) {
                todo.push(child.clone());
            }
        }
    }

    loaded
        .into_iter()
        .filter(|(_, rel, _, _)| !test_files.contains(rel))
        .map(|(krate, rel_path, text, test_lines)| SourceFile { krate, rel_path, text, test_lines })
        .collect()
}

/// Cross-crate closed-vocabulary literal hits via `blaze_lint::scan::vocab::scan`.
fn vocab_hits(root: &Path, tests: &Tests, alloc: Alloc<'_>) -> (usize, BTreeMap<String, Vec<Hit<String>>>) {
    let files = collect_sources(root, tests);
    let mut by_vocab: BTreeMap<(&'static str, String), BTreeMap<String, (String, usize)>> = BTreeMap::new();
    for sf in &files {
        let scanned = vocab::scan(&sf.text, alloc);
        let mut line = 1usize;
        let mut counted = 0usize;
        for &hit in scanned.hits.iter() {
            let at = hit.byte.min(sf.text.len());
            if at >= counted {
                line += sf.text.as_bytes()[counted..at].iter().filter(|b| **b == b'\n').count();
                counted = at;
            } else {
                line = byte_to_line(&sf.text, at);
                counted = at;
            }
            if sf.test_lines.get(line.saturating_sub(1)).copied().unwrap_or(false) {
                continue;
            }
            let text = String::from_utf8_lossy(scanned.bytes_of(hit)).into_owned();
            by_vocab
                .entry((hit.kind.as_str(), text))
                .or_default()
                .entry(sf.krate.clone())
                .or_insert_with(|| (sf.rel_path.clone(), line));
        }
    }
    let mut groups = 0usize;
    let mut out: BTreeMap<String, Vec<Hit<String>>> = BTreeMap::new();
    for ((cat, lit), crates) in by_vocab {
        if crates.len() < 2 {
            continue;
        }
        groups += 1;
        for (krate, (path, line)) in crates {
            out.entry(krate).or_default().push(Hit {
                path,
                line,
                what: format!("[vocab:{cat}] {lit:?}"),
            });
        }
    }
    for list in out.values_mut() {
        list.sort_by(|a, b| (&a.path, a.line, &a.what).cmp(&(&b.path, b.line, &b.what)));
    }
    (groups, out)
}

/// Structural function duplicate hits via `blaze_lint::dup::{fingerprint_file, find_duplicates}`.
fn dup_hits(root: &Path, tests: &Tests, alloc: Alloc<'_>) -> (usize, usize, BTreeMap<String, Vec<Hit<String>>>) {
    let files = collect_sources(root, tests);
    let mut fps = Vec::new();
    for (idx, sf) in files.iter().enumerate() {
        let file_fps = fingerprint_file(idx as u32, &sf.text, HealthLimits::DEFAULT.min_dup_tokens, alloc);
        for &fp in file_fps.iter() {
            let line = byte_to_line(&sf.text, fp.range.start as usize);
            if !sf.test_lines.get(line.saturating_sub(1)).copied().unwrap_or(false) {
                fps.push(fp);
            }
        }
    }
    let findings = find_duplicates(&fps, alloc);
    let mut seen: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut out: BTreeMap<String, Vec<Hit<String>>> = BTreeMap::new();
    let mut exact = 0usize;
    let mut near = 0usize;
    for &f in findings.iter() {
        match f.kind {
            CloneKind::ExactClone => exact += 1,
            CloneKind::NearClone => near += 1,
        }
        let kind_label = match f.kind {
            CloneKind::ExactClone => "exact",
            CloneKind::NearClone => "near",
        };
        let sf = &files[f.second_file as usize];
        if seen.insert((f.second_file, f.second_range.start)) {
            let line = byte_to_line(&sf.text, f.second_range.start as usize);
            out.entry(sf.krate.clone()).or_default().push(Hit {
                path: sf.rel_path.clone(),
                line,
                what: format!("{kind_label} ({}% / {} tok)", f.similarity_pct, f.wasted_tokens),
            });
        }
    }
    for list in out.values_mut() {
        list.sort_by(|a, b| (&a.path, a.line, &a.what).cmp(&(&b.path, b.line, &b.what)));
    }
    (exact, near, out)
}

fn main_with(tests: &Tests, args: &Args, alloc: Alloc<'_>) {
    let root = PathBuf::from(&args.root);
    match args.command.as_str() {
        "vocab-check" | "vocab-write" => {
            let (groups, hits) = vocab_hits(&root, tests, alloc);
            let total: usize = hits.values().map(Vec::len).sum();
            let summary = format!(
                "{total} cross-crate vocab duplicate entries across {} crates ({groups} distinct literals)",
                hits.len()
            );
            let policy = Policy {
                list: VOCAB_RATCHET_LIST,
                noun: "cross-crate vocab duplicates",
                instead: VOCAB_INSTEAD_MSG,
                rule: RULE_MSG,
                at_zero: &[],
            };
            let run = Run {
                script: SCRIPT,
                policy: &policy,
                header: VOCAB_RATCHET_HEADER,
                root: &root,
                write: args.command == "vocab-write",
                base: args.base.as_deref(),
                summary: &summary,
            };
            ratchet::write_or_check(
                &run,
                &hits,
                |h| format!("{}:{} ({})", h.path, h.line, h.what),
                |at| vocab_hits(at, tests, alloc).1,
            );
        }
        "check" | "write" => {
            let (exact, near, hits) = dup_hits(&root, tests, alloc);
            let total: usize = hits.values().map(Vec::len).sum();
            let summary = format!(
                "{total} duplicate functions across {} crates ({exact} exact, {near} near)",
                hits.len()
            );
            let policy = Policy {
                list: RATCHET_LIST,
                noun: "duplicate items",
                instead: INSTEAD_MSG,
                rule: RULE_MSG,
                at_zero: &[],
            };
            let run = Run {
                script: SCRIPT,
                policy: &policy,
                header: RATCHET_HEADER,
                root: &root,
                write: args.command == "write",
                base: args.base.as_deref(),
                summary: &summary,
            };
            ratchet::write_or_check(
                &run,
                &hits,
                |h| format!("{}:{} ({})", h.path, h.line, h.what),
                |at| dup_hits(at, tests, alloc).2,
            );
        }
        "summary" => {
            let (exact, near, hits) = dup_hits(&root, tests, alloc);
            let total: usize = hits.values().map(Vec::len).sum();
            println!("dups summary (blaze-lint::dup): {total} duplicate functions across {} crates ({exact} exact, {near} near)", hits.len());
            let mut ranked: Vec<(&String, usize)> = hits.iter().map(|(k, v)| (k, v.len())).collect();
            ranked.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
            for (krate, count) in ranked.iter().take(20) {
                println!("  {count:>4}  {krate}");
            }
        }
        "findings" => {
            let (_, _, hits) = dup_hits(&root, tests, alloc);
            let kinds = [finding::Kind {
                name: "dup",
                label: "duplicate functions",
                rule: "30 one-concept-one-home",
                instead: INSTEAD_MSG,
                mechanical: false,
            }];
            let found = hits
                .iter()
                .flat_map(|(krate, list)| {
                    list.iter().map(|h| Finding {
                        krate: krate.clone(),
                        file: h.path.clone(),
                        line: h.line,
                        kind: "dup",
                        detail: Some(h.what.clone()),
                    })
                })
                .collect();
            finding::print(SCRIPT, &kinds, found);
        }
        other => fail(SCRIPT, &format!("unexpected command {other:?}")),
    }
}

fn selftest(tests: &Tests, alloc: Alloc<'_>) {
    let tmp = TempDir::new("dups-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let root = tmp.path();
    fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = [\"crates/a\", \"crates/b\"]\n").unwrap();
    fs::create_dir_all(root.join("crates/a/src")).unwrap();
    fs::create_dir_all(root.join("crates/b/src")).unwrap();
    fs::write(root.join("crates/a/Cargo.toml"), "[package]\nname = \"a\"\n").unwrap();
    fs::write(root.join("crates/b/Cargo.toml"), "[package]\nname = \"b\"\n").unwrap();

    fs::write(
        root.join("crates/a/src/lib.rs"),
        r#"
pub fn compute_a(xs: &[u64], cap: u64) -> u64 {
    let mut sum = 0u64;
    for &x in xs {
        if x > cap {
            sum = sum.wrapping_add(cap);
        } else {
            sum = sum.wrapping_add(x);
        }
    }
    sum
}
pub fn env_a() -> &'static str { "BLAZE_SHARED_ENV" }
"#,
    )
    .unwrap();
    fs::write(
        root.join("crates/b/src/lib.rs"),
        r#"
pub fn compute_b(vals: &[u64], limit: u64) -> u64 {
    let mut total = 0u64;
    for &v in vals {
        if v > limit {
            total = total.wrapping_add(limit);
        } else {
            total = total.wrapping_add(v);
        }
    }
    total
}
pub fn env_b() -> &'static str { "BLAZE_SHARED_ENV" }
#[cfg(test)]
mod tests {
    pub fn test_env() -> &'static str { "BLAZE_ONLY_TEST" }
}
"#,
    )
    .unwrap();

    let (exact, _, dhits) = dup_hits(root, tests, alloc);
    blaze_script::expect(SCRIPT, exact == 1 && dhits.values().map(Vec::len).sum::<usize>() == 1, &format!("alpha clone detected: exact={exact}, hits={dhits:?}"));

    let (groups, vhits) = vocab_hits(root, tests, alloc);
    blaze_script::expect(
        SCRIPT,
        groups == 1 && vhits.get("a").is_some_and(|v| v.len() == 1) && vhits.get("b").is_some_and(|v| v.len() == 1),
        &format!("vocab cross-crate duplicate detected: groups={groups}, hits={vhits:?}"),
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
