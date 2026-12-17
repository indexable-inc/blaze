//! dups: workspace duplication & closed-vocabulary drift checker backed by `crates/blaze-lint::dup`.
//!
//! Driver over `blaze_lint::dup::{fingerprint_file, find_duplicates}`, `blaze_lint::scan::vocab`
//! and `blaze_script::ratchet` (replaces the former 6.8K-LOC standalone AST/shingle engine):
//! - `vocab-check` / `vocab-write`: cross-crate repeated `BLAZE_*`/`CARGO_*` env vars, target
//!   triples, and `--flag-name` CLI flags (`tools/ratchets/vocab.txt`, run in `tools/gate.txt`).
//! - `check` / `write` / `summary` / `findings`: alpha-normalized exact clones & MinHash near
//!   clones across workspace crates (`tools/ratchets/dups.txt`, run in `dedup-audit.yaml`).
//! - `jank`: duplicate clusters, orphan modules, giant files and repeated public type names.
//! - `selftest`: planted controls for duplicates, vocab drift and jank.
//!
//!     blaze run -q -p scripts --bin dups -- '{"command": "vocab-check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "check"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
//!     blaze run -q -p scripts --bin dups -- '{"command": "jank"}'
//!     blaze run -q -p scripts --bin dups -- selftest

#![forbid(unsafe_code)]

const DOC: &str = r#"dups: workspace duplication & closed-vocabulary drift checker (`blaze-lint::dup`).

    blaze run -q -p scripts --bin dups -- '{"command": "vocab-check", "base": "<rev>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "vocab-write"}'
    blaze run -q -p scripts --bin dups -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin dups -- '{"command": "write"}'
    blaze run -q -p scripts --bin dups -- '{"command": "summary"}'
    blaze run -q -p scripts --bin dups -- '{"command": "findings"}'
    blaze run -q -p scripts --bin dups -- '{"command": "jank"}'
    blaze run -q -p scripts --bin dups -- selftest

    command   vocab-check | vocab-write | check | write | summary | findings | jank
    jank      top 20 crates and top 20 clusters per kind by wasted tokens, unreachable src files,
              files over 5,000 lines and public struct/enum names shared by crates
              Follows literal paths and concat! with literals or CARGO_MANIFEST_DIR.
              Macro-generated modules and dynamic paths may appear as orphans.
    root      the checkout (".")
    base      the commit the change is against, or null
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    fs,
    path::{Path, PathBuf},
};

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_lint::{
    LintOutput,
    dup::{CloneKind, DuplicateFinding, HealthLimits, find_duplicates, fingerprint_file},
    scan::vocab,
};
use blaze_own::{Alloc, cap};
use blaze_script::{
    TempDir, fail,
    finding::{self, Finding},
    input::{self, Fields, Input, InputError},
    ratchet::{self, Hit, Policy, Run, Tests, Workspaces},
    toml,
};

const SCRIPT: &str = "dups";
const GIANT_FILE_LOC: usize = 5_000;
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
                              # and MinHash near clones), by Cargo package name\n\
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
                &["check", "write", "summary", "findings", "jank", "vocab-check", "vocab-write"],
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

fn source_index(value: u32) -> usize {
    usize::try_from(value).unwrap_or_else(|_| fail(SCRIPT, &format!("source index {value} exceeds usize")))
}

#[inline]
fn byte_to_line(text: &str, byte: usize) -> usize {
    1 + text.bytes().take(byte).filter(|&b| b == b'\n').count()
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

#[path = "thirdparty/walk.rs"]
mod walk;
#[path = "thirdparty/checkout.rs"]
mod checkout;

fn collect_sources(root: &Path, tests: &Tests) -> Vec<SourceFile> {
    let members = Workspaces::load(SCRIPT, root);
    let mut all_paths = walk::rust_files(root, |name| {
        TEST_DIRS.contains(&name) || matches!(name, ".git" | "examples" | "generated")
    });
    all_paths.retain(|parts| parts.last().is_some_and(|name| {
        name != "generated.rs" && !name.ends_with("_generated.rs") && !name.ends_with(".gen.rs")
    }));

    if !members.root.globs.is_empty() || members.apps.as_ref().is_some_and(|a| !a.globs.is_empty()) {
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
    let mut loaded = Vec::new();

    for parts in all_paths {
        let rel = parts.join("/");
        let krate = ratchet::package_of(root, &parts, &mut manifests);
        let full = parts.iter().fold(root.to_path_buf(), |p, s| p.join(s));
        let text = blaze_script::read_text_lossy(&full)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", full.display())));
        if u32::try_from(text.len()).is_err() {
            fail(SCRIPT, &format!("{rel}: source exceeds 32-bit lexer offsets"));
        }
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
                line += sf.text.bytes().skip(counted).take(at - counted).filter(|&b| b == b'\n').count();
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
fn duplicates<'a>(files: &[SourceFile], alloc: Alloc<'a>) -> LintOutput<'a, cap::Vec<DuplicateFinding>> {
    let mut fps = Vec::new();
    for (idx, sf) in files.iter().enumerate() {
        let file_id = u32::try_from(idx).unwrap_or_else(|_| fail(SCRIPT, "too many files for duplicate detection"));
        let file_fps = fingerprint_file(file_id, &sf.text, HealthLimits::DEFAULT.min_dup_tokens, alloc);
        // Fingerprints are emitted in source order. Count each newline just once.
        let mut counted = 0;
        let mut line = 0usize;
        for &fp in file_fps.iter() {
            let start = source_index(fp.range.start);
            let span = sf.text.as_bytes().get(counted..start).unwrap_or_else(|| {
                fail(SCRIPT, &format!("{}: invalid fingerprint span {counted}..{start}", sf.rel_path))
            });
            line += span.iter().filter(|&&b| b == b'\n').count();
            counted = start;
            if !sf.test_lines.get(line).copied().unwrap_or(false) {
                fps.push(fp);
            }
        }
    }
    find_duplicates(&fps, alloc)
}

fn dup_hits(root: &Path, tests: &Tests, alloc: Alloc<'_>) -> (usize, usize, BTreeMap<String, Vec<Hit<String>>>) {
    let files = collect_sources(root, tests);
    let findings = duplicates(&files, alloc);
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
        let sf = files.get(source_index(f.second_file))
            .unwrap_or_else(|| fail(SCRIPT, &format!("unknown duplicate file ID {}", f.second_file)));
        if seen.insert((f.second_file, f.second_range.start)) {
            let line = byte_to_line(&sf.text, source_index(f.second_range.start));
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

/// Resolve workspace-relative edges lexically, including paths through a virtual inline module.
fn normalized(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        if part == std::path::Component::ParentDir {
            out.pop();
        } else {
            out.push(part);
        }
    }
    out
}

/// Register declared targets and return whether to discover binaries under src/bin.
fn crate_roots(root: &Path, dir: &Path, roots: &mut BTreeSet<PathBuf>) -> bool {
    let manifest = root.join(dir).join("Cargo.toml");
    if !manifest.is_file() {
        for name in ["src/lib.rs", "src/main.rs", "build.rs"] {
            roots.insert(dir.join(name));
        }
        return true;
    }
    let text = fs::read_to_string(&manifest)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", manifest.display())));
    let doc = toml::parse(&text)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {}", manifest.display(), e.display(&text))));
    let package = |key: &str| doc.get("package").and_then(|p| p.get(key));
    let enabled = |key: &str| package(key).and_then(toml::Value::as_bool) != Some(false);
    if doc.get("lib").is_some() || enabled("autolib") {
        let path = doc.get("lib").and_then(|lib| lib.get("path")).and_then(toml::Value::as_str);
        roots.insert(normalized(&dir.join(path.unwrap_or("src/lib.rs"))));
    }
    if enabled("build") {
        let path = package("build").and_then(toml::Value::as_str).unwrap_or("build.rs");
        roots.insert(normalized(&dir.join(path)));
    }
    let autobins = enabled("autobins");
    if autobins {
        roots.insert(dir.join("src/main.rs"));
    }
    for target in doc.get("bin").and_then(toml::Value::as_list).into_iter().flatten() {
        if let Some(path) = target.get("path").and_then(toml::Value::as_str) {
            roots.insert(normalized(&dir.join(path)));
        } else if let Some(name) = target.get("name").and_then(toml::Value::as_str) {
            if package("name").and_then(toml::Value::as_str) == Some(name) {
                roots.insert(dir.join("src/main.rs"));
            }
            roots.insert(dir.join(format!("src/bin/{name}.rs")));
            roots.insert(dir.join("src/bin").join(name).join("main.rs"));
        }
    }
    autobins
}

fn string_literal(token: &str) -> Option<&str> {
    let quoted = token.strip_prefix('r').unwrap_or(token).trim_matches('#');
    quoted.strip_prefix('"')?.strip_suffix('"')
}

/// Only resolve known inputs. In particular OUT_DIR is not a source directory.
fn include_path(mut args: &[&str], parent: &Path, krate: &Path) -> Option<PathBuf> {
    if let ["concat", "!", "(", inner @ .., ")"] = args {
        args = inner;
    }
    let mut path = String::new();
    let manifest_relative = if let ["env", "!", "(", key, ")", ",", rest @ ..] = args {
        if string_literal(key)? != "CARGO_MANIFEST_DIR" {
            return None;
        }
        args = rest;
        true
    } else {
        false
    };
    for &part in args {
        if part != "," {
            path.push_str(string_literal(part)?);
        }
    }
    let target = if manifest_relative {
        krate.join(path.trim_start_matches('/'))
    } else {
        parent.join(path)
    };
    Some(normalized(&target))
}

fn group_end(tokens: &[&str], start: usize) -> usize {
    let mut depth = 0usize;
    for (i, &token) in tokens.iter().enumerate().skip(start) {
        match token {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    tokens.len()
}

#[derive(Default)]
struct Items {
    edges: Vec<(PathBuf, bool)>,
    types: Vec<(String, usize)>,
}

fn scan_items(file: &SourceFile, krate: &Path, sibling_modules: bool, explicit: &mut BTreeSet<PathBuf>) -> Items {
    let mut tokens = Vec::new();
    let mut lines = Vec::new();
    let mut at = 0usize;
    let mut line = 1;
    for token in tokenize(&file.text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let piece = file.text.get(at..).and_then(|rest| rest.get(..source_index(token.len)))
            .unwrap_or_else(|| fail(SCRIPT, &format!("{}: invalid token at byte {at}", file.rel_path)));
        if !matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } | TokenKind::Frontmatter { .. })
        {
            tokens.push(piece);
            lines.push(line);
        }
        line += piece.bytes().filter(|&b| b == b'\n').count();
        at += piece.len();
    }

    let path = Path::new(&file.rel_path);
    let parent = path.parent().unwrap_or_else(|| fail(SCRIPT, &format!("no parent for {path:?}")));
    let mut dir = if sibling_modules || path.ends_with("mod.rs") {
        parent.to_owned()
    } else {
        path.with_extension("")
    };
    let mut items = Items::default();
    let mut modules = Vec::new();
    let mut depth = 0usize;
    let mut attr = None;
    let mut i = 0usize;
    while let Some(remaining) = tokens.get(i..).filter(|rest| !rest.is_empty()) {
        let &line = lines.get(i).unwrap_or_else(|| fail(SCRIPT, "missing source line for token"));
        let test = file.test_lines.get(line - 1).copied().unwrap_or(false);
        let path_dir = if modules.is_empty() { parent } else { dir.as_path() };
        match remaining {
            ["#", "[", ..] => {
                let end = group_end(&tokens, i + 1);
                if let Some(["path", "=", lit]) = tokens.get(i + 2..end) {
                    attr = string_literal(lit).map(|name| normalized(&path_dir.join(name)));
                }
                i = end + 1;
                continue;
            }
            ["mod", name, ";", ..] => {
                if let Some(path) = attr.take() {
                    explicit.insert(path.clone());
                    items.edges.push((path, test));
                } else {
                    let name = name.trim_start_matches("r#");
                    items.edges.push((dir.join(format!("{name}.rs")), test));
                    items.edges.push((dir.join(name).join("mod.rs"), test));
                }
            }
            ["mod", name, "{", ..] => {
                let child = attr.take().unwrap_or_else(|| dir.join(name.trim_start_matches("r#")));
                modules.push((depth, dir));
                dir = child;
            }
            ["pub", "struct" | "enum", name, ..] if !test => {
                items.types.push((name.trim_start_matches("r#").to_owned(), line));
            }
            ["include", "!", "(", ..] => {
                let end = group_end(&tokens, i + 2);
                let args = tokens.get(i + 3..end).unwrap_or_else(|| fail(SCRIPT, "invalid include token range"));
                if let Some(path) = include_path(args, parent, krate) {
                    explicit.insert(path.clone());
                    items.edges.push((path, test));
                }
                i = end + 1;
                continue;
            }
            ["macro_rules", "!", _, "(" | "{" | "[", ..] => {
                i = group_end(&tokens, i + 3) + 1;
                continue;
            }
            ["macro", _, opening @ ("(" | "{"), ..] => {
                let end = group_end(&tokens, i + 2);
                i = if *opening == "(" && tokens.get(end + 1) == Some(&"{") {
                    group_end(&tokens, end + 1) + 1
                } else {
                    end + 1
                };
                continue;
            }
            [name, "!", "(" | "{" | "[", ..] if name.starts_with(|c: char| c.is_alphabetic() || c == '_') => {
                i = group_end(&tokens, i + 2) + 1;
                continue;
            }
            ["{", ..] => depth += 1,
            ["}", ..] => {
                depth = depth.saturating_sub(1);
                if modules.last().is_some_and(|m| m.0 == depth) {
                    if let Some((_, enclosing)) = modules.pop() {
                        dir = enclosing;
                    }
                }
            }
            [";", ..] => attr = None,
            _ => {}
        }
        i += 1;
    }
    items
}

type Site = (u32, u32);

#[derive(Default)]
struct Cluster {
    members: Vec<Site>,
    wasted: u64,
}

/// Findings arrive heaviest first. Join components only once per edge that connects
/// two previously separate groups, so a triangle of near matches costs two copies.
fn report_duplicates(files: &[SourceFile], alloc: Alloc<'_>, out: &mut String) -> std::fmt::Result {
    let findings = duplicates(files, alloc);
    let mut by_crate = BTreeMap::<&str, u64>::new();
    let mut sections = String::new();
    for (kind, label) in [(CloneKind::ExactClone, "exact"), (CloneKind::NearClone, "near")] {
        let mut ids = BTreeMap::new();
        let mut groups = Vec::<Cluster>::new();
        for f in findings.iter().filter(|f| f.kind == kind) {
            let first = (f.first_file, f.first_range.start);
            let second = (f.second_file, f.second_range.start);
            let [mut a, mut b] = [first, second].map(|site| {
                *ids.entry(site).or_insert_with(|| {
                    let id = groups.len();
                    groups.push(Cluster { members: vec![site], wasted: 0 });
                    id
                })
            });
            if a == b {
                continue;
            }
            let invalid_id = "invalid duplicate cluster ID";
            if groups.get(a).unwrap_or_else(|| fail(SCRIPT, invalid_id)).members.len()
                < groups.get(b).unwrap_or_else(|| fail(SCRIPT, invalid_id)).members.len()
            {
                std::mem::swap(&mut a, &mut b);
            }
            let smaller = std::mem::take(groups.get_mut(b).unwrap_or_else(|| fail(SCRIPT, invalid_id)));
            // Charge the absorbed group's representative once, even when several
            // near pairs share the same second endpoint.
            let representative = smaller.members.first().and_then(|&(idx, _)| files.get(source_index(idx)))
                .unwrap_or_else(|| fail(SCRIPT, "invalid duplicate cluster representative"));
            let krate = representative.krate.as_str();
            for &site in &smaller.members {
                ids.insert(site, a);
            }
            let larger = groups.get_mut(a).unwrap_or_else(|| fail(SCRIPT, invalid_id));
            larger.members.extend(smaller.members);
            let cost = u64::from(f.wasted_tokens);
            larger.wasted = larger.wasted.checked_add(smaller.wasted)
                .and_then(|total| total.checked_add(cost))
                .unwrap_or_else(|| fail(SCRIPT, "duplicate cluster token total overflow"));
            let total = by_crate.entry(krate).or_default();
            *total = total.checked_add(cost)
                .unwrap_or_else(|| fail(SCRIPT, &format!("{krate}: duplicate token total overflow")));
        }
        groups.retain(|g| !g.members.is_empty());
        groups.sort_by_key(|g| std::cmp::Reverse(g.wasted));
        writeln!(sections, "{label} duplicate clusters ({})", groups.len())?;
        for group in groups.iter().take(20) {
            write!(sections, "  {} wasted tokens", group.wasted)?;
            for &(idx, byte) in &group.members {
                let file = files.get(source_index(idx))
                    .unwrap_or_else(|| fail(SCRIPT, &format!("unknown duplicate file ID {idx}")));
                write!(sections, "  {}:{}", file.rel_path, byte_to_line(&file.text, source_index(byte)))?;
            }
            sections.push('\n');
        }
    }
    let mut ranked: Vec<_> = by_crate.into_iter().collect();
    ranked.sort_by_key(|&(_, wasted)| std::cmp::Reverse(wasted));
    writeln!(out, "Top crates by wasted tokens")?;
    for (name, wasted) in ranked.iter().take(20) {
        writeln!(out, "  {wasted:>8}  {name}")?;
    }
    out.push_str(&sections);
    Ok(())
}

fn reachable(graph: &BTreeMap<PathBuf, Items>, mut todo: Vec<PathBuf>) -> BTreeSet<PathBuf> {
    let mut seen = BTreeSet::new();
    while let Some(path) = todo.pop() {
        let Some(items) = graph.get(&path) else { continue };
        if seen.insert(path) {
            for (child, test) in &items.edges {
                if !test {
                    todo.push(child.clone());
                }
            }
        }
    }
    seen
}

fn giant_files(files: &[SourceFile], limit: usize) -> Vec<(usize, &str)> {
    let mut giants = Vec::new();
    for file in files {
        let loc = file.text.lines().count();
        if loc > limit {
            giants.push((loc, file.rel_path.as_str()));
        }
    }
    giants.sort_by_key(|&(loc, _)| std::cmp::Reverse(loc));
    giants
}

fn jank(root: &Path, tests: &Tests, alloc: Alloc<'_>, limit: usize) -> Result<String, std::fmt::Error> {
    let mut files = collect_sources(root, tests);
    files.retain(|file| {
        !file.text.lines().take(5).any(|line| {
            let line = line.trim_start();
            (line.starts_with("//") || line.starts_with("/*"))
                && (line.contains("@generated") || line.contains("automatically generated"))
        })
    });
    let mut manifests = BTreeMap::new();
    let mut dirs = BTreeMap::new();
    let mut roots = BTreeSet::new();
    let mut graph = BTreeMap::new();
    let mut explicit = BTreeSet::new();
    let mut sources = BTreeMap::new();
    let mut candidates = BTreeSet::new();
    for file in &files {
        let parts: Vec<_> = file.rel_path.split('/').map(str::to_owned).collect();
        let dir = Path::new("crates").join(ratchet::crate_of(root, &parts, &mut manifests));
        let autobins = *dirs.entry(dir.clone()).or_insert_with(|| crate_roots(root, &dir, &mut roots));
        let path = PathBuf::from(&file.rel_path);
        if let Ok(src) = path.strip_prefix(dir.join("src")) {
            candidates.insert(path.clone());
            if autobins && src.strip_prefix("bin").is_ok_and(|bin| {
                bin.components().count() == 1 || (bin.components().count() == 2 && bin.ends_with("main.rs"))
            }) {
                roots.insert(path.clone());
            }
        }
        let items = scan_items(file, &dir, roots.contains(&path), &mut explicit);
        if !items.edges.is_empty() && !roots.contains(&path) && !path.ends_with("mod.rs") {
            sources.insert(path.clone(), (file, dir));
        }
        graph.insert(path, items);
    }
    // A file loaded by #[path] or include! resolves children beside itself. Revisit
    // only those targets with outgoing edges, independent of source traversal order.
    while let Some(path) = explicit.pop_first() {
        if let Some((file, dir)) = sources.remove(&path) {
            graph.insert(path, scan_items(file, &dir, true, &mut explicit));
        }
    }
    drop(sources);
    let mut test_roots = Vec::new();
    for items in graph.values() {
        for (child, test) in &items.edges {
            if *test {
                test_roots.push(child.clone());
            }
        }
    }
    let live = reachable(&graph, roots.into_iter().collect());
    let test_only = reachable(&graph, test_roots);
    files.retain(|f| {
        let path = Path::new(&f.rel_path);
        live.contains(path) || !test_only.contains(path)
    });

    let mut out = String::new();
    report_duplicates(&files, alloc, &mut out)?;
    let mut orphans = Vec::new();
    let mut names = BTreeMap::<&str, BTreeMap<&str, Vec<(&str, usize)>>>::new();
    for file in &files {
        let path = Path::new(&file.rel_path);
        if candidates.contains(path) && !live.contains(path) {
            orphans.push(&file.rel_path);
        }
        let items = graph.get(path).unwrap_or_else(|| fail(SCRIPT, &format!("missing graph entry for {path:?}")));
        for (name, line) in &items.types {
            names.entry(name).or_default().entry(&file.krate).or_default().push((&file.rel_path, *line));
        }
    }
    orphans.sort_unstable();
    writeln!(out, "Orphaned source files ({})", orphans.len())?;
    for path in orphans {
        writeln!(out, "  {path}")?;
    }
    let giants = giant_files(&files, limit);
    writeln!(out, "Giant files over {limit} LOC ({})", giants.len())?;
    for (loc, path) in giants {
        writeln!(out, "  {loc} LOC  {path}")?;
    }
    let mut collisions: Vec<_> = names.into_iter().filter(|(_, crates)| crates.len() >= 2).collect();
    collisions.sort_by_key(|(_, crates)| std::cmp::Reverse(crates.len()));
    writeln!(out, "Cross-crate public type collisions ({})", collisions.len())?;
    for (name, crates) in collisions {
        write!(out, "  {name} ({} crates)", crates.len())?;
        for (krate, sites) in crates {
            for (path, line) in sites {
                write!(out, "  {krate} {path}:{line}")?;
            }
        }
        out.push('\n');
    }
    Ok(out)
}

fn main_with(tests: &Tests, args: &Args, alloc: Alloc<'_>) {
    let (root, base) = checkout::resolve(SCRIPT, &args.root, args.base.as_deref());
    match args.command.as_str() {
        "jank" => print!("{}", jank(&root, tests, alloc, GIANT_FILE_LOC)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("formatting jank report: {e}")))),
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
                base: base.as_deref(),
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
                base: base.as_deref(),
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
                    list.iter().map(move |h| Finding {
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
    run_selftest(tests, alloc).unwrap_or_else(|e| fail(SCRIPT, &format!("selftest fixture: {e}")));
}

fn run_selftest(tests: &Tests, alloc: Alloc<'_>) -> std::io::Result<()> {
    let tmp = TempDir::new("dups-selftest-")?;
    let root = tmp.path();
    fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = [\"crates/a\", \"crates/b\"]\n")?;
    fs::create_dir_all(root.join("crates/a/src"))?;
    fs::create_dir_all(root.join("crates/b/src"))?;
    fs::write(
        root.join("crates/a/Cargo.toml"),
        "[package]\nname = 'a'\n[[bin]]\nname = 'custom'\npath = 'src/custom.rs'\n",
    )?;
    fs::write(
        root.join("crates/b/Cargo.toml"),
        "[package]\nname = 'b'\nautobins = false\nbuild = 'src/bootstrap.rs'\n[lib]\npath = 'src/entry.rs'\n",
    )?;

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
pub const ONLY_IN_B_TESTS: &str = "BLAZE_ONLY_TEST";
mod tree;
#[path = "renamed.rs"]
pub mod actual;
include!("direct.rs");
include!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/", "joined.rs"));
mod inline { mod child; }
// mod orphan;
/* include!("orphan.rs"); */
const TEXT: &str = "mod orphan;";
pub struct Shared;
pub enum TestOnly {}
pub struct Fake;
"#,
    )?;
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
pub enum Shared {}
// pub struct Fake;
const TEXT: &str = "pub struct Fake;";
macro_rules! fake { () => { pub struct Fake; } }
fake_input! { pub enum Fake {} }
#[cfg(test)]
mod tests {
    pub struct TestOnly;
    pub fn test_env() -> &'static str { "BLAZE_ONLY_TEST" }
}
"#,
    )?;

    let (exact, _, dhits) = dup_hits(root, tests, alloc);
    blaze_script::expect(SCRIPT, exact == 1 && dhits.values().map(Vec::len).sum::<usize>() == 1, &format!("alpha clone detected: exact={exact}, hits={dhits:?}"));

    let (groups, vhits) = vocab_hits(root, tests, alloc);
    blaze_script::expect(
        SCRIPT,
        groups == 1 && ["a", "b"].into_iter().all(|name| {
            matches!(vhits.get(name).map(Vec::as_slice), Some([hit]) if hit.what == "[vocab:env] \"BLAZE_SHARED_ENV\"")
        }),
        &format!("vocab cross-crate duplicate detected: groups={groups}, hits={vhits:?}"),
    );
    fs::write(root.join("crates/a/build.rs"), "include!(\"src/build_input.rs\");")?;
    fs::write(root.join("crates/b/src/entry.rs"), "mod lib;\n")?;
    fs::write(root.join("crates/b/src/bootstrap.rs"), "")?;
    fs::write(root.join("crates/b/src/main.rs"), "")?;
    let src = root.join("crates/a/src");
    for (name, text) in [
        ("tree.rs", "mod branch;"),
        ("tree/branch/mod.rs", "mod leaf;"),
        ("tree/branch/leaf.rs", ""),
        ("inline/child.rs", ""),
        ("renamed.rs", "mod sibling;"),
        ("sibling.rs", ""),
        ("direct.rs", "mod included_child;"),
        ("included_child.rs", ""),
        ("joined.rs", ""),
        ("custom.rs", "mod helper;"),
        ("helper.rs", ""),
        ("bin/tool.rs", ""),
        ("build_input.rs", ""),
        ("tables.rs", "// @generated\npub enum Fake {}\n"),
        ("orphan.rs", "mod detached;"),
        ("orphan/detached.rs", ""),
        ("generated/skip.rs", "pub struct TestOnly;"),
        ("examples/skip.rs", ""),
        ("huge_tests.rs", ""),
    ] {
        let path = src.join(name);
        fs::create_dir_all(path.parent().ok_or_else(|| std::io::Error::other(format!("no parent for {path:?}")))?)?;
        fs::write(path, text)?;
    }
    let report = jank(root, tests, alloc, 1).unwrap_or_else(|e| fail(SCRIPT, &format!("formatting jank report: {e}")));
    for control in [
        "Top crates by wasted tokens\n",
        "exact duplicate clusters (1)\n  ",
        "wasted tokens  crates/a/src/lib.rs:2  crates/b/src/lib.rs:2",
        "Orphaned source files (3)\n  crates/a/src/orphan.rs\n  crates/a/src/orphan/detached.rs\n  crates/b/src/main.rs\n",
        "Giant files over 1 LOC (2)",
        "LOC  crates/a/src/lib.rs",
        "LOC  crates/b/src/lib.rs",
        "Cross-crate public type collisions (1)\n  Shared (2 crates)  a crates/a/src/lib.rs:",
        "  b crates/b/src/lib.rs:",
    ] {
        blaze_script::expect(SCRIPT, report.contains(control), &format!("missing {control:?} in {report}"));
    }
    blaze_script::expect(SCRIPT, !report.contains("TestOnly") && !report.contains("Fake"), &report);
    println!("{SCRIPT} selftest: ok");
    Ok(())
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
