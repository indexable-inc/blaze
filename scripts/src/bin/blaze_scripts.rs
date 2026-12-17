//! blaze-scripts: single multicall binary dispatching all active gate scripts (`tools/gate.txt`)
//! plus batch runners (`selftests`, `ledgers`, `structure`, `ratchets`) for `tools/gate.txt`.
//!
//! Invocation:
//! - Via symlink whose basename matches a bundled script (e.g. `$BLAZE_SCRIPTS/docs check`):
//!   dispatches directly to that script with `argv[1..]`.
//! - Directly as `blaze-scripts <script> [args...]` or `blaze_scripts <script> [args...]`.
//! - Batch modes (called by `tools/gate.txt`):
//!   - `blaze_scripts selftests [--shard <i/N>]` — runs active gate script selftests (full or LPT shard).
//!   - `blaze_scripts ledgers [--shard <i/N>]` — runs reality, kb, docs, invariants, lean
//!     sources, lint table, and hash domains (full or weighted-LPT shard).
//!   - `blaze_scripts structure '<json>'` — checks the toolchain pin and runs homes (`all`), thirdparty (`all`), and layouts
//!     (`check`), forwarding optional `base` and `root`.
//!   - `blaze_scripts ratchets '<json>'` — runs allocs (`check`), untyped (`check`), and dups
//!     (`vocab-check`), forwarding optional `base` and `root`.
//! - Any unknown name exits 1 listing all supported scripts (no silent fallback).

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::Path,
    time::Instant,
};

use blaze_script::input::{self, Fields, Input, InputError};

#[path = "allocs.rs"]
mod allocs;
#[path = "ambient.rs"]
mod ambient;
#[path = "thirdparty/checkout.rs"]
mod checkout;
#[path = "docs.rs"]
mod docs;
#[path = "domains.rs"]
mod domains;
#[path = "dups.rs"]
mod dups;
#[path = "gate.rs"]
mod gate;
#[path = "homes.rs"]
mod homes;
#[path = "invariants.rs"]
mod invariants;
#[path = "kb.rs"]
mod kb;
#[path = "layouts.rs"]
mod layouts;
#[path = "lean_gate.rs"]
mod lean_gate;
#[path = "lint_ratchet.rs"]
mod lint_ratchet;
#[path = "lint_table.rs"]
mod lint_table;
#[path = "reality.rs"]
mod reality;
#[path = "thirdparty.rs"]
mod thirdparty;
#[path = "untyped.rs"]
mod untyped;

type Entry = fn(&[String]);

/// All 16 active gate scripts in sorted order (read by `.github/actions/script/bins.sh scripts`).
const SCRIPTS: &[(&str, Entry)] = &[
    ("allocs", allocs::run_cli),
    ("ambient", ambient::run_cli),
    ("docs", docs::run_cli),
    ("domains", domains::run_cli),
    ("dups", dups::run_cli),
    ("gate", gate::run_cli),
    ("homes", homes::run_cli),
    ("invariants", invariants::run_cli),
    ("kb", kb::run_cli),
    ("layouts", layouts::run_cli),
    ("lean_gate", lean_gate::run_cli),
    ("lint_ratchet", lint_ratchet::run_cli),
    ("lint_table", lint_table::run_cli),
    ("reality", reality::run_cli),
    ("thirdparty", thirdparty::run_cli),
    ("untyped", untyped::run_cli),
];

struct BatchArgs {
    root: String,
    base: Option<String>,
}

impl Input for BatchArgs {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<BatchArgs, InputError> {
        f.one_of("command", &["all"], None)?;
        Ok(BatchArgs {
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

fn json_cmd(command: &str, root: &str, base: Option<&str>) -> String {
    use blaze_script::json::{object, text, to_string};

    let mut fields = vec![("command", text(command)), ("root", text(root))];
    if let Some(commit) = base {
        fields.push(("base", text(commit)));
    }
    to_string(&object(fields))
}

/// Parses `<index>/<total>` (0-based `index < total`, `total > 0`) for `--shard`.
fn parse_shard(spec: &str) -> Option<(usize, usize)> {
    let (left, right) = spec.split_once('/')?;
    let shard: usize = left.parse().ok()?;
    let total: usize = right.parse().ok()?;
    (total > 0 && shard < total).then_some((shard, total))
}

/// Parses optional `--shard <index>/<total>` arguments for batch modes.
fn parse_batch_shard(cmd: &str, args: &[String]) -> (usize, usize) {
    match args {
        [] => (0, 1),
        [flag, spec] if flag == "--shard" => match parse_shard(spec) {
            Some(parsed) => parsed,
            None => {
                eprintln!("usage: blaze-scripts {cmd} [--shard <i/N>] (bad shard `{spec}`)");
                std::process::exit(1);
            }
        },
        _ => {
            eprintln!("usage: blaze-scripts {cmd} [--shard <i/N>]");
            std::process::exit(1);
        }
    }
}

/// Snake-draft LPT partition of `SELFTESTS` across `total` shards so each shard gets balanced load
/// with zero intra-process JIT stub-binding contention.
fn snake_shard(shard: usize, total: usize) -> Vec<&'static str> {
    let mut picked = Vec::new();
    for (rank, &name) in SELFTESTS.iter().enumerate() {
        let round = rank / total;
        let slot = if round % 2 == 0 { rank % total } else { total - 1 - (rank % total) };
        if slot == shard {
            picked.push(name);
        }
    }
    picked
}

/// LPT (heaviest-first) dispatch priority for `run_selftests`: keeps `lint_ratchet` and `dups`
/// (both `blaze-parse`/`blaze-lint` users) in the same 4-way snake shard so the parser is cold-loaded
/// in only one shard while every shard stays ~46-62 s (<1/3 of the 180 s budget).
const SELFTESTS: &[&str] = &[
    "lint_ratchet",
    "ambient",
    "untyped",
    "thirdparty",
    "allocs",
    "kb",
    "homes",
    "dups",
    "gate",
    "invariants",
    "reality",
    "lean_gate",
    "lint_table",
    "docs",
    "layouts",
];

fn run_selftests(args: &[String]) {
    let (shard, total) = parse_batch_shard("selftests", args);
    let start = Instant::now();
    let one = [String::from("selftest")];
    let picked = snake_shard(shard, total);
    for &name in &picked {
        let t0 = Instant::now();
        batch_entry(name)(&one);
        println!("selftests: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
    }
    if total == 1 {
        println!("selftests: all {} passed in {:.2} s", picked.len(), start.elapsed().as_secs_f64());
    } else {
        println!("selftests[{shard}/{total}]: {} passed in {:.2} s", picked.len(), start.elapsed().as_secs_f64());
    }
}

/// Relative costs for the gate's four ledger shards. The heaviest runs alone on shard 0.
const LEDGERS: &[(&str, &str, u32)] = &[
    ("invariants", r#"{"command": "check"}"#, 55),
    ("kb", r#"{"command": "check", "max_stale": 0, "max_facts_bytes": 65536, "strict_crates": true}"#, 20),
    ("domains", r#"{"root": "."}"#, 16),
    ("reality", r#"{"command": "check"}"#, 12),
    ("docs", "check", 10),
    ("lint_table", r#"{"command": "check"}"#, 3),
    ("lean_gate", r#"{"command": "sources"}"#, 3),
];

/// Weighted LPT (heaviest-first into least-loaded shard) partition of `LEDGERS` across `total`
/// shards so each shard gets balanced load with zero intra-process JIT stub-binding contention.
fn ledger_shard(shard: usize, total: usize) -> Vec<usize> {
    let mut order: Vec<_> = LEDGERS.iter().enumerate().collect();
    // Stable sorting keeps equal weights in declaration order.
    order.sort_by_key(|(_, entry)| std::cmp::Reverse(entry.2));
    // Extra shards cannot receive work. Never allocate by an untrusted shard count.
    let total = total.min(LEDGERS.len());
    let mut loads = vec![0u64; total];
    let mut picked = Vec::new();
    for (idx, &(_, _, weight)) in order {
        let Some((best, load)) = loads.iter_mut().enumerate().min_by_key(|(_, load)| **load) else {
            blaze_script::fail("blaze_scripts", "cannot distribute ledgers across zero shards");
        };
        *load += u64::from(weight);
        if best == shard {
            picked.push(idx);
        }
    }
    picked
}

fn run_ledgers(args: &[String]) {
    let (shard, total) = parse_batch_shard("ledgers", args);
    let start = Instant::now();
    let picked = ledger_shard(shard, total);
    for &idx in &picked {
        let Some(&(name, arg, _)) = LEDGERS.get(idx) else {
            blaze_script::fail("blaze_scripts", &format!("invalid ledger index {idx}"));
        };
        let t0 = Instant::now();
        batch_entry(name)(&[arg.to_owned()]);
        println!("ledgers: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
    }
    if total == 1 {
        println!("ledgers: all {} passed in {:.2} s", picked.len(), start.elapsed().as_secs_f64());
    } else {
        println!("ledgers[{shard}/{total}]: {} passed in {:.2} s", picked.len(), start.elapsed().as_secs_f64());
    }
}

fn parse_batch(script: &str, args: &[String]) -> BatchArgs {
    let [one] = args else {
        eprintln!("usage: blaze-scripts {script} '{{\"command\":\"all\",\"root\":\".\",\"base\":\"<ref>\"}}' (root and base optional)");
        std::process::exit(1);
    };
    let it = input::parse::<BatchArgs>(one, script);
    let (root, base) = checkout::resolve(script, &it.root, it.base.as_deref());
    let root = root.into_os_string().into_string()
        .unwrap_or_else(|bad| blaze_script::fail(script, &format!("non-UTF-8 checkout root {bad:?}")));
    BatchArgs { root, base }
}

fn collect_bstd_dirs(root: &Path) -> Vec<String> {
    let crates_root = root.join("crates");
    let mut stack = vec![(crates_root, String::from("crates"))];
    let mut pkg_dir: BTreeMap<String, String> = BTreeMap::new();
    let mut deps: BTreeMap<String, Vec<String>> = BTreeMap::new();

    while let Some((dir, rel)) = stack.pop() {
        let manifest = dir.join("Cargo.toml");
        let exists = manifest.try_exists()
            .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {e}", manifest.display())));
        if exists {
            let text = std::fs::read_to_string(&manifest)
                .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {e}", manifest.display())));
            let doc = blaze_script::toml::parse(&text)
                .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {}", manifest.display(), e.display(&text))));
            if let Some(pkg_name) = doc
                .get("package")
                .and_then(blaze_script::toml::Value::as_map)
                .and_then(|p| p.get("name"))
                .and_then(blaze_script::toml::Value::as_str)
            {
                pkg_dir.insert(pkg_name.to_owned(), rel.clone());
                // toolchain_cut resolves blaze-std with default features, including
                // optional dependencies activated through named feature groups.
                let mut enabled = BTreeSet::new();
                if pkg_name == "blaze-std" {
                    if let Some(features) = doc.get("features").and_then(blaze_script::toml::Value::as_map) {
                        // A dependency and a feature can share a name. Activating
                        // dep:x must not suppress traversal of a later feature x.
                        let mut visited = BTreeSet::new();
                        let mut pending = vec!["default"];
                        while let Some(feature) = pending.pop() {
                            if !visited.insert(feature) {
                                continue;
                            }
                            if let Some(items) = features.get(feature).and_then(blaze_script::toml::Value::as_list) {
                                for item in items {
                                    let name = item.as_str().unwrap_or_else(|| blaze_script::fail("toolchain_pin", "invalid blaze-std feature"));
                                    if let Some(dep) = name.strip_prefix("dep:") {
                                        enabled.insert(dep);
                                    } else if let Some((dep, _)) = name.split_once('/') {
                                        if !dep.ends_with('?') {
                                            enabled.insert(dep);
                                        }
                                    } else {
                                        pending.push(name);
                                    }
                                }
                            } else if feature != "default" {
                                // An implicit feature enables its optional dependency.
                                enabled.insert(feature);
                            }
                        }
                    }
                }
                let entry = deps.entry(pkg_name.to_owned()).or_default();
                let mut push_deps = |table: &blaze_script::toml::Table| {
                    for (k, v) in table.iter() {
                        if let Some(m) = v.as_map() {
                            if m.get("optional").and_then(blaze_script::toml::Value::as_bool) == Some(true) && !enabled.contains(k) {
                                continue;
                            }
                            let dep_name = m.get("package").and_then(blaze_script::toml::Value::as_str).unwrap_or(k);
                            entry.push(dep_name.to_owned());
                        } else {
                            entry.push(k.to_owned());
                        }
                    }
                };
                if let Some(d) = doc.get("dependencies").and_then(blaze_script::toml::Value::as_map) {
                    push_deps(d);
                }
                if let Some(targets) = doc.get("target").and_then(blaze_script::toml::Value::as_map) {
                    for (_, cfg_val) in targets.iter() {
                        if let Some(d) = cfg_val
                            .as_map()
                            .and_then(|t| t.get("dependencies"))
                            .and_then(blaze_script::toml::Value::as_map)
                        {
                            push_deps(d);
                        }
                    }
                }
            }
            continue;
        }
        let entries = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {e}", dir.display())));
        for entry in entries {
            let ent = entry.unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {e}", dir.display())));
            let ft = ent.file_type().unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("{}: {e}", ent.path().display())));
            if !ft.is_dir() {
                continue;
            }
            let name = ent.file_name();
            let name_str = name.to_str().unwrap_or_else(|| blaze_script::fail("toolchain_pin", &format!("non-UTF-8 directory {:?}", ent.path())));
            if name_str.starts_with('.') || matches!(name_str, "target" | "tests" | "benches" | "examples" | "vendor") {
                continue;
            }
            stack.push((ent.path(), format!("{rel}/{name_str}")));
        }
    }

    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut dirs: Vec<String> = Vec::new();
    queue.push_back(String::from("blaze-std"));
    while let Some(pkg) = queue.pop_front() {
        if !seen.insert(pkg.clone()) {
            continue;
        }
        if let Some(dir) = pkg_dir.get(&pkg) {
            dirs.push(dir.clone());
            if let Some(children) = deps.get(&pkg) {
                for child in children {
                    if !seen.contains(child) {
                        queue.push_back(child.clone());
                    }
                }
            }
        }
    }
    dirs.sort();
    dirs.dedup();
    dirs
}

fn is_toolchain_input(path: &str, bstd_dirs: &[String]) -> bool {
    if path.split('/').any(|seg| seg.starts_with('.') || seg == "target") {
        return false;
    }
    if path.starts_with("library/") || path == "pins/answers/rustc.json" || path == "pins/answers/own_targets.json" {
        return true;
    }
    bstd_dirs.iter().any(|dir| path.strip_prefix(dir.as_str()).is_some_and(|rest| rest.starts_with('/')))
}

fn pin_refresh_range(root: &Path) -> String {
    let log = checkout::git(root, &["log", "-n", "1", "--format=%H", "--", "crates/blaze-toolchain/PINNED"])
        .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &e));
    let pin_commit = log.trim();
    if pin_commit.is_empty() {
        blaze_script::fail("toolchain_pin", "no commit found for crates/blaze-toolchain/PINNED");
    }
    format!("{pin_commit}..HEAD")
}

fn diff_changed_paths(root: &Path, range: &str) -> Vec<String> {
    let paths = checkout::git(root, &["diff", "--no-ext-diff", "--relative", "--name-only", "-z", "--no-renames", range, "--"])
        .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &e));
    paths.split_terminator('\0').map(str::to_owned).collect()
}

fn check_toolchain_pin(root: &Path, base: Option<&str>) {
    let pin_path = root.join("crates/blaze-toolchain/PINNED");
    let raw = std::fs::read_to_string(&pin_path)
        .unwrap_or_else(|e| blaze_script::fail("toolchain_pin", &format!("missing {}: {e}", pin_path.display())));
    let pinned = raw.trim();
    if pinned.len() != 64 || !pinned.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        blaze_script::fail("toolchain_pin", &format!("crates/blaze-toolchain/PINNED ({pinned:?}) must be 64 lower-case hex digits"));
    }

    let mut range = match base {
        Some(b) => format!("{b}..HEAD"),
        None => pin_refresh_range(root),
    };

    let mut changed = diff_changed_paths(root, &range);
    if base.is_some() && changed.iter().any(|p| p == "crates/blaze-toolchain/PINNED") {
        // A refresh covers changes through its commit. Check for input changes after it.
        range = pin_refresh_range(root);
        changed = diff_changed_paths(root, &range);
    }
    let bstd_dirs = collect_bstd_dirs(root);
    if bstd_dirs.is_empty() {
        blaze_script::fail("toolchain_pin", "failed to resolve default blaze-std crate closure");
    }
    let stale: Vec<&str> =
        changed.iter().map(String::as_str).filter(|p| is_toolchain_input(p, &bstd_dirs)).collect();
    if !stale.is_empty() {
        let preview: Vec<&str> = stale.iter().copied().take(20).collect();
        blaze_script::fail(
            "toolchain_pin",
            &format!(
                "crates/blaze-toolchain/PINNED ({:.12}) is stale: {} toolchain input file(s) changed in {range} without refreshing PINNED:\n  {}\nrefresh via: blaze run -q -p scripts-release --bin toolchain_cut -- '{{\"tree\": \".\", \"shelf\": \"/tmp/tc-shelf\", \"registry\": \"/tmp/tc-registry\", \"write_pin\": true, \"fetch\": true}}'",
                pinned,
                stale.len(),
                preview.join("\n  "),
            ),
        );
    }
}

const STRUCTURE: &[(&str, &str)] = &[("homes", "all"), ("thirdparty", "all"), ("layouts", "check")];
const RATCHETS: &[(&str, &str)] = &[("allocs", "check"), ("untyped", "check"), ("dups", "vocab-check")];

fn run_batch(script: &str, args: &[String], steps: &[(&str, &str)]) {
    let it = parse_batch(script, args);
    let start = Instant::now();
    let mut count = steps.len();
    if script == "structure" {
        check_toolchain_pin(Path::new(&it.root), it.base.as_deref());
        println!("structure: toolchain_pin ok ({:.2} s)", start.elapsed().as_secs_f64());
        count += 1;
    }
    for &(name, command) in steps {
        let t0 = Instant::now();
        batch_entry(name)(&[json_cmd(command, &it.root, it.base.as_deref())]);
        println!("{script}: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
    }
    println!("{script}: all {count} passed in {:.2} s", start.elapsed().as_secs_f64());
}

/// Extracts the command basename from `argv[0]`, stripping directory separators and optional `.exe`.
fn argv0_name(argv0: &str) -> &str {
    let base = argv0.rsplit(['/', '\\']).next().unwrap_or(argv0);
    base.strip_suffix(".exe").unwrap_or(base)
}

/// Looks up a script entry point by exact name.
fn lookup(name: &str) -> Option<Entry> {
    let Ok(idx) = SCRIPTS.binary_search_by_key(&name, |(k, _)| *k) else {
        return None;
    };
    let Some(&(_, entry)) = SCRIPTS.get(idx) else {
        blaze_script::fail("blaze_scripts", &format!("invalid script index {idx} for {name:?}"));
    };
    Some(entry)
}

fn batch_entry(name: &str) -> Entry {
    lookup(name).unwrap_or_else(|| blaze_script::fail("blaze_scripts", &format!("unknown batch member {name:?}")))
}

fn usage() -> String {
    let names: Vec<&str> = SCRIPTS.iter().map(|&(name, _)| name).collect();
    format!(
        "usage: blaze-scripts <script> [args...]\n\
         \x20  or: <symlink-named-script> [args...]\n\
         \x20  or: blaze-scripts <selftests|ledgers> [--shard <i/N>]\n\
         \x20  or: blaze-scripts <structure|ratchets> '{{\"command\":\"all\"}}' (optional root and base)\n\n\
         supported scripts ({}): {}",
        names.len(), names.join(", "),
    )
}

fn main() {
    let all: Vec<String> = std::env::args_os()
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail("blaze_scripts", &format!("non-UTF-8 argument {bad:?}"))))
        .collect();
    let Some((program, args)) = all.split_first() else {
        blaze_script::fail("blaze_scripts", "missing invocation name");
    };
    let invoked = argv0_name(program);
    if let Some(entry) = lookup(invoked) {
        entry(args);
        return;
    }
    if invoked == "blaze-scripts" || invoked == "blaze_scripts" || invoked == "scripts" {
        let Some((sub, args)) = args.split_first() else {
            eprintln!("{}", usage());
            std::process::exit(1);
        };
        match sub.as_str() {
            "--help" | "-h" if args.is_empty() => println!("{}", usage()),
            "selftests" => run_selftests(args),
            "ledgers" => run_ledgers(args),
            "structure" => run_batch(sub, args, STRUCTURE),
            "ratchets" => run_batch(sub, args, RATCHETS),
            name => match lookup(name) {
                Some(entry) => entry(args),
                None => {
                    eprintln!("blaze-scripts: unknown script {name:?}\n\n{}", usage());
                    std::process::exit(1);
                }
            },
        }
        return;
    }
    eprintln!("blaze-scripts: unknown invocation name {invoked:?}\n\n{}", usage());
    std::process::exit(1);
}

#[cfg(test)]
mod tests {
    use super::{
        BTreeSet, BatchArgs, LEDGERS, RATCHETS, SCRIPTS, STRUCTURE, argv0_name, input, json_cmd, ledger_shard, lookup, parse_shard, snake_shard,
    };

    #[test]
    fn argv0_name_strips_paths_and_exe() {
        assert_eq!(argv0_name("docs"), "docs");
        assert_eq!(argv0_name("/tmp/runner/blaze-scripts/docs"), "docs");
        assert_eq!(argv0_name("./reality"), "reality");
        assert_eq!(argv0_name(r"C:\runner\blaze-scripts\gate.exe"), "gate");
        assert_eq!(argv0_name("/usr/local/bin/blaze-scripts.exe"), "blaze-scripts");
    }

    #[test]
    fn batch_json_round_trips_special_paths_and_optional_base() {
        let root = "a\\b\"c\nδ";
        for base in [None, Some("deadbeef")] {
            let raw = json_cmd("all", root, base);
            let parsed = input::parse::<BatchArgs>(&raw, "batch");
            assert_eq!(parsed.root, root);
            assert_eq!(parsed.base.as_deref(), base);
        }
    }

    #[test]
    fn scripts_table_is_sorted_unique_and_complete() {
        assert_eq!(SCRIPTS.len(), 16);
        for pair in SCRIPTS.windows(2) {
            assert!(pair[0].0 < pair[1].0, "SCRIPTS must be strictly sorted: {} >= {}", pair[0].0, pair[1].0);
        }
        for (name, _) in SCRIPTS {
            assert!(lookup(name).is_some(), "lookup failed for {name}");
        }
        for &(name, _) in STRUCTURE.iter().chain(RATCHETS.iter()) {
            assert!(lookup(name).is_some(), "batch entry {name} missing from SCRIPTS");
        }
        assert!(lookup("nonexistent").is_none());
        assert!(lookup("blaze-scripts").is_none());
    }

    #[test]
    fn selftest_dispatch_order_covers_all_entries_once() {
        // domains uses #[cfg(test)] and has no CLI selftest.
        let expected: BTreeSet<&str> = SCRIPTS.iter().map(|&(name, _)| name).filter(|&name| name != "domains").collect();
        for total in [1usize, 2, 3, 4] {
            let mut seen = BTreeSet::new();
            for shard in 0..total {
                for name in snake_shard(shard, total) {
                    assert!(seen.insert(name), "duplicate selftest {name} in {total}-shard split");
                }
            }
            assert_eq!(seen, expected);
        }
        assert_eq!(parse_shard("0/4"), Some((0, 4)));
        assert_eq!(parse_shard("3/4"), Some((3, 4)));
        assert_eq!(parse_shard("4/4"), None);
        assert_eq!(parse_shard("0/0"), None);
    }

    #[test]
    fn ledger_shard_covers_all_entries_once_and_balances_two_way() {
        assert_eq!(LEDGERS.len(), 7);
        let mut names = BTreeSet::new();
        for &(name, _, weight) in LEDGERS {
            assert!(lookup(name).is_some(), "ledger entry {name} missing from SCRIPTS");
            assert!(names.insert(name), "duplicate ledger entry {name}");
            assert!(weight > 0, "ledger {name} must have positive LPT weight");
        }
        for total in [1usize, 2, 3, 4] {
            let mut seen = BTreeSet::new();
            for shard in 0..total {
                for idx in ledger_shard(shard, total) {
                    assert!(idx < LEDGERS.len(), "out-of-range ledger idx {idx}");
                    assert!(seen.insert(idx), "duplicate ledger idx {idx} in {total}-shard split");
                }
            }
            assert_eq!(seen.len(), LEDGERS.len(), "missing ledger in {total}-shard split");
        }
        let s0: Vec<&str> = ledger_shard(0, 2).into_iter().map(|i| LEDGERS[i].0).collect();
        let s1: Vec<&str> = ledger_shard(1, 2).into_iter().map(|i| LEDGERS[i].0).collect();
        assert_eq!(s0, vec!["invariants", "lint_table", "lean_gate"]);
        assert_eq!(s1, vec!["kb", "domains", "reality", "docs"]);
        assert_eq!(parse_shard("0/2"), Some((0, 2)));
        assert_eq!(parse_shard("1/2"), Some((1, 2)));
        assert_eq!(parse_shard("2/2"), None);
    }
}
