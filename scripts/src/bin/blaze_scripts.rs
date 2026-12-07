//! blaze-scripts: single multicall binary dispatching all active gate scripts (`tools/gate.txt`)
//! plus single-process batch runners (`selftests`, `ledgers`, `structure`, `ratchets`) so the gate
//! runs 100% of its invariants in 6 parallel rows instead of 39 cold-started processes.
//!
//! Invocation:
//! - Via symlink whose basename matches a bundled script (e.g. `$BLAZE_SCRIPTS/docs check`):
//!   dispatches directly to that script with `argv[1..]`.
//! - Directly as `blaze-scripts <script> [args...]` or `blaze_scripts <script> [args...]`.
//! - Batch modes (called by `tools/gate.txt`):
//!   - `blaze_scripts selftests` — runs every active gate script's `selftest` in one process.
//!   - `blaze_scripts ledgers` — runs rules, reality, kb, docs, invariants, lean sources, lint
//!     table, hash domains, and shaders stale in one process.
//!   - `blaze_scripts structure '<json>'` — runs homes (`all`), thirdparty (`all`), and layouts
//!     (`check`), forwarding optional `base` and `root`.
//!   - `blaze_scripts ratchets '<json>'` — runs allocs (`check`), untyped (`check`), and dups
//!     (`vocab-check`), forwarding optional `base` and `root`.
//! - Any unknown name exits 1 listing all supported scripts (no silent fallback).

use std::time::Instant;

use blaze_script::input::{self, Fields, Input, InputError};

#[path = "allocs.rs"]
mod allocs;
#[path = "ambient.rs"]
mod ambient;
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
#[path = "rules.rs"]
mod rules;
#[path = "shaders.rs"]
mod shaders;
#[path = "thirdparty.rs"]
mod thirdparty;
#[path = "untyped.rs"]
mod untyped;

type Entry = fn(&[String]);

/// All 18 active gate scripts in sorted order (read by `.github/actions/script/bins.sh scripts`).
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
    ("rules", rules::run_cli),
    ("shaders", shaders::run_cli),
    ("thirdparty", thirdparty::run_cli),
    ("untyped", untyped::run_cli),
];

/// Every active gate script exposing a CLI `selftest` (sorted; `domains` uses `#[cfg(test)]`).
const SELFTESTS: &[(&str, Entry)] = &[
    ("allocs", allocs::run_cli),
    ("ambient", ambient::run_cli),
    ("docs", docs::run_cli),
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
    ("rules", rules::run_cli),
    ("shaders", shaders::run_cli),
    ("thirdparty", thirdparty::run_cli),
    ("untyped", untyped::run_cli),
];

struct BatchArgs {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for BatchArgs {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<BatchArgs, InputError> {
        Ok(BatchArgs {
            command: f.one_of("command", &["all"], None)?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn json_cmd(command: &str, root: &str, base: Option<&str>) -> String {
    match base {
        Some(b) => format!(
            "{{\"command\": \"{}\", \"root\": \"{}\", \"base\": \"{}\"}}",
            json_escape(command),
            json_escape(root),
            json_escape(b),
        ),
        None => format!("{{\"command\": \"{}\", \"root\": \"{}\"}}", json_escape(command), json_escape(root)),
    }
}

fn run_selftests(args: &[String]) {
    if !args.is_empty() {
        eprintln!("usage: blaze-scripts selftests");
        std::process::exit(1);
    }
    let start = Instant::now();
    let one = [String::from("selftest")];
    for &(name, entry) in SELFTESTS {
        let t0 = Instant::now();
        entry(&one);
        let took = t0.elapsed().as_secs_f64();
        println!("selftests: {name} ok ({took:.2} s)");
    }
    println!("selftests: all {} passed in {:.2} s", SELFTESTS.len(), start.elapsed().as_secs_f64());
}

fn run_ledgers(args: &[String]) {
    if !args.is_empty() {
        eprintln!("usage: blaze-scripts ledgers");
        std::process::exit(1);
    }
    let start = Instant::now();
    // Run `invariants` (~30s) concurrently with the other 8 ledger checks (~25s combined) so
    // `docs & ledgers` finishes in Max rather than Sum.
    let others: &[(&str, Entry, &str)] = &[
        ("rules", rules::run_cli, r#"{"command": "check"}"#),
        ("reality", reality::run_cli, r#"{"command": "check"}"#),
        ("kb", kb::run_cli, r#"{"command": "check", "max_stale": 0, "max_facts_bytes": 65536, "strict_crates": true}"#),
        ("docs", docs::run_cli, "check"),
        ("lean_gate", lean_gate::run_cli, r#"{"command": "sources"}"#),
        ("lint_table", lint_table::run_cli, r#"{"command": "check"}"#),
        ("domains", domains::run_cli, r#"{"root": "."}"#),
        ("shaders", shaders::run_cli, r#"{"command": "stale"}"#),
    ];
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let t0 = Instant::now();
            invariants::run_cli(&[r#"{"command": "check"}"#.to_owned()]);
            println!("ledgers: invariants ok ({:.2} s)", t0.elapsed().as_secs_f64());
        });
        for &(name, entry, arg) in others {
            let t0 = Instant::now();
            entry(&[arg.to_owned()]);
            println!("ledgers: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
        }
    });
    println!("ledgers: all {} passed in {:.2} s", others.len() + 1, start.elapsed().as_secs_f64());
}

fn parse_batch(script: &str, args: &[String]) -> BatchArgs {
    match args {
        [one] => input::parse::<BatchArgs>(one, script),
        _ => {
            eprintln!("usage: blaze-scripts {script} '{{\"command\": \"all\"[, \"base\": \"<sha>\"]}}'");
            std::process::exit(1);
        }
    }
}

fn run_structure(args: &[String]) {
    let it = parse_batch("structure", args);
    let _ = &it.command;
    let start = Instant::now();
    let steps: &[(&str, Entry, String)] = &[
        ("homes", homes::run_cli, json_cmd("all", &it.root, it.base.as_deref())),
        ("thirdparty", thirdparty::run_cli, json_cmd("all", &it.root, it.base.as_deref())),
        ("layouts", layouts::run_cli, json_cmd("check", &it.root, it.base.as_deref())),
    ];
    for (name, entry, arg) in steps {
        let t0 = Instant::now();
        entry(&[arg.clone()]);
        println!("structure: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
    }
    println!("structure: all {} passed in {:.2} s", steps.len(), start.elapsed().as_secs_f64());
}

fn run_ratchets(args: &[String]) {
    let it = parse_batch("ratchets", args);
    let _ = &it.command;
    let start = Instant::now();
    let steps: &[(&str, Entry, String)] = &[
        ("allocs", allocs::run_cli, json_cmd("check", &it.root, it.base.as_deref())),
        ("untyped", untyped::run_cli, json_cmd("check", &it.root, it.base.as_deref())),
        ("dups", dups::run_cli, json_cmd("vocab-check", &it.root, it.base.as_deref())),
    ];
    for (name, entry, arg) in steps {
        let t0 = Instant::now();
        entry(&[arg.clone()]);
        println!("ratchets: {name} ok ({:.2} s)", t0.elapsed().as_secs_f64());
    }
    println!("ratchets: all {} passed in {:.2} s", steps.len(), start.elapsed().as_secs_f64());
}

/// Extracts the command basename from `argv[0]`, stripping directory separators and optional `.exe`.
fn argv0_name(argv0: &str) -> &str {
    let base = argv0.rsplit(['/', '\\']).next().unwrap_or(argv0);
    base.strip_suffix(".exe").unwrap_or(base)
}

/// Looks up a script entry point by exact name.
fn lookup(name: &str) -> Option<Entry> {
    SCRIPTS.binary_search_by_key(&name, |(k, _)| *k).ok().map(|idx| SCRIPTS[idx].1)
}

fn supported_list() -> String {
    let mut out = String::new();
    for (idx, (name, _)) in SCRIPTS.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(name);
    }
    out
}

fn main() {
    let all: Vec<String> = std::env::args().collect();
    let invoked = all.first().map(|s| argv0_name(s)).unwrap_or("");
    if let Some(entry) = lookup(invoked) {
        entry(&all[1..]);
        return;
    }
    if invoked == "blaze-scripts" || invoked == "blaze_scripts" || invoked == "scripts" {
        let Some(sub) = all.get(1) else {
            eprintln!(
                "usage: blaze-scripts <script|selftests|ledgers|structure|ratchets> [args...]\n   or: <symlink-named-script> [args...]\n\nsupported scripts ({}): {}",
                SCRIPTS.len(),
                supported_list(),
            );
            std::process::exit(1);
        };
        match sub.as_str() {
            "selftests" => {
                run_selftests(&all[2..]);
                return;
            }
            "ledgers" => {
                run_ledgers(&all[2..]);
                return;
            }
            "structure" => {
                run_structure(&all[2..]);
                return;
            }
            "ratchets" => {
                run_ratchets(&all[2..]);
                return;
            }
            _ => {}
        }
        if let Some(entry) = lookup(sub) {
            entry(&all[2..]);
            return;
        }
        eprintln!(
            "blaze-scripts: unknown script {sub:?}\n\nsupported scripts ({}): {}",
            SCRIPTS.len(),
            supported_list(),
        );
        std::process::exit(1);
    }
    eprintln!(
        "blaze-scripts: unknown invocation name {invoked:?}\n\nsupported scripts ({}): {}",
        SCRIPTS.len(),
        supported_list(),
    );
    std::process::exit(1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn argv0_name_strips_paths_and_exe() {
        assert_eq!(argv0_name("docs"), "docs");
        assert_eq!(argv0_name("/tmp/runner/blaze-scripts/docs"), "docs");
        assert_eq!(argv0_name("./rules"), "rules");
        assert_eq!(argv0_name(r"C:\runner\blaze-scripts\gate.exe"), "gate");
        assert_eq!(argv0_name("/usr/local/bin/blaze-scripts.exe"), "blaze-scripts");
    }

    #[test]
    fn scripts_table_is_sorted_unique_and_complete() {
        assert_eq!(SCRIPTS.len(), 18);
        for pair in SCRIPTS.windows(2) {
            assert!(pair[0].0 < pair[1].0, "SCRIPTS must be strictly sorted: {} >= {}", pair[0].0, pair[1].0);
        }
        for (name, _) in SCRIPTS {
            assert!(lookup(name).is_some(), "lookup failed for {name}");
        }
        assert_eq!(SELFTESTS.len(), 17);
        for pair in SELFTESTS.windows(2) {
            assert!(pair[0].0 < pair[1].0, "SELFTESTS must be strictly sorted: {} >= {}", pair[0].0, pair[1].0);
        }
        for (name, _) in SELFTESTS {
            assert!(lookup(name).is_some(), "selftest entry {name} missing from SCRIPTS");
        }
        assert!(lookup("nonexistent").is_none());
        assert!(lookup("blaze-scripts").is_none());
    }
}
