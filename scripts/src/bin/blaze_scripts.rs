//! blaze-scripts: single multicall binary dispatching all 28 gate scripts (`tools/gate.txt`).
//!
//! Why: building 28 standalone AOT binaries in CI recompiled the shared `scripts` dependency graph
//! 28 times (~65 min cold). Compiling one multicall binary and symlinking each script name to
//! `blaze-scripts` cuts cold CI builds by ~20x while preserving `blaze run -p scripts --bin <name>`
//! and `$BLAZE_SCRIPTS/<name>` transparently with zero code duplication.
//!
//! Invocation:
//! - Via symlink whose basename matches one of the 28 scripts (e.g. `$BLAZE_SCRIPTS/docs check`):
//!   dispatches directly to that script with `argv[1..]`.
//! - Directly as `blaze-scripts <name> [args...]`: dispatches to `<name>` with `argv[2..]`.
//! - Any unknown name exits 1 listing all supported scripts (no silent fallback).

#[path = "allocs.rs"]
mod allocs;
#[path = "ambient.rs"]
mod ambient;
#[path = "casts.rs"]
mod casts;
#[path = "changed.rs"]
mod changed;
#[path = "clones.rs"]
mod clones;
#[path = "discarded.rs"]
mod discarded;
#[path = "docs.rs"]
mod docs;
#[path = "domains.rs"]
mod domains;
#[path = "dups.rs"]
mod dups;
#[path = "fmts.rs"]
mod fmts;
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
#[path = "lint_table.rs"]
mod lint_table;
#[path = "magic.rs"]
mod magic;
#[path = "reality.rs"]
mod reality;
#[path = "recursion.rs"]
mod recursion;
#[path = "rules.rs"]
mod rules;
#[path = "rustcsites.rs"]
mod rustcsites;
#[path = "shaders.rs"]
mod shaders;
#[path = "spelling.rs"]
mod spelling;
#[path = "stops.rs"]
mod stops;
#[path = "sys_imports.rs"]
mod sys_imports;
#[path = "thirdparty.rs"]
mod thirdparty;
#[path = "untyped.rs"]
mod untyped;

type Entry = fn(&[String]);

/// All 28 gate scripts in sorted order (mirrors `.github/actions/script/bins.sh scripts`).
const SCRIPTS: &[(&str, Entry)] = &[
    ("allocs", allocs::run_cli),
    ("ambient", ambient::run_cli),
    ("casts", casts::run_cli),
    ("changed", changed::run_cli),
    ("clones", clones::run_cli),
    ("discarded", discarded::run_cli),
    ("docs", docs::run_cli),
    ("domains", domains::run_cli),
    ("dups", dups::run_cli),
    ("fmts", fmts::run_cli),
    ("gate", gate::run_cli),
    ("homes", homes::run_cli),
    ("invariants", invariants::run_cli),
    ("kb", kb::run_cli),
    ("layouts", layouts::run_cli),
    ("lean_gate", lean_gate::run_cli),
    ("lint_table", lint_table::run_cli),
    ("magic", magic::run_cli),
    ("reality", reality::run_cli),
    ("recursion", recursion::run_cli),
    ("rules", rules::run_cli),
    ("rustcsites", rustcsites::run_cli),
    ("shaders", shaders::run_cli),
    ("spelling", spelling::run_cli),
    ("stops", stops::run_cli),
    ("sys_imports", sys_imports::run_cli),
    ("thirdparty", thirdparty::run_cli),
    ("untyped", untyped::run_cli),
];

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
    if invoked == "blaze-scripts" || invoked == "blaze_scripts" {
        let Some(sub) = all.get(1) else {
            eprintln!(
                "usage: blaze-scripts <script> [args...]\n   or: <symlink-named-script> [args...]\n\nsupported scripts ({}): {}",
                SCRIPTS.len(),
                supported_list(),
            );
            std::process::exit(1);
        };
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
        assert_eq!(SCRIPTS.len(), 28);
        for pair in SCRIPTS.windows(2) {
            assert!(pair[0].0 < pair[1].0, "SCRIPTS must be strictly sorted: {} >= {}", pair[0].0, pair[1].0);
        }
        for (name, _) in SCRIPTS {
            assert!(lookup(name).is_some(), "lookup failed for {name}");
        }
        assert!(lookup("nonexistent").is_none());
        assert!(lookup("blaze-scripts").is_none());
    }
}
