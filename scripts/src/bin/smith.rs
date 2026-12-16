//! smith: Unified `BlazeSmith` type-directed Rust fuzzer, real-world 1-hop leaf slicer, and
//! upgraded `ZIR`-aware Perses / HDD minimizer with `--add-canary` export.
//!
//! Zero `rustc` or `cargo` invocations (rule 1), zero Python (rule 101):
//! - `fuzz`: generates valid-by-construction gnarly Rust programs (`edition = "2024"` or
//!   `edition = "blaze-2026.11"`) from `blaze-sim::Tape` with deterministic runtime FNV-1a checksum
//!   + `Drop`-order logs, compares Blaze `jit` vs `--aot-experimental` vs `--compile-all` in
//!   parallel, deduplicates failures by normalized signature, and auto-shrinks via Stage-1
//!   `blaze-sim::ShrinkerIn` tape shrink -> Stage-2 upgraded `perses` 1-hop + ZIR HDD.
//! - `emit`: prints one deterministic `BlazeSmith` program for a given `--seed` and `--edition`.
//! - `slice`: walks any real workspace/crate/file using `blaze_zir` + `blaze_surface`, extracts
//!   standalone 30–100 line leaf (`depth == 0`) and 1-hop (`depth <= 1`) `.rs` slices, optionally
//!   runs them in parallel batches against Blaze, and deduplicates failures into distinct root bugs.
//! - `minimize`: runs the upgraded `perses` minimizer (Pass 0 1-hop dependency slice -> Pass 1–4
//!   ZIR item/body/stmt `ddmin` -> Pass 3c hierarchical match-arm/RHS-expr/struct-field/generic
//!   reduction) on any failing `.rs` file with optional `--add-canary <path>`.
//! - `selftest`: runs the pure in-process verification suite (zero subprocesses).
//!
//!     blaze run -q -p scripts --bin smith -- selftest
//!     blaze run -q -p scripts --bin smith -- emit --seed 42 --edition 2024
//!     blaze run -q -p scripts --bin smith -- fuzz --count 64 --jobs 8 --modes jit,aot,compile-all --shrink
//!     blaze run -q -p scripts --bin smith -- slice --path crates/blaze-hash --max-depth 1 --run --jobs 8
//!     blaze run -q -p scripts --bin smith -- minimize --file repro.rs --target-item foo --add-canary crates/blaze-ladder/tests/canary_ladder.rs

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

const DOC: &str = r#"smith: BlazeSmith differential fuzzer, 1-hop real-world leaf slicer, and upgraded ZIR Perses minimizer.

    smith '<json>'
    smith emit [--seed <u64>] [--edition 2024|blaze-2026.11] [--become]
    smith fuzz [--seed <u64>] [--count <N>] [--jobs <N>] [--edition 2024|blaze-2026.11]
               [--modes jit,aot,compile-all] [--blaze <bin>] [--blaze-workers <N>]
               [--timeout-secs <N>] [--offline] [--become] [--shrink]
               [--repro-dir <dir>] [--add-canary <path>] [--json]
    smith slice --path <file-or-dir> [--max-depth 0|1] [--min-lines <N>] [--max-lines <N>]
                [--limit <N>] [--include-stubs] [--include-tests] [--edition 2024|blaze-2026.11]
                [--out-dir <dir>] [--run] [--modes check|jit,aot,compile-all] [--jobs <N>]
                [--blaze <bin>] [--blaze-workers <N>] [--timeout-secs <N>] [--offline] [--json]
    smith minimize --file <path.rs> [--target-item <fn>] [--signature <id>]
                   [--edition 2024|blaze-2026.11] [--modes jit,aot,compile-all]
                   [--blaze <bin>] [--blaze-workers <N>] [--timeout-secs <N>] [--offline]
                   [--out <path.rs>] [--add-canary <path>] [--canary-name <ident>]
    smith selftest
"#;

use std::{
    collections::BTreeMap,
    fmt::Write as _,
    io::Write as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_own::Alloc;
use blaze_script::{
    Put, Value, exit, fail,
    input::{self, Fields, Input, InputError},
    json,
};

#[path = "smith/slicer.rs"]
mod slicer;
#[path = "smith/extract.rs"]
mod extract;
#[path = "corpus/perses.rs"]
mod perses;
#[path = "smith/gen.rs"]
mod generator;
#[path = "smith/oracle.rs"]
mod oracle;
#[path = "smith/tests.rs"]
mod tests;

use extract::{
    CanaryMeta, CanaryRung, ExtractedSlice, SliceConfig, extract_slices_from_crate,
    format_canary_test,
};
use generator::{EditionMode, SmithConfig, generate_from_seed};
use oracle::{
    OracleConfig, RunMode, append_canary_to_file, minimize_standalone_file, run_fuzz_campaign,
    run_slice_batch,
};

const SCRIPT: &str = "smith";
const DEFAULT_SEED: u64 = 1;
const DEFAULT_COUNT: usize = 32;
const DEFAULT_JOBS: usize = 8;
const DEFAULT_BLAZE_WORKERS: usize = 2;
const DEFAULT_TIMEOUT_SECS: u64 = 45;
const MAX_WALK_DEPTH: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Command {
    Emit,
    Fuzz,
    Slice,
    Minimize,
    Selftest,
}

impl Command {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "emit" => Some(Self::Emit),
            "fuzz" => Some(Self::Fuzz),
            "slice" => Some(Self::Slice),
            "minimize" => Some(Self::Minimize),
            "selftest" => Some(Self::Selftest),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
struct CliArgs {
    command: Command,
    seed: u64,
    count: usize,
    jobs: usize,
    edition: EditionMode,
    modes: Vec<RunMode>,
    blaze: String,
    blaze_workers: usize,
    timeout_secs: u64,
    offline: bool,
    enable_become: bool,
    shrink: bool,
    repro_dir: Option<PathBuf>,
    add_canary: Option<PathBuf>,
    canary_name: Option<String>,
    path: Option<PathBuf>,
    file: Option<PathBuf>,
    out_dir: Option<PathBuf>,
    out_file: Option<PathBuf>,
    target_item: Option<String>,
    signature: Option<String>,
    max_depth: u8,
    min_lines: usize,
    max_lines: usize,
    limit: usize,
    include_stubs: bool,
    include_tests: bool,
    run_slices: bool,
    as_json: bool,
}

impl CliArgs {
    fn defaults(command: Command) -> Self {
        let default_modes = match command {
            Command::Slice => vec![RunMode::Check],
            Command::Fuzz | Command::Minimize | Command::Emit | Command::Selftest => {
                vec![RunMode::Jit, RunMode::Aot, RunMode::CompileAll]
            }
        };
        Self {
            command,
            seed: DEFAULT_SEED,
            count: DEFAULT_COUNT,
            jobs: DEFAULT_JOBS,
            edition: EditionMode::Rust2024,
            modes: default_modes,
            blaze: "blaze".to_owned(),
            blaze_workers: DEFAULT_BLAZE_WORKERS,
            timeout_secs: DEFAULT_TIMEOUT_SECS,
            offline: false,
            enable_become: false,
            shrink: false,
            repro_dir: None,
            add_canary: None,
            canary_name: None,
            path: None,
            file: None,
            out_dir: None,
            out_file: None,
            target_item: None,
            signature: None,
            max_depth: 1,
            min_lines: 6,
            max_lines: 120,
            limit: 0,
            include_stubs: false,
            include_tests: false,
            run_slices: false,
            as_json: false,
        }
    }
}

impl Input for CliArgs {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "seed",
        "count",
        "jobs",
        "edition",
        "modes",
        "blaze",
        "blaze_workers",
        "timeout_secs",
        "offline",
        "enable_become",
        "shrink",
        "repro_dir",
        "add_canary",
        "canary_name",
        "path",
        "file",
        "out_dir",
        "out_file",
        "target_item",
        "signature",
        "max_depth",
        "min_lines",
        "max_lines",
        "limit",
        "include_stubs",
        "include_tests",
        "run",
        "json",
    ];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        let cmd_str = f.one_of("command", &["emit", "fuzz", "slice", "minimize", "selftest"], None)?;
        let command = Command::parse(&cmd_str)
            .ok_or_else(|| InputError(format!("unknown command `{cmd_str}`")))?;
        let mut args = Self::defaults(command);

        let seed_i = f.int("seed", Some(i64::try_from(args.seed).unwrap_or(1)))?;
        args.seed = u64::try_from(seed_i).map_err(|_| InputError("seed must be >= 0".to_owned()))?;
        let count_i = f.int("count", Some(i64::try_from(args.count).unwrap_or(32)))?;
        args.count =
            usize::try_from(count_i).map_err(|_| InputError("count must be >= 0".to_owned()))?;
        let jobs_i = f.int("jobs", Some(i64::try_from(args.jobs).unwrap_or(8)))?;
        args.jobs =
            usize::try_from(jobs_i.max(1)).map_err(|_| InputError("jobs must be >= 1".to_owned()))?;
        let ed_str = f.one_of("edition", &["2024", "blaze-2026.11"], Some("2024"))?;
        args.edition = EditionMode::parse(&ed_str)
            .ok_or_else(|| InputError(format!("invalid edition `{ed_str}`")))?;

        let default_mode_strs: Vec<&str> = args.modes.iter().map(|m| m.as_str()).collect();
        let mode_strs = f.ones_of(
            "modes",
            &["jit", "aot", "aot-experimental", "compile-all", "check"],
            &default_mode_strs,
        )?;
        args.modes = parse_modes_slice(&mode_strs).map_err(InputError)?;

        args.blaze = f.str("blaze", Some("blaze"))?;
        let bw_i = f.int("blaze_workers", Some(i64::try_from(DEFAULT_BLAZE_WORKERS).unwrap_or(2)))?;
        args.blaze_workers = usize::try_from(bw_i.max(1))
            .map_err(|_| InputError("blaze_workers must be >= 1".to_owned()))?;
        let timeout_i = f.int("timeout_secs", Some(i64::try_from(DEFAULT_TIMEOUT_SECS).unwrap_or(45)))?;
        args.timeout_secs = u64::try_from(timeout_i.max(1))
            .map_err(|_| InputError("timeout_secs must be >= 1".to_owned()))?;
        args.offline = f.bool("offline", Some(false))?;
        args.enable_become = f.bool("enable_become", Some(false))?;
        args.shrink = f.bool("shrink", Some(false))?;
        args.repro_dir = f.str_or_null("repro_dir")?.map(PathBuf::from);
        args.add_canary = f.str_or_null("add_canary")?.map(PathBuf::from);
        args.canary_name = f.str_or_null("canary_name")?;
        args.path = f.str_or_null("path")?.map(PathBuf::from);
        args.file = f.str_or_null("file")?.map(PathBuf::from);
        args.out_dir = f.str_or_null("out_dir")?.map(PathBuf::from);
        args.out_file = f.str_or_null("out_file")?.map(PathBuf::from);
        args.target_item = f.str_or_null("target_item")?;
        args.signature = f.str_or_null("signature")?;
        let md_i = f.int("max_depth", Some(1))?;
        args.max_depth =
            u8::try_from(md_i.clamp(0, 1)).map_err(|_| InputError("max_depth must be 0 or 1".to_owned()))?;
        let min_l = f.int("min_lines", Some(6))?;
        args.min_lines =
            usize::try_from(min_l.max(1)).map_err(|_| InputError("min_lines must be >= 1".to_owned()))?;
        let max_l = f.int("max_lines", Some(120))?;
        args.max_lines =
            usize::try_from(max_l.max(0)).map_err(|_| InputError("max_lines must be >= 0".to_owned()))?;
        let lim_i = f.int("limit", Some(0))?;
        args.limit =
            usize::try_from(lim_i.max(0)).map_err(|_| InputError("limit must be >= 0".to_owned()))?;
        args.include_stubs = f.bool("include_stubs", Some(false))?;
        args.include_tests = f.bool("include_tests", Some(false))?;
        args.run_slices = f.bool("run", Some(false))?;
        args.as_json = f.bool("json", Some(false))?;
        Ok(args)
    }
}

fn parse_modes_slice(raw: &[String]) -> Result<Vec<RunMode>, String> {
    let mut out = Vec::new();
    for item in raw {
        for part in item.split(',') {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                continue;
            }
            let mode = RunMode::parse(trimmed)
                .ok_or_else(|| format!("unknown mode `{trimmed}` (expected jit, aot, compile-all, check)"))?;
            if !out.contains(&mode) {
                out.push(mode);
            }
        }
    }
    if out.is_empty() {
        return Err("at least one mode must be specified".to_owned());
    }
    Ok(out)
}

fn parse_cli(argv: &[String]) -> Result<CliArgs, String> {
    if argv.is_empty() {
        return Err(format!("missing subcommand\n\n{DOC}"));
    }
    if argv.len() == 1 && (argv[0] == "-h" || argv[0] == "--help") {
        write_stdout(DOC);
        exit(0);
    }
    if argv.len() == 1 && argv[0].trim_start().starts_with('{') {
        return Ok(input::parse::<CliArgs>(&argv[0], SCRIPT));
    }

    let command = Command::parse(&argv[0])
        .ok_or_else(|| format!("unknown subcommand `{}`\n\n{DOC}", argv[0]))?;
    let mut args = CliArgs::defaults(command);

    let mut i = 1usize;
    while i < argv.len() {
        let flag = argv[i].as_str();
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            argv.get(*idx)
                .cloned()
                .ok_or_else(|| format!("flag `{name}` requires a value"))
        };
        match flag {
            "-h" | "--help" => {
                write_stdout(DOC);
                exit(0);
            }
            "--seed" => {
                let v = next_val(&mut i, "--seed")?;
                args.seed = v.parse::<u64>().map_err(|_| format!("invalid --seed `{v}`"))?;
            }
            "--count" => {
                let v = next_val(&mut i, "--count")?;
                args.count = v.parse::<usize>().map_err(|_| format!("invalid --count `{v}`"))?;
            }
            "--jobs" => {
                let v = next_val(&mut i, "--jobs")?;
                args.jobs = v.parse::<usize>().map_err(|_| format!("invalid --jobs `{v}`"))?.max(1);
            }
            "--edition" => {
                let v = next_val(&mut i, "--edition")?;
                args.edition = EditionMode::parse(&v)
                    .ok_or_else(|| format!("invalid --edition `{v}` (expected 2024 or blaze-2026.11)"))?;
            }
            "--modes" => {
                let v = next_val(&mut i, "--modes")?;
                args.modes = parse_modes_slice(&[v])?;
            }
            "--blaze" => {
                args.blaze = next_val(&mut i, "--blaze")?;
            }
            "--blaze-workers" => {
                let v = next_val(&mut i, "--blaze-workers")?;
                args.blaze_workers =
                    v.parse::<usize>().map_err(|_| format!("invalid --blaze-workers `{v}`"))?.max(1);
            }
            "--timeout-secs" => {
                let v = next_val(&mut i, "--timeout-secs")?;
                args.timeout_secs =
                    v.parse::<u64>().map_err(|_| format!("invalid --timeout-secs `{v}`"))?.max(1);
            }
            "--offline" => args.offline = true,
            "--become" => args.enable_become = true,
            "--shrink" => args.shrink = true,
            "--repro-dir" => args.repro_dir = Some(PathBuf::from(next_val(&mut i, "--repro-dir")?)),
            "--add-canary" => {
                args.add_canary = Some(PathBuf::from(next_val(&mut i, "--add-canary")?));
            }
            "--canary-name" => args.canary_name = Some(next_val(&mut i, "--canary-name")?),
            "--path" => args.path = Some(PathBuf::from(next_val(&mut i, "--path")?)),
            "--file" => args.file = Some(PathBuf::from(next_val(&mut i, "--file")?)),
            "--out-dir" => args.out_dir = Some(PathBuf::from(next_val(&mut i, "--out-dir")?)),
            "--out" => args.out_file = Some(PathBuf::from(next_val(&mut i, "--out")?)),
            "--target-item" => args.target_item = Some(next_val(&mut i, "--target-item")?),
            "--signature" => args.signature = Some(next_val(&mut i, "--signature")?),
            "--max-depth" => {
                let v = next_val(&mut i, "--max-depth")?;
                let d = v.parse::<u8>().map_err(|_| format!("invalid --max-depth `{v}`"))?;
                if d > 1 {
                    return Err("--max-depth must be 0 (leaf) or 1 (1-hop)".to_owned());
                }
                args.max_depth = d;
            }
            "--min-lines" => {
                let v = next_val(&mut i, "--min-lines")?;
                args.min_lines =
                    v.parse::<usize>().map_err(|_| format!("invalid --min-lines `{v}`"))?;
            }
            "--max-lines" => {
                let v = next_val(&mut i, "--max-lines")?;
                args.max_lines =
                    v.parse::<usize>().map_err(|_| format!("invalid --max-lines `{v}`"))?;
            }
            "--limit" => {
                let v = next_val(&mut i, "--limit")?;
                args.limit = v.parse::<usize>().map_err(|_| format!("invalid --limit `{v}`"))?;
            }
            "--include-stubs" => args.include_stubs = true,
            "--include-tests" => args.include_tests = true,
            "--run" => args.run_slices = true,
            "--json" => args.as_json = true,
            other => {
                // Support `--edition=blaze-2026.11` inline form as well.
                if let Some(ed) = other.strip_prefix("--edition=") {
                    args.edition = EditionMode::parse(ed).ok_or_else(|| {
                        format!("invalid --edition `{ed}` (expected 2024 or blaze-2026.11)")
                    })?;
                } else {
                    return Err(format!("unknown flag `{other}`\n\n{DOC}"));
                }
            }
        }
        i += 1;
    }

    Ok(args)
}

fn write_stdout(text: &str) {
    let mut out = std::io::stdout().lock();
    if let Err(err) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        fail(SCRIPT, &format!("stdout write failed: {err}"));
    }
}

fn collect_rs_files_under(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let mut files = BTreeMap::new();
    if root.is_file() {
        let text = std::fs::read_to_string(root)
            .map_err(|e| format!("read {}: {e}", root.display()))?;
        let name = root
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("input.rs")
            .to_owned();
        files.insert(name, text);
        return Ok(files);
    }
    if !root.is_dir() {
        return Err(format!("path does not exist: {}", root.display()));
    }
    walk_rs_rec(root, root, 0, &mut files)?;
    Ok(files)
}

fn walk_rs_rec(root: &Path, dir: &Path, depth: usize, out: &mut BTreeMap<String, String>) -> Result<(), String> {
    if depth >= MAX_WALK_DEPTH {
        return Err(format!("walk depth exceeded at {}", dir.display()));
    }
    let entries = std::fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("read entry in {}: {e}", dir.display()))?;
        let ft = entry.file_type().map_err(|e| format!("stat {}: {e}", entry.path().display()))?;
        if ft.is_symlink() {
            continue;
        }
        let path = entry.path();
        if ft.is_dir() {
            let name = entry.file_name();
            if name == "target" || name == ".blaze" || name == ".git" || name == "node_modules" {
                continue;
            }
            walk_rs_rec(root, &path, depth + 1, out)?;
        } else if ft.is_file()
            && path.extension().is_some_and(|e| e == "rs")
        {
            let rel = path.strip_prefix(root).map_err(|e| format!("{}: {e}", path.display()))?;
            let text = std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
            let name = rel.to_str().ok_or_else(|| format!("non-UTF-8 path: {rel:?}"))?;
            out.insert(name.replace(std::path::MAIN_SEPARATOR, "/"), text);
        }
    }
    Ok(())
}

fn run_emit(args: &CliArgs) {
    let mut cfg = SmithConfig::for_edition(args.edition);
    if args.enable_become {
        cfg.features.enable_become = true;
    }
    let (prog, _rec) = generate_from_seed(args.seed, &cfg);
    write_stdout(&prog.source);
}

fn run_fuzz(args: &CliArgs, alloc: Alloc<'_>) {
    let mut smith_cfg = SmithConfig::for_edition(args.edition);
    if args.enable_become {
        smith_cfg.features.enable_become = true;
    }
    let oracle_cfg = OracleConfig {
        blaze: args.blaze.clone(),
        blaze_workers: args.blaze_workers,
        timeout: Duration::from_secs(args.timeout_secs),
        modes: args.modes.clone(),
        edition: args.edition,
        offline: args.offline,
    };

    let report = match run_fuzz_campaign(
        args.seed,
        args.count,
        args.jobs,
        &smith_cfg,
        &oracle_cfg,
        args.shrink,
        args.repro_dir.as_deref(),
        args.add_canary.as_deref(),
        alloc,
    ) {
        Ok(r) => r,
        Err(err) => fail(SCRIPT, &err),
    };

    if args.as_json {
        let mut clusters_json: Vec<Value> = Vec::new();
        for c in report.clusterer.ranked() {
            let mut m = json::map();
            m.put("cluster_id", json::text(&c.cluster_id));
            m.put("kind", json::text(&c.kind_tag));
            m.put("hits", json::of(&i64::try_from(c.hits).unwrap_or(i64::MAX)));
            m.put("signature", json::text(&c.signature));
            m.put("first_example", json::text(&c.first_example));
            m.put("examples", json::list(c.examples.iter().map(|s| json::text(s))));
            clusters_json.push(Value::Map(m));
        }
        let mut root = json::map();
        root.put("seeds_run", json::of(&i64::try_from(report.seeds_run).unwrap_or(0)));
        root.put("passed", json::of(&i64::try_from(report.passed).unwrap_or(0)));
        root.put("failed", json::of(&i64::try_from(report.failed).unwrap_or(0)));
        root.put(
            "distinct_bugs",
            json::of(&i64::try_from(report.clusterer.distinct_count()).unwrap_or(0)),
        );
        root.put("clusters", json::list(clusters_json));
        write_stdout(&format!("{}\n", json::to_string(&Value::Map(root))));
    } else {
        let mut out = String::new();
        drop(writeln!(
            out,
            "BlazeSmith fuzz ({}): {}/{} passed, {} failed ({} distinct root bugs)",
            args.edition.as_str(),
            report.passed,
            report.seeds_run,
            report.failed,
            report.clusterer.distinct_count(),
        ));
        for (idx, c) in report.clusterer.ranked().into_iter().enumerate() {
            drop(writeln!(
                out,
                "  #{:02} [{} hits] {} (first: {})",
                idx + 1,
                c.hits,
                c.signature,
                c.first_example,
            ));
        }
        for (cid, path) in &report.minimized_repros {
            drop(writeln!(out, "  minimized repro [{cid}]: {}", path.display()));
        }
        if let Some(canary_path) = args.add_canary.as_ref().filter(|_| !report.canary_snippets.is_empty())
        {
            drop(writeln!(
                out,
                "  exported {} canary test(s) to {}",
                report.canary_snippets.len(),
                canary_path.display()
            ));
        }
        write_stdout(&out);
    }

    if report.failed > 0 {
        exit(1);
    }
}

fn run_slice(args: &CliArgs, alloc: Alloc<'_>) {
    let Some(root_path) = &args.path else {
        fail(SCRIPT, "`slice` requires `--path <file-or-dir>`");
    };
    let files = match collect_rs_files_under(root_path) {
        Ok(f) => f,
        Err(err) => fail(SCRIPT, &err),
    };
    let slice_cfg = SliceConfig {
        max_depth: args.max_depth,
        min_lines: args.min_lines,
        max_lines: args.max_lines,
        include_stubs: args.include_stubs,
        limit: args.limit,
        extensions: args.edition.zir_extensions(),
        include_tests: args.include_tests,
    };
    let slices: Vec<ExtractedSlice> = extract_slices_from_crate(&files, &slice_cfg, alloc);

    if let Some(out_dir) = &args.out_dir {
        if let Err(err) = std::fs::create_dir_all(out_dir) {
            fail(SCRIPT, &format!("create --out-dir {}: {err}", out_dir.display()));
        }
        for (i, slice) in slices.iter().enumerate() {
            let filename = format!("{i:04}_{}_d{}.rs", sanitize_filename(&slice.target_fn), slice.depth);
            let dest = out_dir.join(filename);
            if let Err(err) = std::fs::write(&dest, &slice.source) {
                fail(SCRIPT, &format!("write slice {}: {err}", dest.display()));
            }
        }
    }

    if !args.run_slices {
        let leaf_count = slices.iter().filter(|s| s.depth == 0).count();
        let hop1_count = slices.iter().filter(|s| s.depth == 1).count();
        let mut out = String::new();
        drop(writeln!(
            out,
            "Extracted {} standalone slices from {} ({} files): {} leaf (depth=0), {} 1-hop (depth=1)",
            slices.len(),
            root_path.display(),
            files.len(),
            leaf_count,
            hop1_count,
        ));
        for slice in slices.iter().take(20) {
            let stub_note = if slice.stubbed_types.is_empty() {
                String::new()
            } else {
                format!(" stubs=[{}]", slice.stubbed_types.join(", "))
            };
            drop(writeln!(
                out,
                "  [d={} {}L] {}::{} (items: {}){stub_note}",
                slice.depth,
                slice.line_count,
                slice.source_file,
                slice.target_fn,
                slice.included_items.join(", "),
            ));
        }
        if slices.len() > 20 {
            drop(writeln!(out, "  ... ({} more; pass --out-dir or --run)", slices.len() - 20));
        }
        write_stdout(&out);
        return;
    }

    let oracle_cfg = OracleConfig {
        blaze: args.blaze.clone(),
        blaze_workers: args.blaze_workers,
        timeout: Duration::from_secs(args.timeout_secs),
        modes: args.modes.clone(),
        edition: args.edition,
        offline: args.offline,
    };
    let batch = run_slice_batch(&slices, args.jobs, &oracle_cfg);

    if args.as_json {
        let mut clusters_json: Vec<Value> = Vec::new();
        for c in batch.clusterer.ranked() {
            let mut m = json::map();
            m.put("cluster_id", json::text(&c.cluster_id));
            m.put("kind", json::text(&c.kind_tag));
            m.put("hits", json::of(&i64::try_from(c.hits).unwrap_or(i64::MAX)));
            m.put("signature", json::text(&c.signature));
            m.put("first_example", json::text(&c.first_example));
            m.put("examples", json::list(c.examples.iter().map(|s| json::text(s))));
            clusters_json.push(Value::Map(m));
        }
        let mut root = json::map();
        root.put("total_slices", json::of(&i64::try_from(batch.total_slices).unwrap_or(0)));
        root.put("passed", json::of(&i64::try_from(batch.passed).unwrap_or(0)));
        root.put("failed", json::of(&i64::try_from(batch.failed).unwrap_or(0)));
        root.put(
            "distinct_bugs",
            json::of(&i64::try_from(batch.clusterer.distinct_count()).unwrap_or(0)),
        );
        root.put("clusters", json::list(clusters_json));
        write_stdout(&format!("{}\n", json::to_string(&Value::Map(root))));
    } else {
        let mut out = String::new();
        drop(writeln!(
            out,
            "Slice sweep ({}): {}/{} passed, {} failed -> {} distinct root bugs",
            root_path.display(),
            batch.passed,
            batch.total_slices,
            batch.failed,
            batch.clusterer.distinct_count(),
        ));
        for (idx, c) in batch.clusterer.ranked().into_iter().enumerate() {
            drop(writeln!(
                out,
                "  #{:02} [{} hits] {} (first: {})",
                idx + 1,
                c.hits,
                c.signature,
                c.first_example,
            ));
        }
        write_stdout(&out);
    }

    if batch.failed > 0 {
        exit(1);
    }
}

fn run_minimize(args: &CliArgs, alloc: Alloc<'_>) {
    let Some(file_path) = &args.file else {
        fail(SCRIPT, "`minimize` requires `--file <path.rs>`");
    };
    let source = match std::fs::read_to_string(file_path) {
        Ok(s) => s,
        Err(err) => fail(SCRIPT, &format!("read {}: {err}", file_path.display())),
    };
    let oracle_cfg = OracleConfig {
        blaze: args.blaze.clone(),
        blaze_workers: args.blaze_workers,
        timeout: Duration::from_secs(args.timeout_secs),
        modes: args.modes.clone(),
        edition: args.edition,
        offline: args.offline,
    };
    let (report, signature) = match minimize_standalone_file(
        &source,
        args.target_item.clone(),
        args.signature.clone(),
        &oracle_cfg,
        alloc,
    ) {
        Ok(res) => res,
        Err(err) => fail(SCRIPT, &err),
    };

    if let Some(out_file) = &args.out_file {
        if let Err(err) = std::fs::write(out_file, &report.source) {
            fail(SCRIPT, &format!("write {}: {err}", out_file.display()));
        }
    }

    if let Some(canary_path) = &args.add_canary {
        let test_name = args.canary_name.clone().unwrap_or_else(|| {
            let stem = file_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("repro");
            format!("minimized_{stem}_{}", report.cluster_id)
        });
        let snippet = format_canary_test(
            &report.source,
            &CanaryMeta {
                test_name,
                origin: file_path.display().to_string(),
                signature: signature.clone(),
                rung: match args.edition {
                    EditionMode::Rust2024 => CanaryRung::Std,
                    EditionMode::Blaze202611 => CanaryRung::Blaze2040,
                },
                expected_exit: 0,
            },
        );
        match append_canary_to_file(canary_path, &snippet) {
            Ok(added) => {
                let status = if added { "appended" } else { "already present in" };
                write_stdout(&format!("Canary test {status} {}\n", canary_path.display()));
            }
            Err(err) => fail(SCRIPT, &err),
        }
    }

    let mut summary = String::new();
    drop(writeln!(
        summary,
        "Minimized {} ({}): {} -> {} lines, {} -> {} bytes ({} -> {} ZIR items, {}% reduction, {} oracle calls, {} syntax rejected, pass0_1hop={}, pass3c_edits={})",
        file_path.display(),
        report.final_fail_kind.tag(),
        report.original_lines,
        report.minimized_lines,
        report.original_bytes,
        report.minimized_bytes,
        report.original_items,
        report.minimized_items,
        report.line_reduction_pct(),
        report.oracle_calls,
        report.syntax_rejected,
        report.pass0_sliced,
        report.pass3c_reductions,
    ));
    drop(writeln!(
        summary,
        "reproduced={} cluster={} signature: {signature}\n",
        report.reproduced_originally,
        report.final_cluster_id.as_deref().unwrap_or(&report.cluster_id),
    ));
    if args.out_file.is_none() {
        summary.push_str(&report.source);
        if !summary.ends_with('\n') {
            summary.push('\n');
        }
    }
    write_stdout(&summary);
}

fn sanitize_filename(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let args = match parse_cli(&argv) {
        Ok(a) => a,
        Err(err) => fail(SCRIPT, &err),
    };
    if std::time::Instant::now().checked_add(Duration::from_secs(args.timeout_secs)).is_none() {
        fail(SCRIPT, "--timeout-secs exceeds the host clock range");
    }
    let heap = blaze_own::Heap::process();
    let alloc = heap.alloc();

    match args.command {
        Command::Selftest => match tests::run_all_selftests(alloc) {
            Ok(n) => write_stdout(&format!("{SCRIPT} selftest: ok ({n} checks passed)\n")),
            Err(err) => fail(SCRIPT, &format!("selftest failed: {err}")),
        },
        Command::Emit => run_emit(&args),
        Command::Fuzz => run_fuzz(&args, alloc),
        Command::Slice => run_slice(&args, alloc),
        Command::Minimize => run_minimize(&args, alloc),
    }
}
