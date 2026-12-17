//! Statistical & Empirical Big-O Compiler Speed Harness for Blaze (`perfladder`).
//!
//! Keeps compiler hill-climbing iteration loops under 10-20 seconds while automatically
//! detecting `O(N^2)`/`O(N^3)` traps, Amdahl serial bottlenecks, and statistically real
//! speedups under macOS thermal throttling:
//!
//! ```text
//! blaze run -q -p scripts --bin perfladder -- selftest
//! blaze run -q -p scripts --bin perfladder -- ladder [--blaze <path>]
//! blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 32,64,128,256,512 --fail-superlinear
//! blaze run -q -p scripts --bin perfladder -- amdahl --stressor breadth --cores 1,2,4,8
//! blaze run -q -p scripts --bin perfladder -- ab --baseline <blazeA> --candidate <blazeB> --stressor cfg-borrow --max-pairs 12
//! ```

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/lock.rs"]
mod lock;
#[path = "perfladder/profile.rs"]
mod profile;
#[path = "perfladder/stats.rs"]
mod stats;
#[path = "perfladder/stressors.rs"]
mod stressors;

use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    io::{self, Write as _},
    path::{Path, PathBuf},
    process::ExitCode,
    thread,
    time::{Duration, Instant},
};

use blaze_script::{
    TempDir,
    child::{self, Ended},
    json::{self, Value},
    read_text_lossy, repo_root_from, which,
};

use self::{
    profile::{
        DEFAULT_KPIS_REL, KpiRow, ProfileSummary, RungResult, append_kpi_tab_text, format_ab_tab,
        format_amdahl_tab, format_ladder_tab, format_scaling_tab, format_selftest_tab, now_epoch_s,
        parse_profile_summary, record_kpis_to_file,
    },
    stats::{
        AbPair, CorePoint, ScalingPoint, SelftestCase, compare_ab, fit_amdahl, fit_scaling,
        interleaved_schedule, run_stats_selftest,
    },
    stressors::{
        GeneratedWorkspace, Stressor, apply_one_line_edit, generate_hello_world, generate_stressor,
        materialize_workspace,
    },
};

const DEFAULT_TIMEOUT_SECS: u64 = 60;
const DEFAULT_AB_MAX_PAIRS: usize = 12;
const DEFAULT_AB_MIN_PAIRS: usize = 3;
const DEFAULT_AB_SEED: u64 = 42;
// Both Walsh averages and Theil–Sen slopes need triangular f64 arrays (~256 MiB).
const MAX_QUADRATIC_SAMPLES: usize = 8192;

const HELP: &str = r#"Usage: blaze run -q -p scripts --bin perfladder -- <command>

  ladder   [--blaze <path>] [--mode check|build] [--workers <N>] [--timeout <sec>]
           [--work-dir <dir>] [--json] [--record-kpi] [--rev <id>] [--kpi-file <path>]
  scale    --stressor <breadth|cfg-borrow|dag|inc-store> [--sizes 64,128,256,512,1024]
           [--repeats <K>] [--blaze <path>] [--mode check|build] [--workers <N>]
           [--timeout <sec>] [--work-dir <dir>] [--fail-superlinear]
           [--json] [--record-kpi] [--rev <id>] [--kpi-file <path>]
  amdahl   --stressor <breadth|cfg-borrow|dag|inc-store> [--size <N>] [--cores 1,2,4,8]
           [--blaze <path>] [--mode check|build] [--timeout <sec>] [--work-dir <dir>]
           [--json] [--record-kpi] [--rev <id>] [--kpi-file <path>]
  ab       --baseline <blazeA> --candidate <blazeB>
           --stressor <breadth|cfg-borrow|dag|inc-store> [--size <N>]
           [--max-pairs 12] [--min-pairs 3] [--seed 42] [--mode check|build]
           [--workers <N>] [--timeout <sec>] [--work-dir <dir>]
           [--json] [--record-kpi] [--rev <id>] [--kpi-file <path>]
  selftest [--json]
  -h, --help

All spawned `blaze` subprocesses are bounded by `--timeout` (default 60s).
JSON input example: {"command":"selftest"}
"#;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BuildMode {
    Check,
    Build,
}

impl BuildMode {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "check" => Ok(Self::Check),
            "build" => Ok(Self::Build),
            other => Err(format!("invalid --mode {other:?}; expected check or build")),
        }
    }

    fn subcommand(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Build => "build",
        }
    }
}

struct CommonOpts {
    blaze: Option<PathBuf>,
    mode: BuildMode,
    workers: Option<u32>,
    timeout_secs: u64,
    work_dir: Option<PathBuf>,
    as_json: bool,
    record_kpi: bool,
    revision_id: Option<String>,
    kpi_file: Option<PathBuf>,
}

impl Default for CommonOpts {
    fn default() -> Self {
        Self {
            blaze: None,
            mode: BuildMode::Check,
            workers: None,
            timeout_secs: DEFAULT_TIMEOUT_SECS,
            work_dir: None,
            as_json: false,
            record_kpi: false,
            revision_id: None,
            kpi_file: None,
        }
    }
}

struct WorkSpace {
    _temp: Option<TempDir>,
    root: PathBuf,
}

impl WorkSpace {
    fn open(explicit: Option<&Path>) -> Result<Self, String> {
        match explicit {
            Some(dir) => {
                fs::create_dir_all(dir)
                    .map_err(|err| format!("create work dir {}: {err}", dir.display()))?;
                let root = fs::canonicalize(dir)
                    .map_err(|err| format!("resolve work dir {}: {err}", dir.display()))?;
                // Never delete or reuse a previous invocation's projects, stores, or logs.
                for attempt in 0..1024 {
                    let run = root.join(format!("perfladder-{}-{attempt}", std::process::id()));
                    match fs::create_dir(&run) {
                        Ok(()) => return Ok(Self { _temp: None, root: run }),
                        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                        Err(err) => return Err(format!("create {}: {err}", run.display())),
                    }
                }
                Err(format!("no free run directory under {}", root.display()))
            }
            None => {
                let temp = TempDir::new("perfladder-")
                    .map_err(|err| format!("create temp dir: {err}"))?;
                let root = temp.path().to_path_buf();
                Ok(Self { _temp: Some(temp), root })
            }
        }
    }

    fn path(&self) -> &Path {
        &self.root
    }
}

struct Runner {
    home_dir: OsString,
    path_env: OsString,
    logical_cores: u32,
    timeout: Duration,
    logs_dir: PathBuf,
}

impl Runner {
    fn new(work_root: &Path, timeout_secs: u64) -> Result<Self, String> {
        let home_dir = env::var_os(blaze_paths::env_vars::HOME)
            .ok_or_else(|| format!("{} is not set in environment", blaze_paths::env_vars::HOME))?;
        let path_env = env::var_os("PATH").ok_or_else(|| "PATH is not set".to_owned())?;
        let available = thread::available_parallelism()
            .map_err(|err| format!("query available parallelism: {err}"))?;
        let logical_cores = u32::try_from(available.get())
            .map_err(|err| format!("invalid logical core count: {err}"))?;
        let logs_dir = work_root.join("logs");
        fs::create_dir_all(&logs_dir)
            .map_err(|err| format!("create {}: {err}", logs_dir.display()))?;
        Ok(Self {
            home_dir,
            path_env,
            logical_cores,
            timeout: Duration::from_secs(timeout_secs.max(1)),
            logs_dir,
        })
    }

    fn env<'a>(&'a self, blaze_home: &'a Path) -> [(&'static str, &'a OsStr); 5] {
        [
            (blaze_paths::env_vars::HOME, self.home_dir.as_os_str()),
            ("PATH", self.path_env.as_os_str()),
            ("TERM", OsStr::new("dumb")),
            ("LANG", OsStr::new("C.UTF-8")),
            (blaze_paths::env_vars::BLAZE_HOME, blaze_home.as_os_str()),
        ]
    }

    fn run_blaze(
        &self,
        blaze_bin: &Path,
        project_dir: &Path,
        blaze_home: &Path,
        mode: BuildMode,
        package: Option<&str>,
        workers: Option<u32>,
        log_name: &str,
    ) -> Result<ProfileSummary, String> {
        fs::create_dir_all(blaze_home)
            .map_err(|err| format!("create {}: {err}", blaze_home.display()))?;
        // The child changes directory. Resolve relative paths here, preserving bare PATH names.
        let program = if blaze_bin.is_relative() && blaze_bin.components().count() > 1 {
            env::current_dir().map_err(|err| format!("resolve current directory: {err}"))?
                .join(blaze_bin)
        } else {
            blaze_bin.to_path_buf()
        };
        let program = program.into_os_string().into_string()
            .map_err(|path| format!("non-UTF-8 executable path: {path:?}"))?;
        let mut argv = vec![program, mode.subcommand().to_owned()];
        if let Some(pkg) = package {
            argv.push("-p".to_owned());
            argv.push(pkg.to_owned());
        }
        if let Some(w) = workers {
            argv.push("--workers".to_owned());
            argv.push(w.max(1).to_string());
        }

        let log_path = self.logs_dir.join(log_name);
        let env = self.env(blaze_home);
        let ended = child::run_logged(&argv, project_dir, &env, &log_path, self.timeout)?;
        let measured = match ended {
            Ended::TimedOut { after } => {
                return Err(format!(
                    "{log_name}: timed out after {:.1}s ({})",
                    after.as_secs_f64(),
                    argv.join(" ")
                ));
            }
            Ended::Exited(m) => m,
        };
        if measured.status != 0 {
            let err_tail = tail_file(&log_path.with_extension("err"), 12);
            let out_tail = tail_file(&log_path.with_extension("out"), 8);
            return Err(format!(
                "{log_name}: exited {} running `{}`\nstderr:\n{err_tail}\nstdout:\n{out_tail}",
                measured.status,
                argv.join(" "),
            ));
        }

        let profile_path = project_dir.join(blaze_paths::checkout::PROFILE);
        let profile_text = match fs::read_to_string(&profile_path) {
            Ok(text) => text,
            Err(err) if err.kind() == io::ErrorKind::NotFound => String::new(),
            Err(err) => return Err(format!("read {}: {err}", profile_path.display())),
        };
        let effective_cores = workers.map_or(self.logical_cores, |w| w.min(self.logical_cores).max(1));
        Ok(parse_profile_summary(
            &profile_text,
            stats::u64_to_f64(measured.wall_ns) / 1_000_000.0,
            stats::u64_to_f64(measured.cpu_ns) / 1_000_000.0,
            measured.rss_bytes,
            effective_cores,
        ))
    }

    /// Executes one stressor measurement (handling cold vs `inc-store` seed-then-edit semantics).
    fn measure_stressor(
        &self,
        blaze_bin: &Path,
        ws: &GeneratedWorkspace,
        run_root: &Path,
        mode: BuildMode,
        workers: Option<u32>,
        tag: &str,
        edit_gen: usize,
    ) -> Result<ProfileSummary, String> {
        let proj_dir = run_root.join(format!("proj-{tag}"));
        let store_dir = run_root.join(format!("home-{tag}"));
        materialize_workspace(&proj_dir, ws)?;

        if ws.requires_seed_warmup {
            // Seed the store with all N items, then apply a 1-line edit to the leaf crate and
            // time only the scoped rebuild.
            drop(self.run_blaze(
                blaze_bin,
                &proj_dir,
                &store_dir,
                mode,
                None,
                workers,
                &format!("{tag}-seed"),
            )?);
            apply_one_line_edit(&proj_dir, &ws.edit_spec, edit_gen)?;
        }

        self.run_blaze(
            blaze_bin,
            &proj_dir,
            &store_dir,
            mode,
            ws.scoped_package.as_deref(),
            workers,
            tag,
        )
    }
}

fn tail_file(path: &Path, max_lines: usize) -> String {
    let text = match read_text_lossy(path) {
        Ok(text) => text,
        Err(err) => return format!("read {}: {err}", path.display()),
    };
    let mut lines: Vec<&str> = text.lines().rev().take(max_lines).collect();
    lines.reverse();
    lines.join("\n")
}

fn output(text: &str) -> Result<(), String> {
    let mut out = io::stdout().lock();
    writeln!(out, "{text}").map_err(|err| format!("stdout: {err}"))
}

fn resolve_blaze_bin(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    if let Some(env_bin) = env::var_os("BLAZE_BIN") {
        return Ok(PathBuf::from(env_bin));
    }
    which(blaze_paths::BLAZE_BIN).ok_or_else(|| {
        format!(
            "could not find `{}` on PATH; pass --blaze <path> explicitly",
            blaze_paths::BLAZE_BIN
        )
    })
}

fn kpi_row(
    opts: &CommonOpts,
    crate_name: String,
    profile: &ProfileSummary,
    cores: u32,
    stressor: Option<Stressor>,
    wall_ms: f64,
) -> Result<KpiRow, String> {
    let ts_epoch_s = now_epoch_s()?;
    let incremental = stressor == Some(Stressor::IncStore);
    Ok(KpiRow {
        revision_id: opts.revision_id.clone().unwrap_or_else(|| format!("local-{ts_epoch_s}")),
        crate_name,
        cold_ms: if incremental { 0.0 } else { wall_ms },
        warm_ms: 0.0,
        inc_ms: if incremental { wall_ms } else { 0.0 },
        rss_mb: profile.rss_mb,
        binary_bytes: 0,
        fsyncs: profile.fsyncs,
        inlines: profile.inlines,
        parallelism: profile.avg_cores,
        brier_score: 0.0,
        cores,
        cpu_load_milli: 0,
        warm_vs_cold: (if incremental { "warm" } else { "cold" }).to_owned(),
        thermal: "nominal".to_owned(),
        ts_epoch_s,
    })
}

fn record_kpi(opts: &CommonOpts, row: KpiRow) -> Result<(), String> {
    if let Some(path) = &opts.kpi_file {
        return record_kpis_to_file(path, &[row]);
    }
    let cwd = env::current_dir()
        .map_err(|err| format!("resolve current directory for KPI ledger: {err}; pass --kpi-file"))?;
    let root = repo_root_from(&cwd).ok_or_else(|| {
        format!("no checkout found from {}; pass --kpi-file <path>", cwd.display())
    })?;
    record_kpis_to_file(&root.join(DEFAULT_KPIS_REL), &[row])
}

// String writes only fail when a formatter returns an error. Reject partial output.
fn check_format(result: std::fmt::Result) {
    if let Err(error) = result {
        blaze_script::fail("perfladder", &format!("formatting output failed: {error}"));
    }
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1)
        .map(|arg| arg.into_string().map_err(|bad| format!("argument is not UTF-8: {bad:?}")))
        .collect::<Result<Vec<_>, _>>();
    match args.and_then(|args| entry(&args)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            // A broken stderr leaves no diagnostic channel. Preserve the failure exit.
            drop(writeln!(io::stderr().lock(), "perfladder: {error}"));
            ExitCode::FAILURE
        }
    }
}

fn entry(args: &[String]) -> Result<bool, String> {
    let Some((cmd, rest)) = args.split_first() else {
        output(HELP.trim_end())?;
        return Ok(true);
    };
    match cmd.as_str() {
        "-h" | "--help" => {
            output(HELP.trim_end())?;
            Ok(true)
        }
        "selftest" => selftest_command(rest),
        "ladder" => ladder_command(rest),
        "scale" => scale_command(rest),
        "amdahl" => amdahl_command(rest),
        "ab" => ab_command(rest),
        raw if rest.is_empty() && raw.trim_start().starts_with('{') => json_dispatch(raw),
        other => Err(format!("unknown command {other:?}; see --help")),
    }
}

fn json_dispatch(raw: &str) -> Result<bool, String> {
    let value = json::parse(raw).map_err(|err| format!("invalid JSON input: {err}"))?;
    let cmd = value
        .get("command")
        .and_then(Value::as_str)
        .ok_or_else(|| "JSON input missing string `command` field".to_owned())?;
    if cmd.trim_start().starts_with('{') {
        return Err("JSON command must be a subcommand name".to_owned());
    }
    let mut synthesized: Vec<String> = vec![cmd.to_owned()];
    if let Some(map) = value.as_map() {
        for (key, v) in map.iter() {
            if key == "command" {
                continue;
            }
            let flag = format!("--{}", key.replace('_', "-"));
            if v.is_null() {
                continue;
            }
            // Match CLI arity before flattening. A string on a switch would
            // otherwise become an independent argument, and a bare value
            // flag could consume the next field's name.
            if matches!(flag.as_str(), "--json" | "--record-kpi" | "--fail-superlinear") {
                let flag_on = v.as_bool()
                    .ok_or_else(|| format!("JSON field `{key}` requires a boolean"))?;
                if flag_on {
                    synthesized.push(flag);
                }
            } else if let Some(s) = v.as_str() {
                synthesized.push(flag);
                synthesized.push(s.to_owned());
            } else if let Some(n) = v.as_u64() {
                synthesized.push(flag);
                synthesized.push(n.to_string());
            } else if let Some(list) = v.as_list() {
                let mut joined = String::new();
                for (index, item) in list.iter().enumerate() {
                    if index != 0 {
                        joined.push(',');
                    }
                    if let Some(n) = item.as_u64() {
                        joined.push_str(&n.to_string());
                    } else if let Some(s) = item.as_str() {
                        joined.push_str(s);
                    } else {
                        return Err(format!("unsupported list element in JSON field `{key}`"));
                    }
                }
                synthesized.push(flag);
                synthesized.push(joined);
            } else {
                return Err(format!("unsupported JSON value type for field `{key}`"));
            }
        }
    }
    entry(&synthesized)
}

fn next_flag<'a>(iter: &mut impl Iterator<Item = &'a str>, flag: &str) -> Result<&'a str, String> {
    iter.next().ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_common_flag<'a>(
    arg: &str,
    iter: &mut impl Iterator<Item = &'a str>,
    opts: &mut CommonOpts,
) -> Result<bool, String> {
    match arg {
        "--blaze" => {
            opts.blaze = Some(PathBuf::from(next_flag(iter, arg)?));
            Ok(true)
        }
        "--mode" => {
            opts.mode = BuildMode::parse(next_flag(iter, arg)?)?;
            Ok(true)
        }
        "--workers" => {
            let raw = next_flag(iter, arg)?;
            let parsed: u32 = raw.parse().map_err(|err| format!("invalid --workers {raw:?}: {err}"))?;
            if parsed == 0 {
                return Err("--workers must be >= 1".to_owned());
            }
            opts.workers = Some(parsed);
            Ok(true)
        }
        "--timeout" => {
            let raw = next_flag(iter, arg)?;
            let parsed: u64 = raw.parse().map_err(|err| format!("invalid --timeout {raw:?}: {err}"))?;
            if parsed == 0 {
                return Err("--timeout must be >= 1 second".to_owned());
            }
            if Instant::now().checked_add(Duration::from_secs(parsed)).is_none() {
                return Err(format!("--timeout {parsed} exceeds clock range"));
            }
            opts.timeout_secs = parsed;
            Ok(true)
        }
        "--work-dir" => {
            opts.work_dir = Some(PathBuf::from(next_flag(iter, arg)?));
            Ok(true)
        }
        "--json" => {
            opts.as_json = true;
            Ok(true)
        }
        "--record-kpi" => {
            opts.record_kpi = true;
            Ok(true)
        }
        "--rev" => {
            opts.revision_id = Some(next_flag(iter, arg)?.to_owned());
            Ok(true)
        }
        "--kpi-file" => {
            opts.kpi_file = Some(PathBuf::from(next_flag(iter, arg)?));
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn parse_csv_usize(raw: &str, flag: &str) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: usize = trimmed
            .parse()
            .map_err(|err| format!("invalid integer {trimmed:?} in {flag}: {err}"))?;
        if val == 0 {
            return Err(format!("{flag} values must be >= 1"));
        }
        out.push(val);
    }
    if out.is_empty() {
        return Err(format!("{flag} requires at least one value"));
    }
    Ok(out)
}

fn parse_csv_u32(raw: &str, flag: &str) -> Result<Vec<u32>, String> {
    let mut out = Vec::new();
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: u32 = trimmed
            .parse()
            .map_err(|err| format!("invalid integer {trimmed:?} in {flag}: {err}"))?;
        if val == 0 {
            return Err(format!("{flag} values must be >= 1"));
        }
        out.push(val);
    }
    if out.is_empty() {
        return Err(format!("{flag} requires at least one value"));
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Subcommand 1: `perfladder ladder`
// ---------------------------------------------------------------------------

fn ladder_command(rest: &[String]) -> Result<bool, String> {
    let mut opts = CommonOpts::default();
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        if !parse_common_flag(arg, &mut args, &mut opts)? {
            return Err(format!("unexpected ladder argument {arg:?}"));
        }
    }

    let blaze_bin = resolve_blaze_bin(opts.blaze.as_deref())?;
    let ws = WorkSpace::open(opts.work_dir.as_deref())?;
    let runner = Runner::new(ws.path(), opts.timeout_secs)?;
    let started = Instant::now();
    let mut rungs: Vec<RungResult> = Vec::with_capacity(7);

    // Rung 0: Warm no-op + 1-line edit on a small synthetic workspace.
    {
        let r0_ws = generate_stressor(Stressor::Breadth, 16);
        let proj_dir = ws.path().join("rung0-proj");
        let store_dir = ws.path().join("rung0-home");
        materialize_workspace(&proj_dir, &r0_ws)?;
        drop(runner.run_blaze(
            &blaze_bin,
            &proj_dir,
            &store_dir,
            opts.mode,
            None,
            opts.workers,
            "rung0-prime",
        )?);
        let noop_prof = runner.run_blaze(
            &blaze_bin,
            &proj_dir,
            &store_dir,
            opts.mode,
            None,
            opts.workers,
            "rung0-noop",
        )?;
        rungs.push(RungResult {
            rung: "R0".to_owned(),
            label: "warm_noop".to_owned(),
            kind: "warm".to_owned(),
            profile: noop_prof,
        });

        apply_one_line_edit(&proj_dir, &r0_ws.edit_spec, 2)?;
        let edit_prof = runner.run_blaze(
            &blaze_bin,
            &proj_dir,
            &store_dir,
            opts.mode,
            None,
            opts.workers,
            "rung0-edit",
        )?;
        rungs.push(RungResult {
            rung: "R0".to_owned(),
            label: "warm_1line_edit".to_owned(),
            kind: "inc".to_owned(),
            profile: edit_prof,
        });
    }

    // Rung 1: Synthetic cold stressors (breadth, cfg-borrow, dag).
    for (stressor, n) in [
        (Stressor::Breadth, 128_usize),
        (Stressor::CfgBorrow, 64_usize),
        (Stressor::Dag, 8_usize),
    ] {
        let spec = generate_stressor(stressor, n);
        let tag = format!("rung1-{}-{n}", stressor.as_str());
        let prof = runner.measure_stressor(
            &blaze_bin,
            &spec,
            ws.path(),
            opts.mode,
            opts.workers,
            &tag,
            2,
        )?;
        rungs.push(RungResult {
            rung: "R1".to_owned(),
            label: format!("{}_{n}", stressor.as_str()),
            kind: "cold".to_owned(),
            profile: prof,
        });
    }

    // Rung 2: Cold hello-world.
    {
        let hello = generate_hello_world();
        let prof = runner.measure_stressor(
            &blaze_bin,
            &hello,
            ws.path(),
            opts.mode,
            opts.workers,
            "rung2-hello-cold",
            2,
        )?;
        rungs.push(RungResult {
            rung: "R2".to_owned(),
            label: "hello_world".to_owned(),
            kind: "cold".to_owned(),
            profile: prof,
        });
    }

    // Rung 3: Scoped incremental build against seeded store (`inc-store`, N=256).
    {
        let inc = generate_stressor(Stressor::IncStore, 256);
        let prof = runner.measure_stressor(
            &blaze_bin,
            &inc,
            ws.path(),
            opts.mode,
            opts.workers,
            "rung3-inc-store-256",
            2,
        )?;
        rungs.push(RungResult {
            rung: "R3".to_owned(),
            label: "inc_store_256".to_owned(),
            kind: "inc".to_owned(),
            profile: prof,
        });
    }

    let total_wall_ms = started.elapsed().as_secs_f64() * 1000.0;

    if opts.record_kpi {
        let profile = |label: &str| {
            rungs.iter().find(|r| r.label == label).map(|r| &r.profile)
                .ok_or_else(|| format!("missing ladder rung {label}"))
        };
        let hello = profile("hello_world")?;
        let mut row = kpi_row(
            &opts, "perfladder_hello_world".to_owned(), hello,
            opts.workers.unwrap_or(runner.logical_cores), None, hello.wall_ms,
        )?;
        row.warm_ms = profile("warm_noop")?.wall_ms;
        row.inc_ms = profile("warm_1line_edit")?.wall_ms;
        record_kpi(&opts, row)?;
    }

    if opts.as_json {
        let payload = json::object([
            ("command", json::text("ladder")),
            ("mode", json::text(opts.mode.subcommand())),
            ("total_wall_ms", json::of(&stats::finite_or(total_wall_ms, 0.0))),
            ("rungs", json::list(rungs.iter().map(RungResult::snapshot))),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_ladder_tab(total_wall_ms, &rungs).trim_end())?;
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Subcommand 2: `perfladder scale`
// ---------------------------------------------------------------------------

fn scale_command(rest: &[String]) -> Result<bool, String> {
    let mut opts = CommonOpts::default();
    let mut stressor: Option<Stressor> = None;
    let mut sizes: Option<Vec<usize>> = None;
    let mut repeats = 1_usize;
    let mut fail_superlinear = false;

    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--stressor" => {
                stressor = Some(Stressor::parse(next_flag(&mut args, arg)?)?);
            }
            "--sizes" => {
                sizes = Some(parse_csv_usize(next_flag(&mut args, arg)?, arg)?);
            }
            "--repeats" => {
                let raw = next_flag(&mut args, arg)?;
                repeats = raw.parse().map_err(|err| format!("invalid --repeats {raw:?}: {err}"))?;
                if repeats == 0 {
                    return Err("--repeats must be >= 1".to_owned());
                }
            }
            "--fail-superlinear" => fail_superlinear = true,
            other => {
                if !parse_common_flag(other, &mut args, &mut opts)? {
                    return Err(format!("unexpected scale argument {other:?}"));
                }
            }
        }
    }

    let stressor = stressor.ok_or_else(|| "scale requires --stressor <breadth|cfg-borrow|dag|inc-store>".to_owned())?;
    let sizes = sizes.unwrap_or_else(|| stressor.default_sizes().to_vec());
    if sizes.iter().any(|&n| n <= 1) {
        return Err("scale requires all --sizes values to be >= 2".to_owned());
    }
    for &n in &sizes {
        stressor.validate_size(n)?;
    }
    let sample_count = sizes.len().checked_mul(repeats)
        .filter(|&count| count <= MAX_QUADRATIC_SAMPLES)
        .ok_or_else(|| format!("scale supports at most {MAX_QUADRATIC_SAMPLES} samples"))?;
    let mut distinct_sizes = sizes.clone();
    distinct_sizes.sort_unstable();
    distinct_sizes.dedup();
    if distinct_sizes.len() < 3 {
        return Err(
            "scale requires at least 3 distinct sizes >= 2 (e.g. --sizes 64,128,256,512)"
                .to_owned(),
        );
    }

    let blaze_bin = resolve_blaze_bin(opts.blaze.as_deref())?;
    let ws = WorkSpace::open(opts.work_dir.as_deref())?;
    let runner = Runner::new(ws.path(), opts.timeout_secs)?;

    let mut measurements: Vec<(usize, ProfileSummary)> = Vec::with_capacity(sample_count);
    let mut points: Vec<ScalingPoint> = Vec::with_capacity(sample_count);

    for (index, &n) in sizes.iter().enumerate() {
        let spec = generate_stressor(stressor, n);
        for rep in 0..repeats {
            let tag = format!("scale-{index}-{}-{n}-r{rep}", stressor.as_str());
            let prof = runner.measure_stressor(
                &blaze_bin,
                &spec,
                ws.path(),
                opts.mode,
                opts.workers,
                &tag,
                rep + 2,
            )?;
            points.push(ScalingPoint { n: stats::count_f64(n), wall_ms: prof.wall_ms.max(0.001) });
            measurements.push((n, prof));
        }
    }

    let report = fit_scaling(&points)?;

    if opts.record_kpi {
        if let Some((last_n, last_prof)) = measurements.last() {
            let row = kpi_row(
                &opts, format!("scale_{}_{last_n}", stressor.as_str()), last_prof,
                opts.workers.unwrap_or(runner.logical_cores), Some(stressor), last_prof.wall_ms,
            )?;
            record_kpi(&opts, row)?;
        }
    }

    if opts.as_json {
        let samples_json = measurements.iter().map(|(n, prof)| {
            json::object([("n", json::of(n)), ("profile", prof.snapshot())])
        });
        let payload = json::object([
            ("command", json::text("scale")),
            ("stressor", json::text(stressor.as_str())),
            ("mode", json::text(opts.mode.subcommand())),
            ("scaling", report.snapshot()),
            ("samples", json::list(samples_json)),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_scaling_tab(stressor.as_str(), &measurements, &report).trim_end())?;
    }

    Ok(!(fail_superlinear && report.superlinear_trap))
}

// ---------------------------------------------------------------------------
// Subcommand 3: `perfladder amdahl`
// ---------------------------------------------------------------------------

fn amdahl_command(rest: &[String]) -> Result<bool, String> {
    let mut opts = CommonOpts::default();
    let mut stressor: Option<Stressor> = None;
    let mut size: Option<usize> = None;
    let mut cores: Vec<u32> = vec![1, 2, 4, 8];

    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--stressor" => {
                stressor = Some(Stressor::parse(next_flag(&mut args, arg)?)?);
            }
            "--size" => {
                let raw = next_flag(&mut args, arg)?;
                let parsed: usize = raw.parse().map_err(|err| format!("invalid --size {raw:?}: {err}"))?;
                if parsed == 0 {
                    return Err("--size must be >= 1".to_owned());
                }
                size = Some(parsed);
            }
            "--cores" => {
                cores = parse_csv_u32(next_flag(&mut args, arg)?, arg)?;
            }
            other => {
                if !parse_common_flag(other, &mut args, &mut opts)? {
                    return Err(format!("unexpected amdahl argument {other:?}"));
                }
            }
        }
    }

    let stressor = stressor
        .ok_or_else(|| "amdahl requires --stressor <breadth|cfg-borrow|dag|inc-store>".to_owned())?;
    let size = size.unwrap_or_else(|| stressor.default_single_size());
    stressor.validate_size(size)?;
    let mut distinct_cores = cores.clone();
    distinct_cores.sort_unstable();
    distinct_cores.dedup();
    if distinct_cores.len() < 2 {
        return Err(
            "amdahl requires at least 2 distinct core counts (e.g. --cores 1,2,4,8)".to_owned(),
        );
    }

    let blaze_bin = resolve_blaze_bin(opts.blaze.as_deref())?;
    let ws = WorkSpace::open(opts.work_dir.as_deref())?;
    let runner = Runner::new(ws.path(), opts.timeout_secs)?;
    let spec = generate_stressor(stressor, size);

    let mut measurements: Vec<(u32, ProfileSummary)> = Vec::new();
    let mut points: Vec<CorePoint> = Vec::new();
    for (idx, &p) in cores.iter().enumerate() {
        let tag = format!("amdahl-{}-{size}-p{p}-{idx}", stressor.as_str());
        let prof = runner.measure_stressor(
            &blaze_bin,
            &spec,
            ws.path(),
            opts.mode,
            Some(p),
            &tag,
            idx + 2,
        )?;
        points.push(CorePoint { cores: p, wall_ms: prof.wall_ms.max(0.001) });
        measurements.push((p, prof));
    }

    let report = fit_amdahl(&points)?;

    if opts.record_kpi {
        if let Some((max_p, max_prof)) = measurements.iter().max_by_key(|(c, _)| *c) {
            let mut row = kpi_row(
                &opts, format!("amdahl_{}_{size}", stressor.as_str()), max_prof,
                *max_p, Some(stressor), max_prof.wall_ms,
            )?;
            row.parallelism = report.effective_parallelism;
            record_kpi(&opts, row)?;
        }
    }

    if opts.as_json {
        let samples_json = measurements.iter().map(|(c, prof)| {
            json::object([("workers", json::of(c)), ("profile", prof.snapshot())])
        });
        let payload = json::object([
            ("command", json::text("amdahl")),
            ("stressor", json::text(stressor.as_str())),
            ("size", json::of(&size)),
            ("amdahl", report.snapshot()),
            ("samples", json::list(samples_json)),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_amdahl_tab(stressor.as_str(), size, &measurements, &report).trim_end())?;
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Subcommand 4: `perfladder ab`
// ---------------------------------------------------------------------------

fn ab_command(rest: &[String]) -> Result<bool, String> {
    let mut opts = CommonOpts::default();
    let mut baseline: Option<PathBuf> = None;
    let mut candidate: Option<PathBuf> = None;
    let mut stressor: Option<Stressor> = None;
    let mut size: Option<usize> = None;
    let mut max_pairs = DEFAULT_AB_MAX_PAIRS;
    let mut min_pairs = DEFAULT_AB_MIN_PAIRS;
    let mut seed = DEFAULT_AB_SEED;

    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--baseline" => baseline = Some(PathBuf::from(next_flag(&mut args, arg)?)),
            "--candidate" => candidate = Some(PathBuf::from(next_flag(&mut args, arg)?)),
            "--stressor" => stressor = Some(Stressor::parse(next_flag(&mut args, arg)?)?),
            "--size" => {
                let raw = next_flag(&mut args, arg)?;
                let parsed: usize = raw.parse().map_err(|err| format!("invalid --size {raw:?}: {err}"))?;
                if parsed == 0 {
                    return Err("--size must be >= 1".to_owned());
                }
                size = Some(parsed);
            }
            "--max-pairs" => {
                let raw = next_flag(&mut args, arg)?;
                max_pairs = raw.parse().map_err(|err| format!("invalid --max-pairs {raw:?}: {err}"))?;
                if max_pairs == 0 || max_pairs > MAX_QUADRATIC_SAMPLES {
                    return Err(format!("--max-pairs must be in 1..={MAX_QUADRATIC_SAMPLES}"));
                }
            }
            "--min-pairs" => {
                let raw = next_flag(&mut args, arg)?;
                min_pairs = raw.parse().map_err(|err| format!("invalid --min-pairs {raw:?}: {err}"))?;
                if min_pairs == 0 {
                    return Err("--min-pairs must be >= 1".to_owned());
                }
            }
            "--seed" => {
                let raw = next_flag(&mut args, arg)?;
                seed = raw.parse().map_err(|err| format!("invalid --seed {raw:?}: {err}"))?;
            }
            other => {
                if !parse_common_flag(other, &mut args, &mut opts)? {
                    return Err(format!("unexpected ab argument {other:?}"));
                }
            }
        }
    }

    let baseline = baseline.ok_or_else(|| "ab requires --baseline <blazeA>".to_owned())?;
    let candidate = candidate.ok_or_else(|| "ab requires --candidate <blazeB>".to_owned())?;
    let stressor = stressor
        .ok_or_else(|| "ab requires --stressor <breadth|cfg-borrow|dag|inc-store>".to_owned())?;
    let size = size.unwrap_or_else(|| stressor.default_single_size());
    stressor.validate_size(size)?;
    let min_pairs = min_pairs.min(max_pairs);

    let ws = WorkSpace::open(opts.work_dir.as_deref())?;
    let runner = Runner::new(ws.path(), opts.timeout_secs)?;
    let spec = generate_stressor(stressor, size);
    let schedule = interleaved_schedule(max_pairs, seed);

    let mut pairs: Vec<AbPair> = Vec::with_capacity(max_pairs);
    let mut final_report = None;
    let mut last_cand_prof: Option<ProfileSummary> = None;

    for (idx, &order_ab) in schedule.iter().enumerate() {
        let edit_gen = idx + 2;
        let (a_prof, b_prof) = if order_ab {
            let a = runner.measure_stressor(
                &baseline,
                &spec,
                ws.path(),
                opts.mode,
                opts.workers,
                &format!("ab-p{idx}-a"),
                edit_gen,
            )?;
            let b = runner.measure_stressor(
                &candidate,
                &spec,
                ws.path(),
                opts.mode,
                opts.workers,
                &format!("ab-p{idx}-b"),
                edit_gen,
            )?;
            (a, b)
        } else {
            let b = runner.measure_stressor(
                &candidate,
                &spec,
                ws.path(),
                opts.mode,
                opts.workers,
                &format!("ab-p{idx}-b"),
                edit_gen,
            )?;
            let a = runner.measure_stressor(
                &baseline,
                &spec,
                ws.path(),
                opts.mode,
                opts.workers,
                &format!("ab-p{idx}-a"),
                edit_gen,
            )?;
            (a, b)
        };
        pairs.push(AbPair {
            pair_index: idx,
            order_ab,
            baseline_ms: a_prof.wall_ms.max(0.001),
            candidate_ms: b_prof.wall_ms.max(0.001),
        });
        last_cand_prof = Some(b_prof);

        let report = compare_ab(&pairs, min_pairs, seed)?;
        let should_stop = pairs.len() >= min_pairs && report.decision.should_stop();
        final_report = Some(report);
        if should_stop {
            break;
        }
    }

    let report = final_report.ok_or_else(|| "ab collected zero pairs".to_owned())?;
    let base_label = baseline.display().to_string();
    let cand_label = candidate.display().to_string();

    if opts.record_kpi {
        let profile = last_cand_prof.as_ref().ok_or("missing candidate profile")?;
        let mut row = kpi_row(
            &opts, format!("ab_{}_{size}", stressor.as_str()), profile,
            opts.workers.unwrap_or(runner.logical_cores), Some(stressor), report.candidate.p50,
        )?;
        if report.baseline.bimodal_or_noisy || report.candidate.bimodal_or_noisy {
            row.thermal = "noisy".to_owned();
        }
        record_kpi(&opts, row)?;
    }

    if opts.as_json {
        let pairs_json = pairs.iter().map(|p| {
            json::object([
                ("pair_index", json::of(&p.pair_index)),
                ("order", json::text(if p.order_ab { "AB" } else { "BA" })),
                ("baseline_ms", json::of(&p.baseline_ms)),
                ("candidate_ms", json::of(&p.candidate_ms)),
            ])
        });
        let payload = json::object([
            ("command", json::text("ab")),
            ("stressor", json::text(stressor.as_str())),
            ("size", json::of(&size)),
            ("baseline", json::text(&base_label)),
            ("candidate", json::text(&cand_label)),
            ("report", report.snapshot()),
            ("pairs", json::list(pairs_json)),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_ab_tab(stressor.as_str(), size, &base_label, &cand_label, &report).trim_end())?;
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Subcommand 5: `perfladder selftest`
// ---------------------------------------------------------------------------

fn selftest_command(rest: &[String]) -> Result<bool, String> {
    let mut as_json = false;
    for arg in rest {
        match arg.as_str() {
            "--json" => as_json = true,
            other => return Err(format!("unexpected selftest argument {other:?}")),
        }
    }

    let cases = all_selftest_cases();
    let all_ok = cases.iter().all(|c| c.passed);

    if as_json {
        let payload = json::object([
            ("command", json::text("selftest")),
            ("ok", json::of(&all_ok)),
            ("cases", json::list(cases.iter().map(SelftestCase::snapshot))),
        ]);
        output(&json::to_string_pretty(&payload))?;
    } else {
        output(format_selftest_tab(&cases).trim_end())?;
    }
    Ok(all_ok)
}

fn all_selftest_cases() -> Vec<SelftestCase> {
    let mut cases = run_stats_selftest();

    // 9. Profile parser extracts phases, LPT tail, RSS, fsyncs, avg_cores, and >50% alerts.
    {
        let sample_profile = "\
phases       process start to runtime start 1000000 · bodies 620000000 · names 120000000 · in main 1000000000\n\
build phases mode=aot front=620ms lto=180ms link=50ms fsyncs=14\n\
bodies: lpt tail: bodies_max_single_ms=410.5 bodies_lpt_tail_ratio=0.66 (wall_over_ideal=3.10x)\n\
meter        accounted of the process's totals: user 2400ms · most resident 256.0 MiB\n";
        let summary = parse_profile_summary(sample_profile, 1000.0, 2500.0, 128 * 1024 * 1024, 16);
        let has_phase_alert = summary.alerts.iter().any(|a| a.contains(">50% PHASE"));
        let has_lpt_alert = summary.alerts.iter().any(|a| a.contains(">50% LPT TAIL"));
        let pass = (summary.bodies_max_single_ms - 410.5).abs() < 1e-6
            && (summary.bodies_lpt_tail_ratio - 0.66).abs() < 1e-6
            && (summary.rss_mb - 256.0).abs() < 1e-6
            && summary.fsyncs == 14
            && (summary.avg_cores - 2.5).abs() < 1e-6
            && has_phase_alert
            && has_lpt_alert;
        cases.push(SelftestCase {
            name: "profile_parser_and_alerts",
            passed: pass,
            detail: format!(
                "avg_cores={:.2} rss_mb={:.1} max_single={:.1} lpt={:.2} fsyncs={} alerts={}",
                summary.avg_cores,
                summary.rss_mb,
                summary.bodies_max_single_ms,
                summary.bodies_lpt_tail_ratio,
                summary.fsyncs,
                summary.alerts.len()
            ),
        });
    }

    // 10. All 4 synthetic stressor generators + hello_world produce valid manifests & edit anchors.
    {
        let mut all_valid = true;
        let mut checked = 0_usize;
        for stressor in Stressor::ALL {
            let ws = generate_stressor(stressor, 16);
            let has_cargo = ws.files.iter().any(|(p, _)| p == "Cargo.toml");
            let has_anchor = ws.files.iter().any(|(p, body)| {
                p == &ws.edit_spec.rel_path && body.contains(&ws.edit_spec.needle_prefix)
            });
            if ws.name.is_empty() || !has_cargo || !has_anchor {
                all_valid = false;
            }
            checked += 1;
        }
        let hello = generate_hello_world();
        if hello.name.is_empty() || !hello.files.iter().any(|(p, _)| p == "Cargo.toml") {
            all_valid = false;
        }
        checked += 1;
        cases.push(SelftestCase {
            name: "stressor_generators_valid",
            passed: all_valid,
            detail: format!("checked={checked} generators"),
        });
    }

    // 11. `tools/orc/kpis.tab` append preserves header & existing rows and emits 16-column rows.
    {
        let seed_tab = "\
# Committed repo KPI baseline ledger (`tools/orc/kpis.tab`).\n\
[[revision_id crate cold_ms warm_ms inc_ms rss_mb binary_bytes fsyncs inlines parallelism brier_score cores cpu_load_milli warm_vs_cold thermal ts_epoch_s];\n\
  [r20261209-01 hello_world 21000.0 140.0 135.0 110.0 3479552 17 1432 5.6 0.03 16 125 warm nominal 1796790800]]\n";
        let rows = [KpiRow {
            revision_id: "r20261209-02".to_owned(),
            crate_name: "perfladder_hello_world".to_owned(),
            cold_ms: 950.0,
            warm_ms: 42.0,
            inc_ms: 68.0,
            rss_mb: 88.5,
            binary_bytes: 0,
            fsyncs: 4,
            inlines: 120,
            parallelism: 6.2,
            brier_score: 0.02,
            cores: 16,
            cpu_load_milli: 100,
            warm_vs_cold: "cold".to_owned(),
            thermal: "nominal".to_owned(),
            ts_epoch_s: 1_796_800_000,
        }];
        let reordered = seed_tab.replace("cold_ms warm_ms", "warm_ms cold_ms");
        let short = seed_tab.replace(" nominal 1796790800", " nominal");
        let quoted = seed_tab.replace("r20261209-01", r#""revision ] \"example\"""#);
        let appended = match append_kpi_tab_text(seed_tab, &rows) {
            Ok(text) => text,
            Err(detail) => {
                cases.push(SelftestCase { name: "kpi_tab_append_roundtrip", passed: false, detail });
                return cases;
            }
        };
        let row_lines: Vec<&str> = appended
            .lines()
            .filter(|l| l.trim_start().starts_with('[') && !l.trim_start().starts_with("[["))
            .collect();
        let last_cols = row_lines
            .last()
            .map_or(0, |l| l.trim().trim_matches(|c| c == '[' || c == ']').split_whitespace().count());
        let pass = row_lines.len() == 2
            && append_kpi_tab_text(&reordered, &rows).is_err()
            && append_kpi_tab_text(&short, &rows).is_err()
            && append_kpi_tab_text(&quoted, &rows).is_ok()
            && append_kpi_tab_text(seed_tab.trim_end().trim_end_matches(']'), &rows).is_err()
            && last_cols == 16
            && appended.trim_end().ends_with("]]")
            && appended.contains("r20261209-01")
            && appended.contains("r20261209-02");
        cases.push(SelftestCase {
            name: "kpi_tab_append_roundtrip",
            passed: pass,
            detail: format!("rows={} cols={last_cols}", row_lines.len()),
        });
    }

    cases
}

#[cfg(test)]
mod tests {
    use super::all_selftest_cases;

    #[test]
    fn selftest_controls_all_pass() {
        for case in all_selftest_cases() {
            assert!(case.passed, "selftest failed: {} -> {}", case.name, case.detail);
        }
    }
}
