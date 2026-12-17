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
#[path = "perfladder/curriculum.rs"]
mod curriculum;
#[path = "thirdparty/lock.rs"]
mod directory_lock;

mod lock {
    pub(super) use super::directory_lock::directory;

    // The shared directory opener permits symlinks. Report and ledger files must
    // reject final-component symlinks atomically, even during a path substitution.
    #[cfg(unix)]
    pub(super) fn open_read(path: &std::path::Path) -> std::io::Result<std::fs::File> {
        use std::{
            env::consts::{ARCH, OS},
            fs::File,
            io,
            os::unix::fs::OpenOptionsExt,
        };

        // (O_NONBLOCK, O_NOFOLLOW) from library/vendor/libc-0.2.191/src/unix.
        let (nonblock, nofollow) = match (OS, ARCH) {
            (
                "macos" | "ios" | "watchos" | "tvos" | "visionos" | "freebsd" | "dragonfly"
                | "openbsd" | "netbsd",
                _,
            ) => (4, 0x100),
            ("linux" | "android", "arm" | "aarch64" | "m68k" | "powerpc" | "powerpc64") => {
                (2048, 0x8000)
            }
            ("linux", "mips" | "mips64" | "mips32r6" | "mips64r6") | ("solaris" | "illumos", _) => {
                (128, 0x20000)
            }
            ("linux", "sparc" | "sparc64") => (0x4000, 0x20000),
            (
                "linux" | "android",
                "x86" | "x86_64" | "riscv32" | "riscv64" | "loongarch64" | "s390x" | "csky"
                | "hexagon",
            ) => (2048, 0x20000),
            ("aix", _) => (4, 0x1000000),
            ("cygwin" | "rtems" | "vita", _) => (0x4000, 0x100000),
            ("haiku", _) => (128, 0x80000),
            ("nto", _) => (128, 0o10000),
            ("hurd", _) => (8, 0x100000),
            ("redox", _) => (0x40000, i32::MIN),
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    format!("unknown O_NONBLOCK | O_NOFOLLOW flags for {OS}/{ARCH}"),
                ));
            }
        };
        File::options().read(true).custom_flags(nonblock | nofollow).open(path)
    }

    #[cfg(all(test, unix))]
    #[test]
    fn read_rejects_symlink_to_regular_file() -> Result<(), Box<dyn std::error::Error>> {
        let temp = blaze_script::TempDir::new("perfladder-nofollow-")?;
        let regular = temp.path().join("regular");
        let alias = temp.path().join("alias");
        std::fs::write(&regular, "content")?;
        std::os::unix::fs::symlink(&regular, &alias)?;
        assert!(open_read(&regular)?.metadata()?.is_file());
        assert!(open_read(&alias).is_err());
        Ok(())
    }
}
#[path = "perfladder/measure.rs"]
mod measure;
#[path = "perfladder/profile.rs"]
mod profile;
#[path = "perfladder/report.rs"]
mod report;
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
    process::{ExitCode, ExitStatus},
    thread,
    time::{Duration, Instant},
};
#[cfg(unix)]
use std::{
    fs::OpenOptions,
    os::unix::{fs::OpenOptionsExt, process::CommandExt},
    process::{Child, Command, Stdio},
    sync::{Arc, Condvar, Mutex, PoisonError, mpsc},
};

use blaze_script::{
    TempDir,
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
const DEFAULT_CRATE_CURRICULUM_TIMEOUT_SECS: u64 = 600;
const DEFAULT_AB_MAX_PAIRS: usize = 12;
const DEFAULT_AB_MIN_PAIRS: usize = 3;
const DEFAULT_AB_SEED: u64 = 42;
// Both Walsh averages and Theil–Sen slopes need triangular f64 arrays (~256 MiB).
const MAX_QUADRATIC_SAMPLES: usize = 8192;

const HELP: &str = r#"Usage: blaze run -q -p scripts --bin perfladder -- <command>

  ladder   [--blaze <path>] [--mode check|build] [--workers <N>] [--timeout <sec>]
           [--work-dir <dir>] [--json] [--record-kpi] [--rev <id>] [--kpi-file <path>]
           [--suite default|fn-curriculum|crate-curriculum] [--samples 3]
           [--baseline <perfladder-report.json>] [--report-dir <dir>] [--repo-root <dir>]
           [--fail-on-regression] [--fail-wasted] [--fail-superlinear]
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

Curricula sample 🧊 cold, 🔅 warm no-op and 🔅 body edit (1..8192 runs each).
Use --mode build for code generation. Function rungs also measure edits with 50 extra functions.
Function scaling measures the same workload with N = 16, 32, 64, 128 functions.
Crate scaling counts each rung's transitive closure of declared local normal and build dependencies.
Curriculum reports go to --report-dir or the run directory under --work-dir.
With neither option, function reports use .blaze/perfladder and crate reports use
a dedicated run directory under the system temporary directory.
On ladder, --samples and --fail-superlinear require a curriculum suite.
Crate probes require a clean --repo-root (default checkout) and edit only a
temporary detached Git clone. C5 self-host goals require --mode build.
Crate work, reports and KPI files must be outside the checkout. With --record-kpi,
crate runs default to kpis.tab in the run directory unless --kpi-file is given.
Gates cover >15% baseline regressions, wasted warm/edit entries and curriculum α >1.35.
--timeout bounds consecutive seconds without CPU or output progress
(default 600s for crate-curriculum, 60s otherwise).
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

    fn validate_telemetry(
        self,
        start_text: &str,
        summary: &ProfileSummary,
    ) -> Result<(), &'static str> {
        match self {
            Self::Build if start_text.trim().is_empty() => Err("missing or empty .blaze/start.txt"),
            Self::Build if !summary.has_build_telemetry => {
                Err("no recognized build telemetry in .blaze/start.txt")
            }
            Self::Check if !summary.has_recognized_telemetry => {
                Err("no recognized telemetry for check")
            }
            Self::Build | Self::Check => Ok(()),
        }
    }
}

struct CommonOpts {
    blaze: Option<PathBuf>,
    mode: BuildMode,
    workers: Option<u32>,
    timeout_secs: u64,
    timeout_explicit: bool,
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
            timeout_explicit: false,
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
                let temp =
                    TempDir::new("perfladder-").map_err(|err| format!("create temp dir: {err}"))?;
                let root = fs::canonicalize(temp.path())
                    .map_err(|err| format!("resolve temp dir {}: {err}", temp.path().display()))?;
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

    fn env<'a>(&'a self, blaze_home: &'a Path) -> [(&'static str, &'a OsStr); 6] {
        [
            (blaze_paths::env_vars::HOME, self.home_dir.as_os_str()),
            ("PATH", self.path_env.as_os_str()),
            ("TERM", OsStr::new("dumb")),
            ("LANG", OsStr::new("C.UTF-8")),
            ("BLAZE_NO_DAEMON", OsStr::new("1")),
            (blaze_paths::env_vars::BLAZE_HOME, blaze_home.as_os_str()),
        ]
    }

    fn run_blaze(
        &self,
        blaze_bin: &Path,
        command_cwd: &Path,
        profile_root: &Path,
        blaze_home: &Path,
        mode: BuildMode,
        packages: &[String],
        workers: Option<u32>,
        log_name: &str,
    ) -> Result<ProfileSummary, String> {
        fs::create_dir_all(blaze_home)
            .map_err(|err| format!("create {}: {err}", blaze_home.display()))?;
        // The child changes directory. Resolve relative paths here, preserving bare PATH names.
        let program = if blaze_bin.is_relative() && blaze_bin.components().count() > 1 {
            env::current_dir()
                .map_err(|err| format!("resolve current directory: {err}"))?
                .join(blaze_bin)
        } else {
            blaze_bin.to_path_buf()
        };
        let mut argv = vec![mode.subcommand().to_owned()];
        for pkg in packages {
            argv.push("-p".to_owned());
            argv.push(pkg.clone());
        }
        if let Some(w) = workers {
            argv.push("--workers".to_owned());
            argv.push(w.max(1).to_string());
        }

        let log_path = self.logs_dir.join(log_name);
        let env = self.env(blaze_home);
        // A nested workspace can widen the checkout anchor above the command directory.
        let paths = [
            log_path.with_extension("out"),
            log_path.with_extension("err"),
            profile_root.join(blaze_paths::checkout::PROFILE),
            profile_root.join(blaze_paths::checkout::START),
        ];
        let [out, err, profile_path, start_path] = &paths;
        // A checked-in .blaze symlink must not redirect cleanup outside the checkout.
        let state = profile_root.join(blaze_paths::checkout::STATE);
        match state.symlink_metadata() {
            Ok(meta) if !meta.is_dir() => {
                return Err(format!("expected a real directory at {}", state.display()));
            }
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => return Err(format!("inspect {}: {err}", state.display())),
        }
        // A stale file may have the same length and timestamp as the next profile.
        for path in [profile_path, start_path] {
            match fs::remove_file(path) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(err) => return Err(format!("remove stale profile {}: {err}", path.display())),
            }
        }
        let measured = run_with_stall_watchdog(
            &program,
            &argv,
            command_cwd,
            &env,
            &paths,
            log_name,
            self.timeout,
        )
        .map_err(|err| format!("{log_name}: {err}"))?;
        if !measured.status.success() {
            let err_tail = tail_file(err, 12);
            let out_tail = tail_file(out, 8);
            return Err(format!(
                "{log_name}: {} running `{} {}`\nstderr:\n{err_tail}\nstdout:\n{out_tail}",
                measured.status,
                program.display(),
                argv.join(" "),
            ));
        }

        let read_profile = |path: &Path| match fs::read_to_string(path) {
            Ok(text) => Ok(text),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(String::new()),
            Err(err) => Err(format!("read {}: {err}", path.display())),
        };
        let profile_text = read_profile(profile_path)?;
        let start_text = match mode {
            BuildMode::Build => read_profile(start_path)?,
            BuildMode::Check => String::new(),
        };
        if profile_text.trim().is_empty() && start_text.trim().is_empty() {
            return Err(match mode {
                BuildMode::Check => {
                    format!("{log_name}: missing or empty {}", profile_path.display())
                }
                BuildMode::Build => format!(
                    "{log_name}: missing or empty {} and {}",
                    profile_path.display(),
                    start_path.display()
                ),
            });
        }
        let effective_cores =
            workers.map_or(self.logical_cores, |w| w.min(self.logical_cores).max(1));
        let summary = profile::parse_profile_with_start(
            &profile_text,
            &start_text,
            u64::try_from(measured.wall.as_nanos())
                .map_err(|err| format!("{log_name}: wall time overflow: {err}"))?,
            // Live process-group samples omit exited workers. Only trust complete meter totals.
            None,
            None,
            effective_cores,
        );
        mode.validate_telemetry(&start_text, &summary).map_err(|e| format!("{log_name}: {e}"))?;
        Ok(summary)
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
                &proj_dir,
                &store_dir,
                mode,
                &[],
                workers,
                &format!("{tag}-seed"),
            )?);
            apply_one_line_edit(&proj_dir, &ws.edit_spec, edit_gen)?;
        }

        self.run_blaze(
            blaze_bin,
            &proj_dir,
            &proj_dir,
            &store_dir,
            mode,
            ws.scoped_package.as_slice(),
            workers,
            tag,
        )
    }
}

struct ChildMeasurement {
    status: ExitStatus,
    wall: Duration,
}

#[cfg(unix)]
#[derive(Debug)]
enum WatchdogError {
    Io(io::Error),
    ConfirmedStall { idle: Duration, elapsed: Duration },
}

#[cfg(unix)]
impl From<io::Error> for WatchdogError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

#[cfg(unix)]
impl std::fmt::Display for WatchdogError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(err) => write!(f, "{err}"),
            Self::ConfirmedStall { idle, elapsed } => write!(
                f,
                "confirmed stall (zero CPU/output progress for {:.1}s after {:.1}s total)",
                idle.as_secs_f64(),
                elapsed.as_secs_f64()
            ),
        }
    }
}

#[cfg(unix)]
fn private_log(path: &Path) -> io::Result<fs::File> {
    match fs::remove_file(path) {
        Ok(()) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(io::Error::other(format!("replace {}: {err}", path.display()))),
    }
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|err| io::Error::other(format!("create {}: {err}", path.display())))
}

#[cfg(any(unix, test))]
#[derive(Debug, PartialEq, Eq)]
struct GroupCpu {
    // Native /proc clock ticks on Linux, nanoseconds from ps elsewhere.
    total: u64,
    pids: Vec<u32>,
    has_subsecond_resolution: bool,
}

#[cfg(any(unix, test))]
impl GroupCpu {
    fn finish(mut self, leader: u32) -> io::Result<Self> {
        if !self.pids.contains(&leader) {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("CPU sample missing group leader {leader}"),
            ));
        }
        self.pids.sort_unstable();
        Ok(self)
    }

    #[cfg(unix)]
    fn checkpoint(&self) -> String {
        #[cfg(target_os = "linux")]
        return format!("{} ticks", self.total);
        #[cfg(not(target_os = "linux"))]
        return format!("{:.2}s", Duration::from_nanos(self.total).as_secs_f64());
    }
}

/// ps reports [[days-]hours:]minutes:seconds[.fraction].
#[cfg(any(test, all(unix, not(target_os = "linux"))))]
fn parse_ps_cputime(clock: &str) -> io::Result<u64> {
    let invalid =
        || io::Error::new(io::ErrorKind::InvalidData, format!("invalid ps CPU time: {clock:?}"));
    let number = |s: &str| s.parse::<u64>().map_err(|_| invalid());
    let (days, time) = clock.split_once('-').unwrap_or(("0", clock));
    let (prefix, seconds) = time.rsplit_once(':').ok_or_else(invalid)?;
    let (hours, minutes) = prefix.split_once(':').unwrap_or(("0", prefix));
    let (seconds, fraction) = seconds.split_once('.').unwrap_or((seconds, "0"));
    let seconds = number(seconds)?;
    if seconds >= 60 || fraction.len() > 9 {
        return Err(invalid());
    }
    let nanos =
        number(fraction)? * 10u64.pow(9 - u32::try_from(fraction.len()).map_err(|_| invalid())?);
    let mut value = number(days)?;
    for (scale, field) in
        [(24, number(hours)?), (60, number(minutes)?), (60, seconds), (1_000_000_000, nanos)]
    {
        value = value.checked_mul(scale).and_then(|v| v.checked_add(field)).ok_or_else(invalid)?;
    }
    Ok(value)
}

#[cfg(any(test, all(unix, not(target_os = "linux"))))]
fn parse_ps_pgid_tree(output: &str, pid: u32) -> io::Result<GroupCpu> {
    let mut cpu = GroupCpu { total: 0, pids: Vec::new(), has_subsecond_resolution: true };
    for line in output.lines().map(str::trim).filter(|line| !line.is_empty()) {
        let invalid = || {
            io::Error::new(io::ErrorKind::InvalidData, format!("invalid ps group sample: {line:?}"))
        };
        let mut fields = line.split_whitespace();
        let pgid = fields.next().ok_or_else(invalid)?;
        if pgid.parse::<u32>().map_err(|_| invalid())? == pid {
            let member =
                fields.next().ok_or_else(invalid)?.parse::<u32>().map_err(|_| invalid())?;
            let clock = fields.next().ok_or_else(invalid)?;
            if fields.next().is_some() {
                return Err(invalid());
            }
            cpu.pids.push(member);
            cpu.has_subsecond_resolution &= clock.contains('.');
            cpu.total = cpu.total.checked_add(parse_ps_cputime(clock)?).ok_or_else(invalid)?;
        }
    }
    cpu.finish(pid)
}

#[cfg(all(unix, not(target_os = "linux")))]
fn sample_process_group(pid: u32) -> io::Result<GroupCpu> {
    let mut command = Command::new("ps");
    // Include workers that exited and were reaped between samples.
    #[cfg(target_os = "macos")]
    command.arg("-S");
    let ps = command.args(["-o", "pgid=,pid=,cputime=", "-ax"]).env("LC_ALL", "C").output()?;
    if !ps.status.success() {
        return Err(io::Error::other(format!(
            "ps {}: {}",
            ps.status,
            String::from_utf8_lossy(&ps.stderr)
        )));
    }
    parse_ps_pgid_tree(&String::from_utf8_lossy(&ps.stdout), pid)
}

#[cfg(any(test, target_os = "linux"))]
fn parse_proc_stat(stat: &str) -> io::Result<(u32, u64)> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid /proc PID stat");
    // comm (field 2) can itself contain whitespace, newlines and closing parentheses.
    let end = stat.rfind(')').ok_or_else(invalid)?;
    let mut fields = stat.get(end..).ok_or_else(invalid)?.split_ascii_whitespace();
    // Starting at the closing ')' of field 2, skip state and ppid to pgrp (5).
    let pgrp = fields.nth(3).ok_or_else(invalid)?.parse::<u32>().map_err(|_| invalid())?;
    // Fields 14–17 are utime, stime, cutime and cstime, including waited children.
    let mut cpu_fields = fields.skip(8);
    let mut ticks = 0u64;
    for _ in 14..=17 {
        let value = cpu_fields.next().ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?;
        ticks = ticks.checked_add(value).ok_or_else(invalid)?;
    }
    Ok((pgrp, ticks))
}

#[cfg(target_os = "linux")]
fn sample_process_group(pid: u32) -> io::Result<GroupCpu> {
    sample_linux_pgid_tree(Path::new("/proc"), pid)
}

#[cfg(any(test, target_os = "linux"))]
fn sample_linux_pgid_tree(proc_root: &Path, pid: u32) -> io::Result<GroupCpu> {
    let mut cpu = GroupCpu { total: 0, pids: Vec::new(), has_subsecond_resolution: true };
    for entry in fs::read_dir(proc_root)? {
        let entry = entry.map_err(|err| {
            io::Error::new(err.kind(), format!("{} entry: {err}", proc_root.display()))
        })?;
        let name = entry.file_name();
        if !name.as_encoded_bytes().iter().all(u8::is_ascii_digit) {
            continue;
        }
        let member = name.to_string_lossy().parse::<u32>().map_err(|err| {
            io::Error::new(io::ErrorKind::InvalidData, format!("/proc PID {name:?}: {err}"))
        })?;
        let path = entry.path().join("stat");
        // Only a vanished nonleader is conclusive. An unreadable process could be a busy worker.
        let stat =
            fs::read(&path).and_then(|bytes| parse_proc_stat(&String::from_utf8_lossy(&bytes)));
        let (group, ticks) = match stat {
            Ok(sample) => sample,
            Err(err) if member != pid && err.kind() == io::ErrorKind::NotFound => continue,
            Err(err) => {
                return Err(io::Error::new(err.kind(), format!("{}: {err}", path.display())));
            }
        };
        if group == pid {
            cpu.pids.push(member);
            cpu.total = cpu
                .total
                .checked_add(ticks)
                .ok_or_else(|| io::Error::other("group CPU tick overflow"))?;
        }
    }
    cpu.finish(pid)
}

#[cfg(unix)]
fn kill_process_group(pid: u32) -> io::Result<()> {
    let mut kill = Command::new("/bin/kill");
    kill.arg("-KILL");
    // Disambiguate the negative process group from options on Linux.
    #[cfg(target_os = "linux")]
    kill.arg("--");
    let status = kill
        .arg(format!("-{pid}"))
        .status()
        .map_err(|err| io::Error::other(format!("kill process group {pid}: {err}")))?;
    if !status.success() {
        return Err(io::Error::other(format!("kill process group {pid}: {status}")));
    }
    Ok(())
}

/// Only this guard reaps the leader, keeping its PID reserved until the last signal.
#[cfg(unix)]
struct ChildGroupGuard(Option<Child>);

#[cfg(unix)]
impl ChildGroupGuard {
    fn try_wait(&mut self) -> io::Result<Option<(Instant, ExitStatus)>> {
        let Some(child) = &mut self.0 else {
            return Ok(None);
        };
        let Some(status) = child.try_wait()? else {
            return Ok(None);
        };
        let ended = Instant::now();
        self.0 = None;
        Ok(Some((ended, status)))
    }

    /// A normal exit racing the stall decision wins, even at the last poll.
    fn terminate(&mut self) -> io::Result<Option<(Instant, ExitStatus)>> {
        if let Some(done) = self.try_wait()? {
            return Ok(Some(done));
        }
        let Some(child) = &mut self.0 else {
            return Ok(None);
        };
        let pid = child.id();
        let mut failures = Vec::new();
        if let Err(err) = kill_process_group(pid) {
            failures.push(err.to_string());
        }
        if let Err(err) = child.kill() {
            failures.push(format!("kill child {pid}: {err}"));
        }
        match child.wait() {
            Ok(_) => self.0 = None,
            Err(err) => failures.push(format!("reap child {pid}: {err}")),
        }
        if failures.is_empty() { Ok(None) } else { Err(io::Error::other(failures.join("; "))) }
    }
}

#[cfg(unix)]
impl Drop for ChildGroupGuard {
    fn drop(&mut self) {
        if let Err(err) = self.terminate() {
            drop(writeln!(io::stderr().lock(), "perfladder: child cleanup failed: {err}"));
        }
    }
}

#[cfg(unix)]
fn output_lengths(paths: &[PathBuf; 4]) -> io::Result<[u64; 4]> {
    let mut sizes = [0; 4];
    for (index, (size, path)) in sizes.iter_mut().zip(paths).enumerate() {
        *size = match path.metadata() {
            Ok(meta) => meta.len(),
            // Only the profile and start files may legitimately be absent.
            Err(err) if index >= 2 && err.kind() == io::ErrorKind::NotFound => 0,
            Err(err) => return Err(io::Error::other(format!("inspect {}: {err}", path.display()))),
        };
    }
    Ok(sizes)
}

#[cfg(any(unix, test))]
#[derive(PartialEq, Eq)]
struct GroupSample {
    cpu: GroupCpu,
    sizes: [u64; 4],
}

#[cfg(unix)]
impl GroupSample {
    fn read(pid: u32, paths: &[PathBuf; 4]) -> io::Result<Self> {
        Ok(Self { cpu: sample_process_group(pid)?, sizes: output_lengths(paths)? })
    }
}

#[cfg(unix)]
const SAMPLE: Duration = Duration::from_millis(500);

#[cfg(unix)]
type SampleReceiver = mpsc::Receiver<(Instant, io::Result<GroupSample>)>;

/// The sampler can only observe the group. The polling thread alone owns its leader.
#[cfg(unix)]
struct SamplerGuard {
    stop: Arc<(Mutex<bool>, Condvar)>,
    worker: Option<thread::JoinHandle<()>>,
}

#[cfg(unix)]
impl SamplerGuard {
    fn start(pid: u32, paths: [PathBuf; 4]) -> io::Result<(Self, SampleReceiver)> {
        let stop = Arc::new((Mutex::new(false), Condvar::new()));
        let signal = Arc::clone(&stop);
        let (tx, rx) = mpsc::channel();
        let worker = thread::Builder::new().spawn(move || {
            let (lock, wake) = &*signal;
            loop {
                // Wait even on the first iteration so short runs never launch ps.
                let stopped = lock.lock().unwrap_or_else(PoisonError::into_inner);
                let (stopped, _) = wake
                    .wait_timeout_while(stopped, SAMPLE, |stop| !*stop)
                    .unwrap_or_else(PoisonError::into_inner);
                if *stopped {
                    break;
                }
                drop(stopped);
                let sample = GroupSample::read(pid, &paths);
                if tx.send((Instant::now(), sample)).is_err() {
                    break;
                }
            }
        })?;
        Ok((Self { stop, worker: Some(worker) }, rx))
    }

    fn join(&mut self) -> thread::Result<()> {
        self.worker.take().map_or(Ok(()), thread::JoinHandle::join)
    }
}

#[cfg(unix)]
impl Drop for SamplerGuard {
    fn drop(&mut self) {
        let (lock, wake) = &*self.stop;
        *lock.lock().unwrap_or_else(PoisonError::into_inner) = true;
        wake.notify_one();
        if self.join().is_err() {
            drop(writeln!(io::stderr().lock(), "perfladder: watchdog sampler panicked"));
        }
    }
}

#[cfg(any(unix, test))]
#[derive(Default)]
struct StallMonitor {
    baseline: Option<(GroupSample, Instant)>,
    #[cfg(unix)]
    failure_reported: bool,
}

#[cfg(any(unix, test))]
impl StallMonitor {
    fn confirms_stall(&self, idle: Duration, stall_timeout: Duration) -> bool {
        idle >= stall_timeout
            && self.baseline.as_ref().is_some_and(|(sample, _)| {
                sample.cpu.has_subsecond_resolution || idle >= Duration::from_secs(5)
            })
    }

    fn observe(&mut self, now: Instant, sample: io::Result<GroupSample>) -> io::Result<Duration> {
        let sample = sample.inspect_err(|_| self.baseline = None)?;
        // Even with identical CPU totals, worker churn breaks the proof of inactivity.
        if let Some((previous, last_progress)) = &self.baseline
            && previous == &sample
        {
            return Ok(now.duration_since(*last_progress));
        }
        self.baseline = Some((sample, now));
        Ok(Duration::ZERO)
    }
}

#[cfg(unix)]
impl StallMonitor {
    fn confirmed_idle(
        &mut self,
        now: Instant,
        sample: io::Result<GroupSample>,
        stall_timeout: Duration,
        log_name: &str,
    ) -> Option<Duration> {
        match self.observe(now, sample) {
            Ok(idle) => {
                self.failure_reported = false;
                (!idle.is_zero() && self.confirms_stall(idle, stall_timeout)).then_some(idle)
            }
            Err(err) => {
                if !self.failure_reported {
                    drop(writeln!(
                        io::stderr().lock(),
                        "perfladder: {log_name}: cannot confirm progress: {err}"
                    ));
                    self.failure_reported = true;
                }
                None
            }
        }
    }

    fn drain(
        &mut self,
        rx: &SampleReceiver,
        stall_timeout: Duration,
        log_name: &str,
    ) -> io::Result<Option<Duration>> {
        // A later observation can revoke a stall while the polling thread is descheduled.
        let mut latest_idle = None;
        loop {
            match rx.try_recv() {
                Ok((at, sample)) => {
                    latest_idle = self.confirmed_idle(at, sample, stall_timeout, log_name);
                }
                Err(mpsc::TryRecvError::Empty) => return Ok(latest_idle),
                Err(mpsc::TryRecvError::Disconnected) => {
                    return Err(io::Error::other("watchdog sampler disconnected"));
                }
            }
        }
    }
}

#[cfg(not(unix))]
fn run_with_stall_watchdog(
    _: &Path,
    _: &[String],
    _: &Path,
    _: &[(&str, &OsStr)],
    _: &[PathBuf; 4],
    _: &str,
    _: Duration,
) -> Result<ChildMeasurement, String> {
    Err("perfladder watchdog requires a Unix host (macOS or Linux)".to_owned())
}

#[cfg(unix)]
fn run_with_stall_watchdog(
    program: &Path,
    args: &[String],
    cwd: &Path,
    env: &[(&str, &OsStr)],
    paths: &[PathBuf; 4],
    log_name: &str,
    stall_timeout: Duration,
) -> Result<ChildMeasurement, WatchdogError> {
    const POLL: Duration = Duration::from_millis(1);
    const CHECKPOINT: Duration = Duration::from_secs(30);
    let [out, err, ..] = paths;
    let mut command = Command::new(program);
    command
        .env_clear()
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .envs(env.iter().copied())
        .stdout(private_log(out)?)
        .stderr(private_log(err)?);
    command.process_group(0);
    let began = Instant::now();
    let child = command.spawn().map_err(|err| {
        io::Error::other(format!("start {} in {}: {err}", program.display(), cwd.display()))
    })?;
    let pid = child.id();
    let mut guard = ChildGroupGuard(Some(child));
    let (mut sampler, mut rx) = match SamplerGuard::start(pid, paths.clone()) {
        Ok((worker, receiver)) => (Some(worker), Some(receiver)),
        Err(err) => {
            drop(writeln!(
                io::stderr().lock(),
                "perfladder: {log_name}: cannot start watchdog sampler: {err}; sampling synchronously"
            ));
            (None, None)
        }
    };
    let mut last_sample = Instant::now();
    let mut last_checkpoint = began;
    let mut monitor = StallMonitor::default();
    let (ended, status) = loop {
        if let Some(done) = guard.try_wait()? {
            break done;
        }
        if last_checkpoint.elapsed() >= CHECKPOINT {
            drop(writeln!(
                io::stderr().lock(),
                "perfladder: checkpoint {log_name} elapsed={:.1}s cpu={}",
                began.elapsed().as_secs_f64(),
                monitor.baseline.as_ref().map_or_else(
                    || "unavailable".to_owned(),
                    |(sample, _)| sample.cpu.checkpoint(),
                )
            ));
            last_checkpoint = Instant::now();
        }
        let candidate = match &rx {
            Some(receiver) => match monitor.drain(receiver, stall_timeout, log_name) {
                Ok(idle) => idle,
                Err(err) => {
                    rx = None;
                    let cause = if sampler.take().is_some_and(|mut worker| worker.join().is_err()) {
                        "watchdog sampler panicked".to_owned()
                    } else {
                        err.to_string()
                    };
                    drop(writeln!(
                        io::stderr().lock(),
                        "perfladder: {log_name}: {cause}; sampling synchronously"
                    ));
                    // Require a fresh baseline after the gap in observation.
                    monitor.baseline = None;
                    last_sample = Instant::now();
                    None
                }
            },
            None if last_sample.elapsed() >= SAMPLE => {
                let sample = GroupSample::read(pid, paths);
                last_sample = Instant::now();
                monitor.confirmed_idle(last_sample, sample, stall_timeout, log_name)
            }
            None => None,
        };
        if candidate.is_none() {
            thread::sleep(POLL);
            continue;
        }
        if let Some(done) = guard.try_wait()? {
            break done;
        }
        let fresh = GroupSample::read(pid, paths);
        if let Some(done) = guard.try_wait()? {
            break done;
        }
        if let Some(idle) = monitor.confirmed_idle(Instant::now(), fresh, stall_timeout, log_name) {
            let elapsed = began.elapsed();
            if let Some(done) = guard.terminate()? {
                break done;
            }
            return Err(WatchdogError::ConfirmedStall { idle, elapsed });
        }
    };
    Ok(ChildMeasurement { status, wall: ended.saturating_duration_since(began) })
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
        cores: profile.effective_cores,
        cpu_load_milli: 0,
        warm_vs_cold: (if incremental { "warm" } else { "cold" }).to_owned(),
        thermal: "nominal".to_owned(),
        ts_epoch_s,
    })
}

fn kpi_destination(opts: &CommonOpts) -> Result<PathBuf, String> {
    if let Some(path) = &opts.kpi_file {
        return Ok(path.clone());
    }
    let cwd = env::current_dir().map_err(|err| {
        format!("resolve current directory for KPI ledger: {err}; pass --kpi-file")
    })?;
    let root = repo_root_from(&cwd).ok_or_else(|| {
        format!("no checkout found from {}; pass --kpi-file <path>", cwd.display())
    })?;
    Ok(root.join(DEFAULT_KPIS_REL))
}

fn record_kpi(opts: &CommonOpts, row: &KpiRow) -> Result<(), String> {
    record_kpis_to_file(&kpi_destination(opts)?, std::slice::from_ref(row))
}

// String writes only fail when a formatter returns an error. Reject partial output.
fn check_format(result: std::fmt::Result) {
    if let Err(error) = result {
        blaze_script::fail("perfladder", &format!("formatting output failed: {error}"));
    }
}

fn main() -> ExitCode {
    let args = env::args_os()
        .skip(1)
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
    entry(&json_arguments(raw)?)
}

fn json_arguments(raw: &str) -> Result<Vec<String>, String> {
    let value = json::parse(raw).map_err(|err| format!("invalid JSON input: {err}"))?;
    if value.get("command").and_then(Value::as_list).is_some() {
        return Err("JSON field `command` does not accept an array".to_owned());
    }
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
            if let Some(list) = v.as_list() {
                if !matches!(key, "sizes" | "cores") {
                    return Err(format!("JSON field `{key}` does not accept an array"));
                }
                let values = list
                    .iter()
                    .map(|item| {
                        item.as_u64().map(|n| n.to_string()).ok_or_else(|| {
                            format!("JSON field `{key}` requires non-negative integers")
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                synthesized.push(flag);
                synthesized.push(values.join(","));
                continue;
            }
            let argument = match flag.as_str() {
                "--json"
                | "--record-kpi"
                | "--fail-superlinear"
                | "--fail-on-regression"
                | "--fail-wasted" => {
                    if v.as_bool()
                        .ok_or_else(|| format!("JSON field `{key}` requires a boolean"))?
                    {
                        synthesized.push(flag);
                    }
                    continue;
                }
                "--samples" | "--size" | "--repeats" | "--workers" | "--timeout"
                | "--max-pairs" | "--min-pairs" | "--seed" => v
                    .as_u64()
                    .ok_or_else(|| format!("JSON field `{key}` requires a non-negative integer"))?
                    .to_string(),
                _string_flag => v
                    .as_str()
                    .ok_or_else(|| format!("JSON field `{key}` requires a string"))?
                    .to_owned(),
            };
            synthesized.push(flag);
            synthesized.push(argument);
        }
    }
    Ok(synthesized)
}

fn next_flag<'a>(iter: &mut impl Iterator<Item = &'a str>, flag: &str) -> Result<&'a str, String> {
    let val = iter.next().ok_or_else(|| format!("{flag} requires a value"))?;
    if val.starts_with("--") {
        return Err(format!(
            "{flag} requires a value (got option {val:?}; pass ./{val} for a path)"
        ));
    }
    Ok(val)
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
            let parsed: u32 =
                raw.parse().map_err(|err| format!("invalid --workers {raw:?}: {err}"))?;
            if parsed == 0 {
                return Err("--workers must be >= 1".to_owned());
            }
            opts.workers = Some(parsed);
            Ok(true)
        }
        "--timeout" => {
            let raw = next_flag(iter, arg)?;
            let parsed: u64 =
                raw.parse().map_err(|err| format!("invalid --timeout {raw:?}: {err}"))?;
            if parsed == 0 {
                return Err("--timeout must be >= 1 second".to_owned());
            }
            if Instant::now().checked_add(Duration::from_secs(parsed)).is_none() {
                return Err(format!("--timeout {parsed} exceeds clock range"));
            }
            opts.timeout_secs = parsed;
            opts.timeout_explicit = true;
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
        _other => Ok(false),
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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum SuiteKind {
    #[default]
    Default,
    FnCurriculum,
    CrateCurriculum,
}

impl SuiteKind {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "default" => Ok(Self::Default),
            "fn-curriculum" => Ok(Self::FnCurriculum),
            "crate-curriculum" => Ok(Self::CrateCurriculum),
            other => Err(format!("unknown ladder suite {other:?}")),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::FnCurriculum => "fn-curriculum",
            Self::CrateCurriculum => "crate-curriculum",
        }
    }
}

#[derive(Default)]
struct LadderOpts {
    suite: SuiteKind,
    samples: usize,
    samples_explicit: bool,
    baseline: Option<PathBuf>,
    report_dir: Option<PathBuf>,
    repo_root: Option<PathBuf>,
    fail_on_regression: bool,
    fail_wasted: bool,
    fail_superlinear: bool,
}

fn parse_ladder(rest: &[String]) -> Result<(CommonOpts, LadderOpts), String> {
    let mut opts = CommonOpts::default();
    let mut ladder = LadderOpts { samples: 3, ..LadderOpts::default() };
    let mut args = rest.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--suite" => ladder.suite = SuiteKind::parse(next_flag(&mut args, arg)?)?,
            "--samples" => {
                ladder.samples_explicit = true;
                let raw = next_flag(&mut args, arg)?;
                ladder.samples =
                    raw.parse().map_err(|err| format!("invalid --samples {raw:?}: {err}"))?;
                if !(1..=MAX_QUADRATIC_SAMPLES).contains(&ladder.samples) {
                    return Err(format!("--samples must be in 1..={MAX_QUADRATIC_SAMPLES}"));
                }
            }
            "--baseline" => ladder.baseline = Some(next_flag(&mut args, arg)?.into()),
            "--report-dir" => ladder.report_dir = Some(next_flag(&mut args, arg)?.into()),
            "--repo-root" => ladder.repo_root = Some(next_flag(&mut args, arg)?.into()),
            "--fail-on-regression" => ladder.fail_on_regression = true,
            "--fail-wasted" => ladder.fail_wasted = true,
            "--fail-superlinear" => ladder.fail_superlinear = true,
            other => {
                if !parse_common_flag(other, &mut args, &mut opts)? {
                    return Err(format!("unexpected ladder argument {other:?}"));
                }
            }
        }
    }
    if ladder.suite == SuiteKind::Default && (ladder.samples_explicit || ladder.fail_superlinear) {
        return Err("--suite default does not support --samples or --fail-superlinear; choose fn-curriculum or crate-curriculum".to_owned());
    }
    if ladder.fail_on_regression && ladder.baseline.is_none() {
        return Err("--fail-on-regression requires --baseline".to_owned());
    }
    if ladder.suite == SuiteKind::CrateCurriculum && !opts.timeout_explicit {
        opts.timeout_secs = DEFAULT_CRATE_CURRICULUM_TIMEOUT_SECS;
    }
    Ok((opts, ladder))
}

fn canonical_or_nearest_ancestor(path: &Path) -> Result<PathBuf, String> {
    let absolute =
        std::path::absolute(path).map_err(|e| format!("resolve {}: {e}", path.display()))?;
    for ancestor in absolute.ancestors() {
        // A dangling symlink exists. Canonicalization must fail there, not skip over it.
        match fs::symlink_metadata(ancestor) {
            Ok(_) => {
                let resolved = fs::canonicalize(ancestor)
                    .map_err(|e| format!("resolve {}: {e}", ancestor.display()))?;
                let suffix = absolute
                    .strip_prefix(ancestor)
                    .map_err(|e| format!("resolve {}: {e}", absolute.display()))?;
                // Existing aliases are resolved by the filesystem. Fold every
                // missing component since its actual case is still unknown.
                return Ok(suffix.iter().fold(resolved, |mut key, component| {
                    key.push(component.to_ascii_lowercase());
                    key
                }));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                // create_dir_all could create an intermediate directory before walking back up.
                if ancestor.file_name().is_none() {
                    return Err(format!("unresolved path component in {}", absolute.display()));
                }
            }
            Err(e) => return Err(format!("inspect {}: {e}", ancestor.display())),
        }
    }
    Err(format!("no existing ancestor for {}", absolute.display()))
}

fn validate_crate_destinations(
    repo_root: &Path,
    opts: &CommonOpts,
    ladder: &LadderOpts,
) -> Result<(), String> {
    let temp = env::temp_dir();
    for (flag, path) in [
        ("--work-dir", Some(opts.work_dir.as_deref().unwrap_or(&temp))),
        ("--report-dir", ladder.report_dir.as_deref()),
        ("--kpi-file", opts.kpi_file.as_deref()),
    ] {
        if let Some(path) = path
            && canonical_or_nearest_ancestor(path)?.starts_with(repo_root)
        {
            return Err(format!(
                "{flag} {} must be outside checkout {}",
                path.display(),
                repo_root.display()
            ));
        }
    }
    Ok(())
}

fn validate_ladder_paths(
    opts: &CommonOpts,
    ladder: &LadderOpts,
    root: Option<&Path>,
) -> Result<(), String> {
    let report_dir =
        root.map_or_else(|| ladder.report_dir.as_deref(), |dir| report::report_dir(ladder, dir));
    let report_root = report_dir.map(canonical_or_nearest_ancestor).transpose()?;
    let resolve = |label: &str, path: &Path| -> Result<PathBuf, String> {
        let resolved = canonical_or_nearest_ancestor(path)?;
        // A future transaction may claim any of these names directly under the report root.
        if let Some(dir) = &report_root
            && let Ok(relative) = resolved.strip_prefix(dir)
            && let Some(name) = relative.iter().next().and_then(|part| part.to_str())
            && report::is_transaction_stage(&name.to_ascii_lowercase())
        {
            return Err(format!("{label} uses a reserved report staging path {}", path.display()));
        }
        Ok(resolved)
    };
    let mut paths = std::collections::BTreeMap::new();
    let mut register = |label: &'static str, path: &Path| -> Result<(), String> {
        let resolved = resolve(label, path)?;
        let (Some(parent), Some(name)) = (resolved.parent(), resolved.file_name()) else {
            return Err(format!("{label} requires a filename: {}", resolved.display()));
        };
        let key = (parent.to_path_buf(), name.to_ascii_lowercase());
        if let Some(other) = paths.insert(key, label) {
            return Err(format!("{label} and {other} resolve to the same path {}", path.display()));
        }
        Ok(())
    };
    if let Some(dir) = report_dir {
        for name in
            [report::REPORT_TAB, report::REPORT_JSON].into_iter().chain(report::REPORT_STAGING)
        {
            register(name, &dir.join(name))?;
        }
    }
    if let Some(path) = &ladder.baseline {
        register("--baseline", path)?;
    }
    let kpi = (opts.kpi_file.is_some() || (root.is_some() && opts.record_kpi))
        .then(|| kpi_destination(opts))
        .transpose()?;
    if let Some(path) = &kpi {
        register("--kpi-file", path)?;
    }
    // A directory needs every component, including the ones not yet created.
    for (flag, dir) in [
        ("--report-dir", report_dir),
        ("--baseline", ladder.baseline.as_deref().and_then(Path::parent)),
        ("--kpi-file", kpi.as_deref().and_then(Path::parent)),
        ("--work-dir", opts.work_dir.as_deref()),
        ("--work-dir", root),
    ] {
        let Some(dir) = dir.filter(|p| !p.as_os_str().is_empty()) else { continue };
        let resolved = resolve(flag, dir)?;
        for component in resolved.ancestors() {
            if let (Some(parent), Some(name)) = (component.parent(), component.file_name())
                && let Some(file) = paths.get(&(parent.to_path_buf(), name.to_ascii_lowercase()))
            {
                return Err(format!(
                    "{file} requires a file at {}, which {flag} needs as a directory",
                    component.display()
                ));
            }
        }
    }
    Ok(())
}

fn default_kpis(opts: &CommonOpts, rungs: &[RungResult]) -> Result<[KpiRow; 2], String> {
    let profile = |label: &str| {
        rungs
            .iter()
            .find(|r| r.label == label)
            .map(|r| &r.profile)
            .ok_or_else(|| format!("missing ladder rung {label}"))
    };
    let hello = profile("hello_world")?;
    let cold = kpi_row(opts, "perfladder_hello_world".to_owned(), hello, None, hello.wall_ms)?;
    let noop = profile("warm_noop")?;
    let mut breadth = kpi_row(opts, "perfladder_breadth_16".to_owned(), noop, None, 0.0)?;
    breadth.warm_vs_cold = "warm".to_owned();
    breadth.warm_ms = noop.wall_ms;
    breadth.inc_ms = profile("warm_1line_edit")?.wall_ms;
    Ok([cold, breadth])
}

fn ladder_command(rest: &[String]) -> Result<bool, String> {
    let (mut opts, ladder) = parse_ladder(rest)?;
    // Resolve the source before creating scratch or output directories.
    let checkout_root = (ladder.suite == SuiteKind::CrateCurriculum)
        .then(|| measure::PinnedCheckout::resolve_root(ladder.repo_root.as_deref()))
        .transpose()?;
    if let Some(repo) = &checkout_root {
        validate_crate_destinations(repo, &opts, &ladder)?;
    }
    // Opening the workspace creates its ancestors, including any conflicting file names.
    validate_ladder_paths(&opts, &ladder, None)?;
    let default_crate_kpi = checkout_root.is_some() && opts.record_kpi && opts.kpi_file.is_none();
    let keep_outputs = ladder.suite != SuiteKind::Default
        && (ladder.report_dir.is_none() || default_crate_kpi)
        && opts.work_dir.is_none();
    // Keep reports and the KPI ledger, but reclaim the potentially large isolated stores.
    let ws = if keep_outputs {
        let parent = if ladder.suite == SuiteKind::CrateCurriculum {
            env::temp_dir()
        } else {
            PathBuf::from(".blaze/perfladder")
        };
        WorkSpace::open(Some(&parent))?
    } else {
        WorkSpace::open(opts.work_dir.as_deref())?
    };
    if default_crate_kpi {
        let path = ws.path().join("kpis.tab");
        writeln!(io::stderr(), "perfladder KPI ledger at {}", path.display())
            .map_err(|e| format!("report KPI path: {e}"))?;
        opts.kpi_file = Some(path);
    }
    validate_ladder_paths(&opts, &ladder, Some(ws.path()))?;
    let baseline = report::Baseline::load(&ladder, opts.mode)?;
    let kpi_path = opts.record_kpi.then(|| kpi_destination(&opts)).transpose()?;
    let publish = |report: &report::Report, kpis: &[KpiRow]| -> Result<(), String> {
        let report_dir = report::report_dir(&ladder, ws.path());
        let kpi_dir =
            kpi_path.as_deref().and_then(Path::parent).filter(|p| !p.as_os_str().is_empty());
        for dir in [report_dir, kpi_dir].into_iter().flatten() {
            fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
        }
        // Resolve aliases again now that both output parents exist.
        validate_ladder_paths(&opts, &ladder, Some(ws.path()))?;
        if let Some(repo) = &checkout_root {
            validate_crate_destinations(repo, &opts, &ladder)?;
        }
        if let Some(dir) = report_dir {
            report.write_to(dir)?;
        }
        if let Some(path) = &kpi_path {
            record_kpis_to_file(path, kpis)?;
        }
        Ok(())
    };
    let blaze_bin = resolve_blaze_bin(opts.blaze.as_deref())?;
    let scratch = if keep_outputs { Some(WorkSpace::open(None)?) } else { None };
    let root = scratch.as_ref().unwrap_or(&ws).path();
    let checkout = checkout_root
        .as_deref()
        .map(|repo| measure::PinnedCheckout::open(repo, root))
        .transpose()?;
    let runner = Runner::new(root, opts.timeout_secs)?;
    let started = Instant::now();
    if ladder.suite != SuiteKind::Default {
        let driver = measure::Driver {
            checkout,
            runner: &runner,
            blaze_bin: &blaze_bin,
            opts: &opts,
            root,
            samples: ladder.samples,
        };
        let (rows, points) = report::curriculum_rows(&driver, &ladder)?;
        if let Some(repo) = driver.checkout {
            repo.finish()?;
        }
        let report = baseline.render(&ladder, &rows, &points, opts.mode, started.elapsed())?;
        let kpis =
            if opts.record_kpi { report::curriculum_kpis(&opts, &rows)? } else { Vec::new() };
        publish(&report, &kpis)?;
        return report.emit(opts.as_json);
    }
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
            &proj_dir,
            &store_dir,
            opts.mode,
            &[],
            opts.workers,
            "rung0-prime",
        )?);
        let noop_prof = runner.run_blaze(
            &blaze_bin,
            &proj_dir,
            &proj_dir,
            &store_dir,
            opts.mode,
            &[],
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
            &proj_dir,
            &store_dir,
            opts.mode,
            &[],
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
    for (stressor, n) in
        [(Stressor::Breadth, 128_usize), (Stressor::CfgBorrow, 64_usize), (Stressor::Dag, 8_usize)]
    {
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

    let elapsed = started.elapsed();
    let total_wall_ms = elapsed.as_secs_f64() * 1000.0;
    let emit_report = opts.as_json
        || ladder.report_dir.is_some()
        || ladder.baseline.is_some()
        || ladder.fail_wasted;
    let rows =
        rungs.iter().cloned().map(report::Row::from_default).collect::<Result<Vec<_>, _>>()?;
    let report = baseline.render(&ladder, &rows, &[], opts.mode, elapsed)?;
    let legacy_tab = if emit_report {
        None
    } else {
        for rung in &mut rungs {
            if rung.kind != "cold" && rung.profile.wasted_entries > 0 {
                let label = if rung.kind == "warm" { "warm_noop" } else { "edit_1fn" };
                let count = rung.profile.wasted_entries;
                rung.profile.alerts.push(report::waste_warning(label, count));
            }
        }
        let tab = format_ladder_tab(total_wall_ms, &rungs);
        report::validate_tab(&tab)?;
        Some(tab)
    };
    let kpis = opts.record_kpi.then(|| default_kpis(&opts, &rungs)).transpose()?;
    publish(&report, kpis.as_slice().as_flattened())?;
    if let Some(tab) = legacy_tab {
        output(tab.trim_end())?;
        return Ok(true);
    }
    report.emit(opts.as_json)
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

    let stressor = stressor
        .ok_or_else(|| "scale requires --stressor <breadth|cfg-borrow|dag|inc-store>".to_owned())?;
    let sizes = sizes.unwrap_or_else(|| stressor.default_sizes().to_vec());
    if sizes.iter().any(|&n| n <= 1) {
        return Err("scale requires all --sizes values to be >= 2".to_owned());
    }
    for &n in &sizes {
        stressor.validate_size(n)?;
    }
    let sample_count = sizes
        .len()
        .checked_mul(repeats)
        .filter(|&count| count <= MAX_QUADRATIC_SAMPLES)
        .ok_or_else(|| format!("scale supports at most {MAX_QUADRATIC_SAMPLES} samples"))?;
    let mut distinct_sizes = sizes.clone();
    distinct_sizes.sort_unstable();
    distinct_sizes.dedup();
    if distinct_sizes.len() < 3 {
        return Err("scale requires at least 3 distinct sizes >= 2 (e.g. --sizes 64,128,256,512)"
            .to_owned());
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

    if opts.record_kpi
        && let Some((last_n, last_prof)) = measurements.last()
    {
        let row = kpi_row(
            &opts,
            format!("scale_{}_{last_n}", stressor.as_str()),
            last_prof,
            Some(stressor),
            last_prof.wall_ms,
        )?;
        record_kpi(&opts, &row)?;
    }

    if opts.as_json {
        let samples_json = measurements
            .iter()
            .map(|(n, prof)| json::object([("n", json::of(n)), ("profile", prof.snapshot())]));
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
                let parsed: usize =
                    raw.parse().map_err(|err| format!("invalid --size {raw:?}: {err}"))?;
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

    let stressor = stressor.ok_or_else(|| {
        "amdahl requires --stressor <breadth|cfg-borrow|dag|inc-store>".to_owned()
    })?;
    let size = size.unwrap_or_else(|| stressor.default_single_size());
    stressor.validate_size(size)?;
    if !cores.windows(2).any(|pair| matches!(pair, [a, b] if a != b)) {
        return Err(
            "amdahl requires at least 2 distinct core counts (e.g. --cores 1,2,4,8)".to_owned()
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
        points.push(CorePoint { cores: prof.effective_cores, wall_ms: prof.wall_ms.max(0.001) });
        measurements.push((prof.effective_cores, prof));
    }

    // The fitter rejects grants that collapse all requests to a single count.
    let report = fit_amdahl(&points)?;

    if opts.record_kpi
        && let Some((_, max_prof)) = measurements.iter().max_by_key(|(c, _)| *c)
    {
        let mut row = kpi_row(
            &opts,
            format!("amdahl_{}_{size}", stressor.as_str()),
            max_prof,
            Some(stressor),
            max_prof.wall_ms,
        )?;
        row.parallelism = report.effective_parallelism;
        record_kpi(&opts, &row)?;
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
                let parsed: usize =
                    raw.parse().map_err(|err| format!("invalid --size {raw:?}: {err}"))?;
                if parsed == 0 {
                    return Err("--size must be >= 1".to_owned());
                }
                size = Some(parsed);
            }
            "--max-pairs" => {
                let raw = next_flag(&mut args, arg)?;
                max_pairs =
                    raw.parse().map_err(|err| format!("invalid --max-pairs {raw:?}: {err}"))?;
                if max_pairs == 0 || max_pairs > MAX_QUADRATIC_SAMPLES {
                    return Err(format!("--max-pairs must be in 1..={MAX_QUADRATIC_SAMPLES}"));
                }
            }
            "--min-pairs" => {
                let raw = next_flag(&mut args, arg)?;
                min_pairs =
                    raw.parse().map_err(|err| format!("invalid --min-pairs {raw:?}: {err}"))?;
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
        pairs.push(if a_prof.wall_ns > 0 && b_prof.wall_ns > 0 {
            AbPair::from_ns(idx, order_ab, a_prof.wall_ns, b_prof.wall_ns)
        } else {
            AbPair::from_ms(idx, order_ab, a_prof.wall_ms.max(0.001), b_prof.wall_ms.max(0.001))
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
            &opts,
            format!("ab_{}_{size}", stressor.as_str()),
            profile,
            Some(stressor),
            report.candidate.p50,
        )?;
        if report.baseline.bimodal_or_noisy || report.candidate.bimodal_or_noisy {
            row.thermal = "noisy".to_owned();
        }
        record_kpi(&opts, &row)?;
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
        output(
            format_ab_tab(stressor.as_str(), size, &base_label, &cand_label, &report).trim_end(),
        )?;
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
        for ws in Stressor::ALL
            .into_iter()
            .map(|stressor| generate_stressor(stressor, 16))
            .chain(std::iter::once(generate_hello_world()))
        {
            let mut has_cargo = false;
            for (path, body) in &ws.files {
                has_cargo |= path == "Cargo.toml";
                if Path::new(path).ends_with("Cargo.toml") {
                    all_valid &= blaze_script::toml::parse(body).is_ok();
                }
            }
            let has_anchor = ws.files.iter().any(|(p, body)| {
                p == &ws.edit_spec.rel_path
                    && body.lines().any(|line| line.starts_with(&ws.edit_spec.needle_prefix))
            });
            all_valid &= !ws.name.is_empty()
                && has_cargo
                && !ws.edit_spec.needle_prefix.is_empty()
                && has_anchor;
            checked += 1;
        }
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
                cases.push(SelftestCase {
                    name: "kpi_tab_append_roundtrip",
                    passed: false,
                    detail,
                });
                return cases;
            }
        };
        let row_lines: Vec<&str> = appended
            .lines()
            .filter(|l| l.trim_start().starts_with('[') && !l.trim_start().starts_with("[["))
            .collect();
        let last_cols = row_lines
            .last()
            .map_or(0, |l| l.trim().trim_matches(['[', ']']).split_whitespace().count());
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

    cases.extend(curriculum::fixture_cases());
    cases.extend(profile::curriculum_cases());
    cases.extend(report::cases());
    cases.push(ladder_options_case());
    cases
}

fn ladder_options_case() -> SelftestCase {
    let check = || -> Result<bool, String> {
        for suite in [SuiteKind::FnCurriculum, SuiteKind::CrateCurriculum] {
            let raw = format!(
                r#"{{"command":"ladder","suite":"{}","samples":4,"baseline":"old.json","fail_on_regression":true,"fail_wasted":true,"fail_superlinear":true}}"#,
                suite.name()
            );
            let args = json_arguments(&raw)?;
            let Some((command, rest)) = args.split_first() else { return Ok(false) };
            let (_, parsed) = parse_ladder(rest)?;
            if command != "ladder"
                || parsed.suite != suite
                || parsed.samples != 4
                || !parsed.samples_explicit
                || !parsed.fail_on_regression
                || !parsed.fail_wasted
                || !parsed.fail_superlinear
                || parsed.baseline.as_deref() != Some(Path::new("old.json"))
            {
                return Ok(false);
            }
        }
        let (_, defaults) = parse_ladder(&[])?;
        Ok(defaults.samples == 3
            && !defaults.samples_explicit
            && defaults.suite == SuiteKind::Default
            && parse_ladder(&["--suite", "default", "--samples", "3"].map(String::from)).is_err()
            && parse_ladder(&["--fail-superlinear".into()]).is_err()
            && SuiteKind::parse("other").is_err()
            && ["0", "8193"].iter().all(|&n| {
                parse_ladder(&["--suite", "fn-curriculum", "--samples", n].map(String::from))
                    .is_err()
            })
            && json_arguments(r#"{"command":"ladder","fail_wasted":"yes"}"#).is_err())
    };
    let result = check();
    SelftestCase {
        name: "ladder_cli_and_json",
        passed: result == Ok(true),
        detail: format!("{result:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CorePoint, SuiteKind, all_selftest_cases, fit_amdahl, parse_ladder, parse_profile_summary,
    };
    use std::path::Path;

    #[cfg(not(unix))]
    #[test]
    fn watchdog_rejects_unsupported_hosts_before_launch() {
        let paths = std::array::from_fn(|_| std::path::PathBuf::new());
        let result = super::run_with_stall_watchdog(
            Path::new("missing-program"),
            &[],
            Path::new("."),
            &[],
            &paths,
            "probe",
            std::time::Duration::from_secs(1),
        );
        assert_eq!(
            result.err().as_deref(),
            Some("perfladder watchdog requires a Unix host (macOS or Linux)")
        );
    }

    #[test]
    fn build_requires_telemetry_from_start_even_with_valid_profile() -> Result<(), &'static str> {
        let parse = |start| {
            super::profile::parse_profile_with_start("phases bodies 10000", start, 1, None, None, 8)
        };
        for start in ["", "  \n", "unrecognized", "phases bad"] {
            let summary = parse(start);
            super::BuildMode::Check.validate_telemetry("", &summary)?;
            assert!(
                super::BuildMode::Build.validate_telemetry(start, &summary).is_err(),
                "{start:?}"
            );
        }
        for start in ["phases bodies 10000", "meter accounted of the process's totals: user 0ms"] {
            super::BuildMode::Build.validate_telemetry(start, &parse(start))?;
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn successful_noop_cannot_supply_measurements() -> Result<(), String> {
        let work = super::WorkSpace::open(None)?;
        let root = work.path();
        let runner = super::Runner::new(root, 5)?;
        let apps = root.join("apps");
        for dir in [root, apps.as_path()] {
            std::fs::create_dir_all(dir.join(blaze_paths::checkout::STATE))
                .map_err(|e| e.to_string())?;
        }
        let profile = root.join(blaze_paths::checkout::PROFILE);
        let start = root.join(blaze_paths::checkout::START);
        for (mode, missing) in [
            (super::BuildMode::Check, profile.display().to_string()),
            (super::BuildMode::Build, format!("{} and {}", profile.display(), start.display())),
        ] {
            let log_name = mode.subcommand();
            for path in [blaze_paths::checkout::PROFILE, blaze_paths::checkout::START] {
                std::fs::write(root.join(path), "stale").map_err(|e| e.to_string())?;
                std::fs::write(apps.join(path), "unrelated").map_err(|e| e.to_string())?;
            }
            let result = runner.run_blaze(
                Path::new("true"),
                &apps,
                root,
                &root.join("home"),
                mode,
                &[],
                None,
                log_name,
            );
            assert_eq!(result.err(), Some(format!("{log_name}: missing or empty {missing}")));
            for path in [blaze_paths::checkout::PROFILE, blaze_paths::checkout::START] {
                assert!(!root.join(path).try_exists().map_err(|e| e.to_string())?);
                assert_eq!(
                    std::fs::read_to_string(apps.join(path)).map_err(|e| e.to_string())?,
                    "unrelated"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn linux_sample_requires_complete_proc_scan() -> Result<(), Box<dyn std::error::Error>> {
        use std::{fs, io::ErrorKind};

        let temp = blaze_script::TempDir::new("perfladder-proc-")?;
        let root = temp.path();
        let scan = || super::sample_linux_pgid_tree(root, 42);
        fs::create_dir(root.join("42"))?;
        fs::create_dir(root.join("43"))?;
        assert_eq!(scan().err().map(|e| e.kind()), Some(ErrorKind::NotFound));
        fs::write(root.join("42/stat"), "42 (build) R 10 42 6 7 8 9 10 11 12 13 24 35 0 0")?;
        assert_eq!(scan()?.pids, vec![42]);
        let worker = root.join("43/stat");
        fs::write(&worker, "truncated")?;
        assert_eq!(scan().err().map(|e| e.kind()), Some(ErrorKind::InvalidData));
        fs::remove_file(worker)?;
        fs::create_dir(root.join("4294967296"))?;
        assert_eq!(scan().err().map(|e| e.kind()), Some(ErrorKind::InvalidData));
        Ok(())
    }

    #[test]
    fn linux_stat_counts_waited_child_ticks_as_progress() -> std::io::Result<()> {
        use std::time::{Duration, Instant};

        let stat = "42 (build ) (worker)) R 10 42 6 7 8 9 10 11 12 13 24 35";
        let mut monitor = super::StallMonitor::default();
        let start = Instant::now();
        for (ms, cutime, cstime, expected) in
            [(0, 0, 0, 59), (500, 46, 0, 105), (1000, 46, 57, 162)]
        {
            let (group, total) = super::parse_proc_stat(&format!("{stat} {cutime} {cstime} 18"))?;
            assert_eq!((group, total), (42, expected));
            let cpu = super::GroupCpu { total, pids: vec![group], has_subsecond_resolution: true };
            let sample = super::GroupSample { cpu, sizes: [0; 4] };
            assert_eq!(
                monitor.observe(start + Duration::from_millis(ms), Ok(sample))?,
                Duration::ZERO
            );
        }
        assert!(super::parse_proc_stat(&format!("{stat} 46")).is_err());
        assert!(super::parse_proc_stat(&format!("{stat} 46 {}", u64::MAX)).is_err());
        assert!(super::parse_proc_stat("99 (lost) R 10 42").is_err());
        assert!(super::parse_proc_stat("99 (lost R 10 42 6 7 8 9 10 11 12 13 24 35").is_err());
        Ok(())
    }

    #[test]
    fn parse_ps_pgid_tree_sums_descendants() -> std::io::Result<()> {
        let ps = "  42  99  00:00.25\n  42  42  00:02\n  43  43  01:00\n  42  51  00:00:01\n";
        assert_eq!(
            super::parse_ps_pgid_tree(ps, 42)?,
            super::GroupCpu {
                total: 3_250_000_000,
                pids: vec![42, 51, 99],
                has_subsecond_resolution: false,
            }
        );
        assert!(super::parse_ps_pgid_tree(ps, 44).is_err());
        assert!(super::parse_ps_pgid_tree("42 42 00:00\n42 44 bad", 42).is_err());
        assert!(super::parse_ps_pgid_tree("42 44 00:00", 42).is_err());
        Ok(())
    }

    #[test]
    fn ps_cpu_uses_nanoseconds() -> std::io::Result<()> {
        for (input, cpu) in [
            ("00:01.25", 1_250_000_000),
            ("1:02:03", 3_723_000_000_000),
            ("2-00:00:01", 172_801_000_000_000),
        ] {
            assert_eq!(super::parse_ps_cputime(input)?, cpu);
        }
        for invalid in ["", "00:60", "00:01.xx", "18446744073709551615-00:00:01"] {
            assert!(super::parse_ps_cputime(invalid).is_err());
        }
        Ok(())
    }

    #[test]
    fn whole_second_cpu_samples_require_five_seconds_idle() -> std::io::Result<()> {
        use std::time::{Duration, Instant};
        let mut monitor = super::StallMonitor::default();
        let start = Instant::now();
        for (clock, fine) in [("00:00", false), ("00:00.00", true)] {
            let sample = || -> std::io::Result<super::GroupSample> {
                let cpu = super::parse_ps_pgid_tree(&format!("42 42 {clock}"), 42)?;
                Ok(super::GroupSample { cpu, sizes: [0; 4] })
            };
            assert_eq!(monitor.observe(start, sample())?, Duration::ZERO);
            for seconds in 1..=4 {
                let timeout = Duration::from_secs(seconds);
                let idle = monitor.observe(start + timeout, sample())?;
                assert_eq!(monitor.confirms_stall(idle, timeout), fine);
            }
            let before = monitor.observe(start + Duration::from_millis(4_999), sample())?;
            let idle = monitor.observe(start + Duration::from_secs(5), sample())?;
            for seconds in 1..=4 {
                assert_eq!(monitor.confirms_stall(before, Duration::from_secs(seconds)), fine);
                assert!(monitor.confirms_stall(idle, Duration::from_secs(seconds)));
            }
            assert!(monitor.confirms_stall(idle, Duration::from_secs(5)));
            assert!(!monitor.confirms_stall(idle, Duration::from_secs(6)));
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn queued_progress_or_error_revokes_stall() -> std::io::Result<()> {
        use std::time::{Duration, Instant};

        let start = Instant::now();
        let timeout = Duration::from_secs(5);
        let sample = |total| {
            Ok(super::GroupSample {
                cpu: super::GroupCpu { total, pids: vec![42], has_subsecond_resolution: true },
                sizes: [0; 4],
            })
        };
        let failure = Err(std::io::Error::other("ps failed"));
        for (last, expected) in
            [(sample(0), Some(Duration::from_secs(6))), (sample(1), None), (failure, None)]
        {
            let mut monitor = super::StallMonitor::default();
            let (tx, rx) = std::sync::mpsc::channel();
            for (seconds, value) in [(0, sample(0)), (5, sample(0)), (6, last)] {
                tx.send((start + Duration::from_secs(seconds), value))
                    .map_err(std::io::Error::other)?;
            }
            assert_eq!(monitor.drain(&rx, timeout, "probe")?, expected);
            assert!(matches!(rx.try_recv(), Err(std::sync::mpsc::TryRecvError::Empty)));
        }
        Ok(())
    }

    #[test]
    fn stall_requires_uninterrupted_inactivity() -> std::io::Result<()> {
        use std::time::{Duration, Instant};
        let mut monitor = super::StallMonitor::default();
        let start = Instant::now();
        let at = |second| start + Duration::from_secs(second);
        let sample = |total, pids, sizes| {
            Ok(super::GroupSample {
                cpu: super::GroupCpu { total, pids, has_subsecond_resolution: true },
                sizes,
            })
        };
        let sizes = [0, 0, 1, 0];
        assert_eq!(monitor.observe(at(1), sample(0, vec![1], [0; 4]))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(2), sample(1, vec![1], [0; 4]))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(3), sample(1, vec![1], sizes))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(4), sample(1, vec![1, 2], sizes))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(5), sample(1, vec![1, 3], sizes))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(6), sample(1, vec![1], sizes))?, Duration::ZERO);
        assert!(monitor.observe(at(7), Err(std::io::Error::other("ps failed"))).is_err());
        assert_eq!(monitor.observe(at(100), sample(1, vec![1], sizes))?, Duration::ZERO);
        assert_eq!(monitor.observe(at(102), sample(1, vec![1], sizes))?, Duration::from_secs(2));
        Ok(())
    }

    #[test]
    fn json_arguments_enforce_flag_types() -> Result<(), String> {
        for (key, list) in
            [("samples", "[3]"), ("suite", r#"["fn-curriculum"]"#), ("json", "[true]")]
        {
            let raw = format!(r#"{{"command":"ladder","{key}":{list}}}"#);
            assert_eq!(
                super::json_arguments(&raw),
                Err(format!("JSON field `{key}` does not accept an array"))
            );
        }
        for field in [
            r#""suite":3"#,
            r#""samples":"3""#,
            r#""seed":-1"#,
            r#""workers":1.5"#,
            r#""mode":null"#,
        ] {
            assert!(super::json_arguments(&format!(r#"{{"command":"ladder",{field}}}"#)).is_err());
        }
        for key in ["sizes", "cores"] {
            let raw = format!(r#"{{"command":"scale","{key}":[1,2]}}"#);
            assert_eq!(
                super::json_arguments(&raw)?,
                ["scale".to_owned(), format!("--{key}"), "1,2".to_owned()]
            );
        }
        Ok(())
    }

    #[test]
    fn default_kpis_keep_workloads_separate() -> Result<(), String> {
        let rungs = [("hello_world", 9.0), ("warm_noop", 2.0), ("warm_1line_edit", 4.0)].map(
            |(label, wall_ms)| super::RungResult {
                rung: String::new(),
                label: label.to_owned(),
                kind: String::new(),
                profile: super::ProfileSummary { wall_ms, ..Default::default() },
            },
        );
        let [hello, breadth] = super::default_kpis(&super::CommonOpts::default(), &rungs)?;
        assert_eq!(hello.crate_name, "perfladder_hello_world");
        assert_eq!((hello.cold_ms, hello.warm_ms, hello.inc_ms), (9.0, 0.0, 0.0));
        assert_eq!(breadth.crate_name, "perfladder_breadth_16");
        assert_eq!(breadth.warm_vs_cold, "warm");
        assert_eq!((breadth.cold_ms, breadth.warm_ms, breadth.inc_ms), (0.0, 2.0, 4.0));
        Ok(())
    }

    #[test]
    fn reject_work_under_report_file_before_workspace_creation() -> Result<(), String> {
        let temp = blaze_script::TempDir::new("perfladder-work-").map_err(|e| e.to_string())?;
        let report = temp.path().join("outside/r");
        let file = report.join(super::report::REPORT_TAB);
        let result = super::ladder_command(&[
            "--report-dir".to_owned(),
            report.display().to_string(),
            "--work-dir".to_owned(),
            file.join("sub").display().to_string(),
        ]);
        assert!(
            matches!(result, Err(e) if e.contains("--work-dir") && e.contains(super::report::REPORT_TAB))
        );
        assert!(!file.try_exists().map_err(|e| e.to_string())?);
        Ok(())
    }

    #[test]
    fn reject_ladder_files_needed_as_directories_before_sampling() -> Result<(), String> {
        let temp =
            blaze_script::TempDir::new("perfladder-ancestors-").map_err(|e| e.to_string())?;
        let root = temp.path();
        for (file, dir, flag) in [
            ("X", "X", "--report-dir"),
            ("dir", "dir/sub", "--report-dir"),
            ("work", "work/sub", "--work-dir"),
        ] {
            let (opts, ladder) = parse_ladder(&[
                "--kpi-file".to_owned(),
                root.join(file).display().to_string(),
                flag.to_owned(),
                root.join(dir).display().to_string(),
            ])?;
            assert!(matches!(super::validate_ladder_paths(&opts, &ladder, Some(root)),
                Err(e) if e.contains("--kpi-file") && e.contains(flag)));
        }
        let (opts, ladder) = parse_ladder(&[
            "--report-dir".to_owned(),
            root.display().to_string(),
            "--kpi-file".to_owned(),
            root.join("perfladder-report.tab/sub/kpis.tab").display().to_string(),
        ])?;
        assert!(matches!(super::validate_ladder_paths(&opts, &ladder, Some(root)),
            Err(e) if e.contains("--kpi-file") && e.contains("perfladder-report.tab")));
        Ok(())
    }

    #[test]
    fn reject_colliding_ladder_paths_before_sampling() -> Result<(), String> {
        let temp =
            blaze_script::TempDir::new("perfladder-collisions-").map_err(|e| e.to_string())?;
        let root = temp.path().canonicalize().map_err(|e| e.to_string())?;
        let (opts, ladder) = parse_ladder(&[
            "--report-dir".to_owned(),
            root.join("Reports").display().to_string(),
            "--kpi-file".to_owned(),
            root.join("reports/perfladder-report.json").display().to_string(),
        ])?;
        assert!(matches!(super::validate_ladder_paths(&opts, &ladder, Some(&root)),
            Err(e) if e.contains("--kpi-file") && e.contains("perfladder-report.json")));
        let check = |dir: &Path| -> Result<(), String> {
            let mut ladder =
                super::LadderOpts { report_dir: Some(root.join("reports")), ..Default::default() };
            let mut opts = super::CommonOpts::default();
            for name in [
                "perfladder-report.tab",
                "perfladder-report.json",
                "PERFLADDER-REPORT.JSON",
                "Perfladder-Report.Tab",
                ".perfladder-report.txn",
                ".perfladder-report.json.new",
                ".perfladder-report.123-4.tab.new",
                ".PERFLADDER-REPORT.123-4.JSON.NEW",
                ".perfladder-report.123-4.tab.old",
                ".perfladder-report.123-4.tab.new/sub/kpis.tab",
            ] {
                let path = dir.join("reports").join(name);
                let expected = path.display().to_string();
                ladder.baseline = Some(path.clone());
                assert!(
                    matches!(super::validate_ladder_paths(&opts, &ladder, Some(&root)), Err(e) if e.contains("--baseline") && e.contains(expected.as_str()))
                );
                ladder.baseline = None;
                opts.record_kpi = true;
                opts.kpi_file = Some(path);
                assert!(
                    matches!(super::validate_ladder_paths(&opts, &ladder, Some(&root)), Err(e) if e.contains("--kpi-file") && e.contains(expected.as_str()))
                );
                opts.record_kpi = false;
            }
            ladder.baseline = Some(root.join("old.json"));
            opts.record_kpi = true;
            opts.kpi_file = Some(dir.join("old.json"));
            assert!(
                matches!(super::validate_ladder_paths(&opts, &ladder, Some(&root)), Err(e) if e.contains("--baseline") && e.contains("--kpi-file"))
            );
            opts.kpi_file = Some(dir.join("ledger.tab"));
            opts.work_dir = Some(dir.join("reports/.perfladder-report.123-4.tab.old/sub"));
            assert!(matches!(super::validate_ladder_paths(&opts, &ladder, Some(&root)),
                Err(e) if e.contains("--work-dir") && e.contains("123-4.tab.old")));
            opts.work_dir = Some(dir.join("elsewhere/.perfladder-report.123-4.tab.old/sub"));
            super::validate_ladder_paths(&opts, &ladder, Some(&root))
        };
        check(&root)?;
        #[cfg(unix)]
        {
            let alias = root.join("alias");
            std::os::unix::fs::symlink(&root, &alias).map_err(|e| e.to_string())?;
            check(&alias)?;
        }
        Ok(())
    }

    #[test]
    fn crate_destinations_are_checked_before_creation() -> Result<(), String> {
        let temp = blaze_script::TempDir::new("perfladder-paths-").map_err(|e| e.to_string())?;
        let root = temp.path().join("checkout");
        std::fs::create_dir(&root).map_err(|e| e.to_string())?;
        let root = root.canonicalize().map_err(|e| e.to_string())?;
        let check = |base: &Path| -> Result<(), String> {
            let destination = base.join("missing/output");
            for flag in ["--work-dir", "--report-dir", "--kpi-file"] {
                let (common, ladder) = parse_ladder(
                    &["--suite", "crate-curriculum", flag, &destination.to_string_lossy()]
                        .map(String::from),
                )?;
                assert!(matches!(super::validate_crate_destinations(&root, &common, &ladder),
                    Err(message) if message.contains(flag) && message.contains("outside checkout")));
                assert!(!root.join("missing").try_exists().map_err(|e| e.to_string())?);
            }
            Ok(())
        };
        check(&root)?;
        #[cfg(unix)]
        {
            let alias = temp.path().join("alias");
            std::os::unix::fs::symlink(&root, &alias).map_err(|e| e.to_string())?;
            check(&alias)?;
            let dangling = temp.path().join("dangling");
            std::os::unix::fs::symlink(root.join("missing"), &dangling)
                .map_err(|e| e.to_string())?;
            assert!(super::canonical_or_nearest_ancestor(&dangling.join("file")).is_err());
        }
        // Joining onto a Windows verbatim root normalizes parent components immediately.
        #[cfg(not(windows))]
        assert!(
            super::canonical_or_nearest_ancestor(&root.join("missing/../../external")).is_err()
        );
        #[cfg(windows)]
        assert_eq!(
            super::canonical_or_nearest_ancestor(&root.join("missing/../../external"))?,
            root.with_file_name("external")
        );
        let external = temp.path().join("external/missing");
        assert!(!super::canonical_or_nearest_ancestor(&external)?.starts_with(&root));
        Ok(())
    }

    #[test]
    fn amdahl_rejects_distinct_requests_with_identical_grants() {
        let points = [(4, 100.0), (8, 90.0)].map(|(requested, wall_ms)| {
            let profile = parse_profile_summary(
                &format!("workers={requested} granted_workers=2"),
                wall_ms,
                120.0,
                0,
                requested,
            );
            assert_eq!(profile.effective_cores, 2);
            CorePoint { cores: profile.effective_cores, wall_ms: profile.wall_ms }
        });
        assert!(
            matches!(fit_amdahl(&points), Err(message) if message.contains("distinct core counts"))
        );
    }

    #[test]
    fn ladder_cli_paths_and_sample_limits() -> Result<(), String> {
        for suite in [SuiteKind::FnCurriculum, SuiteKind::CrateCurriculum] {
            let args = [
                "--suite",
                suite.name(),
                "--repo-root",
                "checkout",
                "--report-dir",
                "reports",
                "--samples",
                "8192",
                "--json",
                "--fail-wasted",
            ]
            .map(String::from);
            let (common, parsed) = parse_ladder(&args)?;
            assert_eq!(parsed.suite, suite);
            assert_eq!(parsed.samples, 8192);
            assert_eq!(parsed.repo_root.as_deref(), Some(Path::new("checkout")));
            assert_eq!(parsed.report_dir.as_deref(), Some(Path::new("reports")));
            assert!(common.as_json && parsed.fail_wasted);
            assert!(!common.timeout_explicit);
            assert_eq!(
                common.timeout_secs,
                if suite == SuiteKind::CrateCurriculum { 600 } else { 60 }
            );
        }
        let (common, parsed) = parse_ladder(
            &["--timeout", "60", "--suite", "crate-curriculum", "--report-dir", "./--foo"]
                .map(String::from),
        )?;
        assert!(common.timeout_explicit);
        assert_eq!(common.timeout_secs, 60);
        assert_eq!(parsed.report_dir.as_deref(), Some(Path::new("./--foo")));
        assert!(matches!(parse_ladder(&["--report-dir", "--fail-wasted"].map(String::from)),
            Err(message) if message.contains("--report-dir requires a value") && message.contains("--fail-wasted")));
        assert!(parse_ladder(&["--fail-on-regression".into()]).is_err());
        Ok(())
    }

    #[test]
    fn selftest_controls_all_pass() {
        for case in all_selftest_cases() {
            assert!(case.passed, "selftest failed: {} -> {}", case.name, case.detail);
        }
    }
}
