//! corpus: pure-Blaze `tmpfs`-isolated crates.io corpus runner with resumable JSONL checkpointing,
//! bounded `tmpfs` budget enforcement, and Pareto failure-cluster reporting.
//!
//! Runs strictly under a `/tmp/...` (or `/dev/shm/...`) `tmpfs` root so zero downloaded crates,
//! unpacked sources, `BLAZE_HOME` records, or temp logs ever touch `vda` / `/home/`.
//!
//!     blaze run -q -p scripts --bin corpus -- '{"source": "harness", "blaze": "/tmp/inst/bin/blaze"}'
//!     blaze run -q -p scripts --bin corpus -- --source top --limit 100 --jobs 8 --timeout-secs 60
//!     blaze run -q -p scripts --bin corpus -- --source local-cache --limit 50 --kind check
//!     blaze run -q -p scripts --bin corpus -- selftest

// `#[expect(blaze::..)]` names a blaze lint; inert under rustc.
#![feature(register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

const DOC: &str = r#"corpus: pure-Blaze tmpfs crates.io corpus runner with Pareto failure clustering.

    corpus '<json>'
    corpus --source harness|top|local-cache|list [options]
    corpus selftest

Typed JSON fields (rule 42, unknown fields refused) / equivalent CLI flags:

    source          "harness" | "top" | "local-cache" | "list" (default "harness", or "list" if list set)
    limit           optional max crate count (default 100 for "top"/"local-cache", all for "harness"/"list")
    list            optional path to crate list file (JSON or `<name> <version>` lines; overrides `<root>/top-N.txt` cache)
    harness_path    path to harness corpus.json (default "harness/corpus.json"; CLI: --harness)
    local_cache     read-only cargo cache dir (default "/home/ix/.cargo/registry/cache"; CLI: --local-cache)
    kind            "check" | "test" (default "check"; CLI: --kind; "check" checks lib/bin bodies without #[cfg(test)]/dev-deps)
    mode            "auto" | "wrapper" | "unpack" (default "auto"; CLI: --mode)
    blaze           path to blaze binary (default "blaze"; CLI: --blaze)
    root            tmpfs root strictly under /tmp/ or /dev/shm/ (default "/tmp/blaze-corpus-run"; CLI: --root)
    jobs            concurrent crate workers 1..=64 (default 8; CLI: --jobs)
    blaze_workers   --workers per blaze subprocess 1..=64 (default 2; CLI: --blaze-workers)
    store_shards    number of sharded BLAZE_HOME stores 1..=64 (default 1; CLI: --store-shards)
    timeout_secs    hard per-crate timeout in seconds 1..=3600 (default 60; CLI: --timeout-secs)
    max_tmpfs_gib   tmpfs budget ceiling in GiB 1..=120 before gc/halt (default 32; CLI: --max-tmpfs-gib)
    checkpoint      resumable JSONL checkpoint path (default "<root>/checkpoint.jsonl"; CLI: --checkpoint)
    report          optional Markdown Pareto report output path (CLI: --report)
    offline         pass --offline to blaze (default false; CLI: --offline)
    warm_toolchain  run `blaze warm-toolchain` once before fanning out (default true; CLI: --no-warm)
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fmt::Write as _,
    fs::OpenOptions,
    io::Write as _,
    path::{Component, Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use blaze_script::{
    Map, Put, TempDir, Value,
    child::{self, Ended},
    exit, expect, fail,
    input::{self, Fields, Input, InputError},
    json, read_text_lossy, run_within, utc_now,
};

const SCRIPT: &str = "corpus";
const USER_AGENT: &str = "blaze-corpus/0.1 (https://github.com/indexable-inc/blaze)";
const CRATES_IO_PAGE_SIZE: usize = 100;
const CRATES_IO_RATE_LIMIT: Duration = Duration::from_millis(1100);
const CRATES_IO_MAX_RETRIES: usize = 5;
const CRATES_IO_429_BASE_BACKOFF_SECS: u64 = 2;
const CRATES_IO_5XX_BASE_BACKOFF_SECS: u64 = 1;
const CRATES_IO_MAX_BACKOFF_SECS: u64 = 30;
const CURL_TIMEOUT: Duration = Duration::from_secs(30);
const TAR_TIMEOUT: Duration = Duration::from_secs(30);
const VERSION_TIMEOUT: Duration = Duration::from_secs(10);
const WARM_TIMEOUT: Duration = Duration::from_secs(300);
const GC_TIMEOUT: Duration = Duration::from_secs(60);

const DEFAULT_JOBS: usize = 8;
const MAX_JOBS: usize = 64;
const DEFAULT_BLAZE_WORKERS: usize = 2;
const MAX_BLAZE_WORKERS: usize = 64;
const DEFAULT_STORE_SHARDS: usize = 1;
const MAX_STORE_SHARDS: usize = MAX_JOBS;
const DEFAULT_TIMEOUT_SECS: u64 = 60;
const MAX_TIMEOUT_SECS: u64 = 3600;
const DEFAULT_MAX_TMPFS_GIB: u64 = 32;
const MAX_TMPFS_GIB: u64 = 120;
const DEFAULT_TOP_LIMIT: usize = 100;
const GIB_BYTES: u64 = 1024 * 1024 * 1024;
const MIB_BYTES: u64 = 1024 * 1024;
const TMPFS_CHECK_INTERVAL_CRATES: usize = 4;
const PROGRESS_SUMMARY_INTERVAL: usize = 25;
const REMOVE_RETRY_ATTEMPTS: usize = 5;
const REMOVE_RETRY_BACKOFF: Duration = Duration::from_millis(50);
const MAX_COPY_DEPTH: usize = 64;
const MAX_FIRST_ERROR_CHARS: usize = 240;
const MAX_SIGNATURE_CHARS: usize = 140;

const DEFAULT_HARNESS_PATH: &str = "harness/corpus.json";
const DEFAULT_LOCAL_CACHE: &str = "/home/ix/.cargo/registry/cache";

#[expect(
    blaze::tmp_path,
    reason = "corpus explicitly isolates all downloads, unpacked crates, and BLAZE_HOME strictly under /tmp tmpfs (zero vda/S3 churn)"
)]
const DEFAULT_ROOT: &str = "/tmp/blaze-corpus-run";

#[expect(
    blaze::tmp_path,
    reason = "corpus enforces that all scratch roots live strictly under /tmp or /dev/shm tmpfs mounts"
)]
const ALLOWED_TMPFS_PREFIXES: [&str; 2] = ["/tmp", "/dev/shm"];

/// Where the crate list comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Source {
    Harness,
    Top,
    LocalCache,
    List,
}

impl Source {
    fn as_str(self) -> &'static str {
        match self {
            Source::Harness => "harness",
            Source::Top => "top",
            Source::LocalCache => "local-cache",
            Source::List => "list",
        }
    }

    fn parse(s: &str) -> Option<Source> {
        match s {
            "harness" => Some(Source::Harness),
            "top" => Some(Source::Top),
            "local-cache" => Some(Source::LocalCache),
            "list" => Some(Source::List),
            _ => None,
        }
    }
}

/// Which `blaze` subcommand to execute per crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Check,
    Test,
}

impl Kind {
    fn as_str(self) -> &'static str {
        match self {
            Kind::Check => "check",
            Kind::Test => "test",
        }
    }

    fn parse(s: &str) -> Option<Kind> {
        match s {
            "check" => Some(Kind::Check),
            "test" => Some(Kind::Test),
            _ => None,
        }
    }
}

/// How each crate workspace is prepared under `<root>/work/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Auto,
    Wrapper,
    Unpack,
}

impl Mode {
    fn as_str(self) -> &'static str {
        match self {
            Mode::Auto => "auto",
            Mode::Wrapper => "wrapper",
            Mode::Unpack => "unpack",
        }
    }

    fn parse(s: &str) -> Option<Mode> {
        match s {
            "auto" => Some(Mode::Auto),
            "wrapper" => Some(Mode::Wrapper),
            "unpack" => Some(Mode::Unpack),
            _ => None,
        }
    }
}

/// Classified outcome for one crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Status {
    Ok,
    CompileErr,
    CrashSignal,
    Timeout,
    FetchErr,
    SkippedPlatform,
}

impl Status {
    fn as_str(self) -> &'static str {
        match self {
            Status::Ok => "ok",
            Status::CompileErr => "compile_err",
            Status::CrashSignal => "crash_signal",
            Status::Timeout => "timeout",
            Status::FetchErr => "fetch_err",
            Status::SkippedPlatform => "skipped_platform",
        }
    }

    fn parse(s: &str) -> Option<Status> {
        match s {
            "ok" => Some(Status::Ok),
            "compile_err" => Some(Status::CompileErr),
            "crash_signal" => Some(Status::CrashSignal),
            "timeout" => Some(Status::Timeout),
            "fetch_err" => Some(Status::FetchErr),
            "skipped_platform" => Some(Status::SkippedPlatform),
            _ => None,
        }
    }

    fn is_failure(self) -> bool {
        !matches!(self, Status::Ok | Status::SkippedPlatform)
    }
}

/// Canonical typed configuration shared by both the JSON ADT front end and thin CLI flag adapter.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Args {
    source: Source,
    limit: Option<usize>,
    list: Option<PathBuf>,
    harness_path: PathBuf,
    local_cache: PathBuf,
    kind: Kind,
    mode: Mode,
    blaze: String,
    root: PathBuf,
    jobs: usize,
    blaze_workers: usize,
    store_shards: usize,
    timeout_secs: u64,
    max_tmpfs_gib: u64,
    checkpoint: Option<PathBuf>,
    report: Option<PathBuf>,
    offline: bool,
    warm_toolchain: bool,
}

impl Default for Args {
    fn default() -> Args {
        Args {
            source: Source::Harness,
            limit: None,
            list: None,
            harness_path: PathBuf::from(DEFAULT_HARNESS_PATH),
            local_cache: PathBuf::from(DEFAULT_LOCAL_CACHE),
            kind: Kind::Check,
            mode: Mode::Auto,
            blaze: "blaze".to_owned(),
            root: PathBuf::from(DEFAULT_ROOT),
            jobs: DEFAULT_JOBS,
            blaze_workers: DEFAULT_BLAZE_WORKERS,
            store_shards: DEFAULT_STORE_SHARDS,
            timeout_secs: DEFAULT_TIMEOUT_SECS,
            max_tmpfs_gib: DEFAULT_MAX_TMPFS_GIB,
            checkpoint: None,
            report: None,
            offline: false,
            warm_toolchain: true,
        }
    }
}

impl Args {
    fn effective_limit(&self) -> Option<usize> {
        match (self.limit, self.source) {
            (Some(n), _) => Some(n),
            (None, Source::Top | Source::LocalCache) => Some(DEFAULT_TOP_LIMIT),
            (None, Source::Harness | Source::List) => None,
        }
    }

    fn checkpoint_path(&self, validated_root: &Path) -> PathBuf {
        self.checkpoint
            .clone()
            .unwrap_or_else(|| validated_root.join("checkpoint.jsonl"))
    }
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "source",
        "limit",
        "list",
        "harness_path",
        "local_cache",
        "kind",
        "mode",
        "blaze",
        "root",
        "jobs",
        "blaze_workers",
        "store_shards",
        "timeout_secs",
        "max_tmpfs_gib",
        "checkpoint",
        "report",
        "offline",
        "warm_toolchain",
    ];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let list_raw = f.str_or_null("list")?;
        let default_source = if list_raw.is_some() { "list" } else { "harness" };
        let source_raw = f.one_of(
            "source",
            &["harness", "top", "local-cache", "list"],
            Some(default_source),
        )?;
        let source = Source::parse(&source_raw)
            .ok_or_else(|| InputError(format!("{} is invalid: {source_raw}", f.at("source"))))?;

        let limit = match f.get("limit") {
            None | Some(Value::Null) => None,
            Some(_) => {
                let raw = f.int("limit", None)?;
                if raw <= 0 {
                    return Err(InputError(format!(
                        "{} must be >= 1, not {raw}",
                        f.at("limit")
                    )));
                }
                let n = usize::try_from(raw)
                    .map_err(|_| InputError(format!("{} out of range: {raw}", f.at("limit"))))?;
                Some(n)
            }
        };

        let list = list_raw
            .map(|s| {
                if s.trim().is_empty() {
                    Err(InputError(format!("{} must not be empty", f.at("list"))))
                } else {
                    Ok(PathBuf::from(s))
                }
            })
            .transpose()?;
        if source == Source::List && list.is_none() {
            return Err(InputError(
                "field list is required when source is \"list\"".to_owned(),
            ));
        }

        let harness_path = PathBuf::from(f.str("harness_path", Some(DEFAULT_HARNESS_PATH))?);
        let local_cache = PathBuf::from(f.str("local_cache", Some(DEFAULT_LOCAL_CACHE))?);
        let kind_raw = f.one_of("kind", &["check", "test"], Some("check"))?;
        let kind = Kind::parse(&kind_raw)
            .ok_or_else(|| InputError(format!("{} is invalid: {kind_raw}", f.at("kind"))))?;
        let mode_raw = f.one_of("mode", &["auto", "wrapper", "unpack"], Some("auto"))?;
        let mode = Mode::parse(&mode_raw)
            .ok_or_else(|| InputError(format!("{} is invalid: {mode_raw}", f.at("mode"))))?;
        let blaze = f.str("blaze", Some("blaze"))?;
        if blaze.trim().is_empty() {
            return Err(InputError(format!("{} must not be empty", f.at("blaze"))));
        }
        let root_str = f.str("root", Some(DEFAULT_ROOT))?;
        let root = validate_tmpfs_root(Path::new(&root_str)).map_err(InputError)?;

        let jobs = parse_bounded_usize(f, "jobs", DEFAULT_JOBS, 1, MAX_JOBS)?;
        let blaze_workers =
            parse_bounded_usize(f, "blaze_workers", DEFAULT_BLAZE_WORKERS, 1, MAX_BLAZE_WORKERS)?;
        let store_shards =
            parse_bounded_usize(f, "store_shards", DEFAULT_STORE_SHARDS, 1, MAX_STORE_SHARDS)?;
        let timeout_secs =
            parse_bounded_u64(f, "timeout_secs", DEFAULT_TIMEOUT_SECS, 1, MAX_TIMEOUT_SECS)?;
        let max_tmpfs_gib =
            parse_bounded_u64(f, "max_tmpfs_gib", DEFAULT_MAX_TMPFS_GIB, 1, MAX_TMPFS_GIB)?;

        let checkpoint = f
            .str_or_null("checkpoint")?
            .map(|s| {
                if s.trim().is_empty() {
                    Err(InputError(format!("{} must not be empty", f.at("checkpoint"))))
                } else {
                    Ok(PathBuf::from(s))
                }
            })
            .transpose()?;
        let report = f
            .str_or_null("report")?
            .map(|s| {
                if s.trim().is_empty() {
                    Err(InputError(format!("{} must not be empty", f.at("report"))))
                } else {
                    Ok(PathBuf::from(s))
                }
            })
            .transpose()?;
        let offline = f.bool("offline", Some(false))?;
        let warm_toolchain = f.bool("warm_toolchain", Some(true))?;

        Ok(Args {
            source,
            limit,
            list,
            harness_path,
            local_cache,
            kind,
            mode,
            blaze,
            root,
            jobs,
            blaze_workers,
            store_shards,
            timeout_secs,
            max_tmpfs_gib,
            checkpoint,
            report,
            offline,
            warm_toolchain,
        })
    }
}

fn parse_bounded_usize(
    f: &Fields<'_>,
    name: &str,
    default: usize,
    min: usize,
    max: usize,
) -> Result<usize, InputError> {
    let default_i64 = i64::try_from(default).unwrap_or(1);
    let raw = f.int(name, Some(default_i64))?;
    let val = usize::try_from(raw)
        .map_err(|_| InputError(format!("{} must be in {min}..={max}, not {raw}", f.at(name))))?;
    if !(min..=max).contains(&val) {
        return Err(InputError(format!(
            "{} must be in {min}..={max}, not {val}",
            f.at(name)
        )));
    }
    Ok(val)
}

fn parse_bounded_u64(
    f: &Fields<'_>,
    name: &str,
    default: u64,
    min: u64,
    max: u64,
) -> Result<u64, InputError> {
    let default_i64 = i64::try_from(default).unwrap_or(1);
    let raw = f.int(name, Some(default_i64))?;
    let val = u64::try_from(raw)
        .map_err(|_| InputError(format!("{} must be in {min}..={max}, not {raw}", f.at(name))))?;
    if !(min..=max).contains(&val) {
        return Err(InputError(format!(
            "{} must be in {min}..={max}, not {val}",
            f.at(name)
        )));
    }
    Ok(val)
}

/// Thin CLI flag adapter decoding directly into the canonical [`Args`] struct.
fn parse_cli_flags(argv: &[String]) -> Result<Args, String> {
    let mut args = Args::default();
    let mut source_set = false;
    let mut i = 0usize;
    while i < argv.len() {
        let flag = argv[i].as_str();
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            argv.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {name}"))
        };
        match flag {
            "--source" => {
                let v = next_val(&mut i, "--source")?;
                args.source = Source::parse(&v).ok_or_else(|| {
                    format!("--source must be harness|top|local-cache|list, not {v:?}")
                })?;
                source_set = true;
            }
            "--limit" => {
                let v = next_val(&mut i, "--limit")?;
                let n: usize = v
                    .parse()
                    .map_err(|_| format!("--limit must be a positive integer, not {v:?}"))?;
                if n == 0 {
                    return Err("--limit must be >= 1".to_owned());
                }
                args.limit = Some(n);
            }
            "--list" => {
                let v = next_val(&mut i, "--list")?;
                if v.trim().is_empty() {
                    return Err("--list must not be empty".to_owned());
                }
                args.list = Some(PathBuf::from(v));
                if !source_set {
                    args.source = Source::List;
                }
            }
            "--harness" => {
                args.harness_path = PathBuf::from(next_val(&mut i, "--harness")?);
            }
            "--local-cache" => {
                args.local_cache = PathBuf::from(next_val(&mut i, "--local-cache")?);
            }
            "--kind" => {
                let v = next_val(&mut i, "--kind")?;
                args.kind = Kind::parse(&v)
                    .ok_or_else(|| format!("--kind must be check|test, not {v:?}"))?;
            }
            "--mode" => {
                let v = next_val(&mut i, "--mode")?;
                args.mode = Mode::parse(&v)
                    .ok_or_else(|| format!("--mode must be auto|wrapper|unpack, not {v:?}"))?;
            }
            "--blaze" => {
                let v = next_val(&mut i, "--blaze")?;
                if v.trim().is_empty() {
                    return Err("--blaze must not be empty".to_owned());
                }
                args.blaze = v;
            }
            "--root" => {
                let v = next_val(&mut i, "--root")?;
                args.root = validate_tmpfs_root(Path::new(&v))?;
            }
            "--jobs" => {
                let v = next_val(&mut i, "--jobs")?;
                let n: usize = v
                    .parse()
                    .map_err(|_| format!("--jobs must be an integer in 1..={MAX_JOBS}, not {v:?}"))?;
                if !(1..=MAX_JOBS).contains(&n) {
                    return Err(format!("--jobs must be in 1..={MAX_JOBS}, not {n}"));
                }
                args.jobs = n;
            }
            "--blaze-workers" => {
                let v = next_val(&mut i, "--blaze-workers")?;
                let n: usize = v.parse().map_err(|_| {
                    format!(
                        "--blaze-workers must be an integer in 1..={MAX_BLAZE_WORKERS}, not {v:?}"
                    )
                })?;
                if !(1..=MAX_BLAZE_WORKERS).contains(&n) {
                    return Err(format!(
                        "--blaze-workers must be in 1..={MAX_BLAZE_WORKERS}, not {n}"
                    ));
                }
                args.blaze_workers = n;
            }
            "--store-shards" => {
                let v = next_val(&mut i, "--store-shards")?;
                let n: usize = v.parse().map_err(|_| {
                    format!(
                        "--store-shards must be an integer in 1..={MAX_STORE_SHARDS}, not {v:?}"
                    )
                })?;
                if !(1..=MAX_STORE_SHARDS).contains(&n) {
                    return Err(format!(
                        "--store-shards must be in 1..={MAX_STORE_SHARDS}, not {n}"
                    ));
                }
                args.store_shards = n;
            }
            "--timeout-secs" => {
                let v = next_val(&mut i, "--timeout-secs")?;
                let n: u64 = v.parse().map_err(|_| {
                    format!(
                        "--timeout-secs must be an integer in 1..={MAX_TIMEOUT_SECS}, not {v:?}"
                    )
                })?;
                if !(1..=MAX_TIMEOUT_SECS).contains(&n) {
                    return Err(format!(
                        "--timeout-secs must be in 1..={MAX_TIMEOUT_SECS}, not {n}"
                    ));
                }
                args.timeout_secs = n;
            }
            "--max-tmpfs-gib" => {
                let v = next_val(&mut i, "--max-tmpfs-gib")?;
                let n: u64 = v.parse().map_err(|_| {
                    format!(
                        "--max-tmpfs-gib must be an integer in 1..={MAX_TMPFS_GIB}, not {v:?}"
                    )
                })?;
                if !(1..=MAX_TMPFS_GIB).contains(&n) {
                    return Err(format!(
                        "--max-tmpfs-gib must be in 1..={MAX_TMPFS_GIB}, not {n}"
                    ));
                }
                args.max_tmpfs_gib = n;
            }
            "--checkpoint" => {
                let v = next_val(&mut i, "--checkpoint")?;
                if v.trim().is_empty() {
                    return Err("--checkpoint must not be empty".to_owned());
                }
                args.checkpoint = Some(PathBuf::from(v));
            }
            "--report" => {
                let v = next_val(&mut i, "--report")?;
                if v.trim().is_empty() {
                    return Err("--report must not be empty".to_owned());
                }
                args.report = Some(PathBuf::from(v));
            }
            "--offline" => {
                args.offline = true;
            }
            "--no-warm" => {
                args.warm_toolchain = false;
            }
            other => {
                return Err(format!("unknown flag {other:?} (run `{SCRIPT} --help` for usage)"));
            }
        }
        i += 1;
    }
    args.root = validate_tmpfs_root(&args.root)?;
    if args.source == Source::List && args.list.is_none() {
        return Err("--list <path> is required when --source list is selected".to_owned());
    }
    Ok(args)
}

/// Strictly enforces that `path` is a dedicated subdirectory under `/tmp/` or `/dev/shm/`,
/// with no relative paths and no `..` traversal components, preventing accidental `vda` / `/home/` churn.
fn validate_tmpfs_root(path: &Path) -> Result<PathBuf, String> {
    if path.as_os_str().is_empty() {
        return Err("root must not be empty".to_owned());
    }
    if !path.is_absolute() {
        return Err(format!(
            "root {} must be an absolute path under /tmp/ or /dev/shm/ (zero vda/S3 churn)",
            path.display()
        ));
    }
    let mut normalized = PathBuf::new();
    let mut depth = 0usize;
    for comp in path.components() {
        match comp {
            Component::RootDir => normalized.push("/"),
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(format!(
                    "root {} must not contain `..` path traversal components",
                    path.display()
                ));
            }
            Component::Normal(part) => {
                normalized.push(part);
                depth += 1;
            }
            Component::Prefix(_) => {
                return Err(format!(
                    "root {} is not a Unix tmpfs path under /tmp/ or /dev/shm/",
                    path.display()
                ));
            }
        }
    }
    let allowed = ALLOWED_TMPFS_PREFIXES.iter().any(|prefix| {
        let p = Path::new(prefix);
        normalized.starts_with(p) && normalized != p
    });
    if !allowed || depth < 2 {
        return Err(format!(
            "root {} refused: must be a dedicated subdirectory strictly under /tmp/ or /dev/shm/ (never /home/ or vda)",
            normalized.display()
        ));
    }
    Ok(normalized)
}

/// On Linux, verifies via `/proc/mounts` that the chosen `/tmp` or `/dev/shm` mount is actually `tmpfs`.
fn check_linux_tmpfs_mount(root: &Path) -> Result<(), String> {
    if !cfg!(target_os = "linux") {
        return Ok(());
    }
    let Ok(mounts) = std::fs::read_to_string("/proc/mounts") else {
        return Ok(());
    };
    let mut best_mount = "";
    let mut best_fstype = "";
    let root_str = root.to_string_lossy();
    for line in mounts.lines() {
        let mut parts = line.split_whitespace();
        let Some(_dev) = parts.next() else { continue };
        let Some(mp) = parts.next() else { continue };
        let Some(fstype) = parts.next() else { continue };
        let matches = mp == "/"
            || (root_str.starts_with(mp)
                && (root_str.len() == mp.len()
                    || root_str.as_bytes().get(mp.len()) == Some(&b'/')));
        if matches && mp.len() >= best_mount.len() {
            best_mount = mp;
            best_fstype = fstype;
        }
    }
    if !best_fstype.is_empty() && best_fstype != "tmpfs" {
        return Err(format!(
            "refusing root {}: mount {best_mount} has filesystem type `{best_fstype}`, expected `tmpfs`",
            root.display()
        ));
    }
    Ok(())
}

/// One crate target to check or test.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CrateSpec {
    name: String,
    version: String,
    tarball: Option<PathBuf>,
}

/// One completed crate checkpoint row.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CrateResult {
    name: String,
    version: String,
    status: Status,
    exit_code: i32,
    wall_ms: u64,
    rss_bytes: u64,
    first_error: String,
    signature: String,
}

impl CrateResult {
    fn to_json_line(&self) -> String {
        let mut obj = json::map();
        obj.put("name", json::text(&self.name));
        obj.put("version", json::text(&self.version));
        obj.put("status", json::text(self.status.as_str()));
        obj.put("exit_code", json::of(&self.exit_code));
        obj.put("wall_ms", json::of(&self.wall_ms));
        obj.put("rss_bytes", json::of(&self.rss_bytes));
        obj.put("first_error", json::text(&self.first_error));
        obj.put("signature", json::text(&self.signature));
        json::to_string(&Value::Map(obj))
    }

    fn from_json_line(line: &str) -> Result<CrateResult, String> {
        let val = json::parse(line).map_err(|e| format!("invalid JSON: {e}"))?;
        let Some(obj) = val.into_map() else {
            return Err("checkpoint row must be a JSON object".to_owned());
        };
        let req_str = |k: &str| -> Result<String, String> {
            obj.get(k)
                .and_then(Value::as_str)
                .map(str::to_owned)
                .ok_or_else(|| format!("missing or non-string field `{k}`"))
        };
        let name = req_str("name")?;
        let version = req_str("version")?;
        let status_raw = req_str("status")?;
        let status = Status::parse(&status_raw)
            .ok_or_else(|| format!("unknown status `{status_raw}`"))?;
        let exit_code_i64 = obj
            .get("exit_code")
            .and_then(Value::as_i64)
            .ok_or_else(|| "missing or non-int field `exit_code`".to_owned())?;
        let exit_code = i32::try_from(exit_code_i64)
            .map_err(|_| format!("exit_code out of range: {exit_code_i64}"))?;
        let wall_ms_i64 = obj
            .get("wall_ms")
            .and_then(Value::as_i64)
            .ok_or_else(|| "missing or non-int field `wall_ms`".to_owned())?;
        let wall_ms = u64::try_from(wall_ms_i64)
            .map_err(|_| format!("wall_ms out of range: {wall_ms_i64}"))?;
        let rss_bytes = obj
            .get("rss_bytes")
            .and_then(Value::as_i64)
            .and_then(|v| u64::try_from(v).ok())
            .unwrap_or(0);
        let first_error = obj
            .get("first_error")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let signature = obj
            .get("signature")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        Ok(CrateResult {
            name,
            version,
            status,
            exit_code,
            wall_ms,
            rss_bytes,
            first_error,
            signature,
        })
    }
}

/// Captured host environment variables read once at startup.
struct HostEnv {
    user_home: PathBuf,
    path: OsString,
    sdkroot: Option<OsString>,
}

impl HostEnv {
    #[expect(
        clippy::disallowed_methods,
        reason = "corpus reads HOME, PATH and SDKROOT once at startup to locate the read-only toolchain shelf and construct minimal isolated child environments"
    )]
    fn capture() -> Result<HostEnv, String> {
        let user_home = std::env::var_os("HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .ok_or_else(|| "HOME must be set".to_owned())?;
        let path = std::env::var_os("PATH")
            .filter(|v| !v.is_empty())
            .ok_or_else(|| "PATH must be set".to_owned())?;
        let sdkroot = std::env::var_os("SDKROOT").filter(|v| !v.is_empty());
        Ok(HostEnv { user_home, path, sdkroot })
    }

    fn child_env(&self, isolated_home: &Path, cargo_home: &Path) -> Vec<(&'static str, OsString)> {
        let blaze_home = isolated_home.join(blaze_paths::ROOT);
        let mut env = Vec::with_capacity(9);
        env.push(("HOME", isolated_home.as_os_str().to_os_string()));
        env.push((blaze_paths::env_vars::BLAZE_HOME, blaze_home.into_os_string()));
        env.push(("CARGO_HOME", cargo_home.as_os_str().to_os_string()));
        env.push(("PATH", self.path.clone()));
        env.push(("TERM", OsString::from("dumb")));
        env.push(("LANG", OsString::from("C.UTF-8")));
        env.push(("BLAZE_NO_DAEMON", OsString::from("1")));
        env.push(("RUST_BACKTRACE", OsString::from("1")));
        if let Some(sdkroot) = &self.sdkroot {
            env.push(("SDKROOT", sdkroot.clone()));
        }
        env
    }
}

fn write_stdout(text: &str) {
    let mut out = std::io::stdout().lock();
    if let Err(err) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        fail(SCRIPT, &format!("stdout write failed: {err}"));
    }
}

fn write_stderr(text: &str) {
    let mut err = std::io::stderr().lock();
    if err.write_all(text.as_bytes()).and_then(|()| err.flush()).is_err() {
        // Nowhere else to report stderr write failures.
    }
}

fn push_line(out: &mut String, args: core::fmt::Arguments<'_>) {
    if out.write_fmt(args).is_ok() {
        out.push('\n');
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "corpus reports host logical core count in the Pareto report header"
)]
fn host_cores() -> usize {
    std::thread::available_parallelism().map_or(1, core::num::NonZeroUsize::get)
}

fn is_dir_not_empty(err: &std::io::Error) -> bool {
    err.kind() == std::io::ErrorKind::DirectoryNotEmpty
        || matches!(err.raw_os_error(), Some(66 | 39))
}

fn remove_tree_writable(path: &Path) -> std::io::Result<()> {
    let mut chmod_done = false;
    let mut retries = 0usize;
    loop {
        match std::fs::remove_dir_all(path) {
            Ok(()) => return Ok(()),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(err) if err.kind() == std::io::ErrorKind::PermissionDenied && !chmod_done => {
                chmod_done = true;
                if let Some(p_str) = path.to_str()
                    && let Err(_) = run_within(&["/bin/chmod", "-R", "u+w", p_str], Path::new("/"), Duration::from_secs(15))
                {
                    // Proceed to retry remove_dir_all and surface original error if still denied.
                }
            }
            Err(err) if is_dir_not_empty(&err) && retries < REMOVE_RETRY_ATTEMPTS => {
                retries += 1;
                #[expect(
                    clippy::disallowed_methods,
                    reason = "corpus retries transient ENOTEMPTY during temp crate workspace cleanup"
                )]
                std::thread::sleep(REMOVE_RETRY_BACKOFF);
            }
            Err(err) => return Err(err),
        }
    }
}

/// Iterative directory size calculation in bytes (skips symlinks, bounded against loops).
fn dir_size_bytes(root: &Path) -> u64 {
    let mut total = 0u64;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(meta) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_file() {
                total = total.saturating_add(meta.len());
            }
        }
    }
    total
}

/// Validates that a symlink at `link_path` (inside `src_root`) points to a non-empty relative
/// target that resolves strictly inside `src_root` without escaping via `..` or absolute paths.
fn validate_relative_symlink_within(
    src_root: &Path,
    link_path: &Path,
    target: &Path,
) -> Result<(), String> {
    if target.as_os_str().is_empty() {
        return Err(format!(
            "refusing empty symlink target at {}",
            link_path.display()
        ));
    }
    if target.is_absolute() {
        return Err(format!(
            "refusing absolute symlink {} -> {}",
            link_path.display(),
            target.display()
        ));
    }
    let rel_link = link_path.strip_prefix(src_root).map_err(|_| {
        format!(
            "symlink {} is outside source root {}",
            link_path.display(),
            src_root.display()
        )
    })?;
    let mut resolved: Vec<&std::ffi::OsStr> = Vec::new();
    if let Some(parent) = rel_link.parent() {
        for comp in parent.components() {
            if let Component::Normal(part) = comp {
                resolved.push(part);
            }
        }
    }
    for comp in target.components() {
        match comp {
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "refusing absolute symlink {} -> {}",
                    link_path.display(),
                    target.display()
                ));
            }
            Component::CurDir => {}
            Component::Normal(part) => resolved.push(part),
            Component::ParentDir => {
                if resolved.pop().is_none() {
                    return Err(format!(
                        "refusing escaping symlink {} -> {} (escapes {})",
                        link_path.display(),
                        target.display(),
                        src_root.display()
                    ));
                }
            }
        }
    }
    Ok(())
}

#[cfg(unix)]
fn create_symlink(target: &Path, link_path: &Path) -> std::io::Result<()> {
    std::os::unix::fs::symlink(target, link_path)
}

#[cfg(not(unix))]
fn create_symlink(target: &Path, link_path: &Path) -> std::io::Result<()> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        format!(
            "symlinks are unsupported on this platform ({} -> {})",
            link_path.display(),
            target.display()
        ),
    ))
}

/// Iteratively copies files and safe relative symlinks (e.g. `clang -> clang-23`, `ld.lld -> lld`,
/// `libclang.so -> libclang.so.23.1`) up to `MAX_COPY_DEPTH`, strictly refusing absolute or
/// escaping symlinks.
fn copy_tree_safe_symlinks(src_root: &Path, dst_root: &Path) -> Result<(), String> {
    let mut stack: Vec<(PathBuf, PathBuf, usize)> = vec![(src_root.to_path_buf(), dst_root.to_path_buf(), 0)];
    while let Some((src, dst, depth)) = stack.pop() {
        if depth > MAX_COPY_DEPTH {
            return Err(format!("copy depth exceeded {MAX_COPY_DEPTH} at {}", src.display()));
        }
        std::fs::create_dir_all(&dst)
            .map_err(|e| format!("failed to create {}: {e}", dst.display()))?;
        let entries = std::fs::read_dir(&src)
            .map_err(|e| format!("failed to read {}: {e}", src.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("dir entry error in {}: {e}", src.display()))?;
            let sp = entry.path();
            let dp = dst.join(entry.file_name());
            let meta = std::fs::symlink_metadata(&sp)
                .map_err(|e| format!("stat failed on {}: {e}", sp.display()))?;
            if meta.file_type().is_symlink() {
                let target = std::fs::read_link(&sp)
                    .map_err(|e| format!("read_link failed on {}: {e}", sp.display()))?;
                validate_relative_symlink_within(src_root, &sp, &target)?;
                if std::fs::symlink_metadata(&dp).is_err() {
                    create_symlink(&target, &dp).map_err(|e| {
                        format!(
                            "failed to create symlink {} -> {}: {e}",
                            dp.display(),
                            target.display()
                        )
                    })?;
                }
            } else if meta.is_dir() {
                stack.push((sp, dp, depth + 1));
            } else if meta.is_file() && std::fs::symlink_metadata(&dp).is_err() {
                std::fs::copy(&sp, &dp).map_err(|e| {
                    format!("failed to copy {} -> {}: {e}", sp.display(), dp.display())
                })?;
            }
        }
    }
    Ok(())
}

/// Returns `true` when `path` already lives inside an allowed `tmpfs` mount (`/tmp` or `/dev/shm`).
fn is_tmpfs_path(path: &Path) -> bool {
    ALLOWED_TMPFS_PREFIXES.iter().any(|prefix| path.starts_with(Path::new(prefix)))
}

/// Returns the isolated home directory path for shard `shard_idx` out of `shard_count`.
fn shard_home_path(root: &Path, shard_idx: usize, shard_count: usize) -> PathBuf {
    if shard_count <= 1 {
        root.join("home")
    } else {
        root.join(format!("home-shard-{shard_idx}"))
    }
}

/// Resolves the shared read-only toolchain shelf for this corpus run.
///
/// If the host toolchain already resides in `tmpfs` (e.g. `/tmp/w17-live/toolchain`), returns it
/// directly with zero copy overhead. Otherwise copies it once into `<root>/toolchain` preserving
/// safe relative symlinks (such as `clang/bin/clang -> clang-23` and `ld.lld -> lld`) so all
/// worker shards share one read-only `tmpfs` shelf.
fn prepare_shared_toolchain_source(
    blaze_bin: &str,
    host: &HostEnv,
    root: &Path,
) -> Result<PathBuf, String> {
    let mut candidates = Vec::new();
    let bin_path = Path::new(blaze_bin);
    if bin_path.is_file()
        && let Some(bin_dir) = bin_path.parent()
        && let Some(prefix_dir) = bin_dir.parent()
    {
        candidates.push(prefix_dir.join(blaze_paths::home::names::TOOLCHAIN));
    }
    candidates.push(
        host.user_home
            .join(blaze_paths::ROOT)
            .join(blaze_paths::home::names::TOOLCHAIN),
    );

    for src in candidates {
        if !src.is_dir() {
            continue;
        }
        let real_src = std::fs::canonicalize(&src).unwrap_or(src);
        if cfg!(unix) && is_tmpfs_path(&real_src) {
            return Ok(real_src);
        }
        let shared_tc = root.join(blaze_paths::home::names::TOOLCHAIN);
        if !shared_tc.is_dir() {
            copy_tree_safe_symlinks(&real_src, &shared_tc)?;
        }
        return Ok(shared_tc);
    }

    Err(format!(
        "no toolchain shelf found beside `{blaze_bin}` or at {}",
        host.user_home.join(blaze_paths::home::TOOLCHAIN).display()
    ))
}

/// Seeds `<isolated_home>/.blaze/toolchain` by symlinking directly to `toolchain_source` on Unix
/// (zero copy overhead per shard; all relative `clang/` symlinks stay intact), or copying safely
/// on non-Unix platforms.
fn seed_tmpfs_blaze_home(toolchain_source: &Path, isolated_home: &Path) -> Result<(), String> {
    let blaze_home = isolated_home.join(blaze_paths::ROOT);
    let dst_toolchain = blaze_home.join(blaze_paths::home::names::TOOLCHAIN);
    std::fs::create_dir_all(&blaze_home)
        .map_err(|e| format!("failed to create {}: {e}", blaze_home.display()))?;

    if std::fs::symlink_metadata(&dst_toolchain).is_ok() {
        return Ok(());
    }

    if cfg!(unix) {
        create_symlink(toolchain_source, &dst_toolchain).map_err(|e| {
            format!(
                "failed to symlink toolchain {} -> {}: {e}",
                dst_toolchain.display(),
                toolchain_source.display()
            )
        })?;
    } else {
        copy_tree_safe_symlinks(toolchain_source, &dst_toolchain)?;
    }
    Ok(())
}

/// Loads crates from `harness/corpus.json`.
fn load_harness_crates(path: &Path, limit: Option<usize>) -> Result<Vec<CrateSpec>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    parse_crates_json(&text, limit)
}

fn parse_crates_json(text: &str, limit: Option<usize>) -> Result<Vec<CrateSpec>, String> {
    let val = json::parse(text).map_err(|e| format!("invalid crates JSON: {e}"))?;
    let list = match &val {
        Value::List(items) => items,
        Value::Map(map) => map
            .get("crates")
            .and_then(Value::as_list)
            .ok_or_else(|| "JSON object must contain a `crates` array".to_owned())?,
        _ => return Err("crates JSON must be an array or an object with `crates`".to_owned()),
    };
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (idx, item) in list.iter().enumerate() {
        let Some(obj) = item.as_map() else {
            return Err(format!("crates[{idx}] must be an object"));
        };
        if obj.get("yanked").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        let name = obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("crates[{idx}].name must be a string"))?
            .trim();
        let version = obj
            .get("version")
            .and_then(Value::as_str)
            .or_else(|| obj.get("max_stable_version").and_then(Value::as_str))
            .or_else(|| obj.get("default_version").and_then(Value::as_str))
            .or_else(|| obj.get("max_version").and_then(Value::as_str))
            .or_else(|| obj.get("newest_version").and_then(Value::as_str))
            .unwrap_or("")
            .trim();
        if name.is_empty() || version.is_empty() {
            continue;
        }
        if seen.insert(name.to_owned()) {
            out.push(CrateSpec {
                name: name.to_owned(),
                version: version.to_owned(),
                tarball: None,
            });
            if limit.is_some_and(|max| out.len() >= max) {
                break;
            }
        }
    }
    Ok(out)
}

/// Loads crates from a local list file (either JSON or `<name> <version>` / `<name>@<version>` lines).
fn load_list_file(path: &Path, limit: Option<usize>) -> Result<Vec<CrateSpec>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read list {}: {e}", path.display()))?;
    let trimmed = text.trim_start();
    if trimmed.starts_with(['{', '[']) {
        return parse_crates_json(&text, limit);
    }
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let pair = if let Some((n, v)) = line.split_once('@') {
            Some((n.trim(), v.trim()))
        } else if let Some((n, v)) = line.split_once('=') {
            Some((n.trim(), v.trim()))
        } else {
            let mut parts = line.split_whitespace();
            match (parts.next(), parts.next()) {
                (Some(n), Some(v)) => Some((n, v)),
                _ => None,
            }
        };
        let Some((name, version)) = pair else {
            return Err(format!(
                "{}:{}: expected `<name> <version>`, `<name>@<version>`, or `<name>=<version>`",
                path.display(),
                idx + 1
            ));
        };
        if !name.is_empty() && !version.is_empty() && seen.insert(name.to_owned()) {
            out.push(CrateSpec {
                name: name.to_owned(),
                version: version.to_owned(),
                tarball: None,
            });
            if limit.is_some_and(|max| out.len() >= max) {
                break;
            }
        }
    }
    Ok(out)
}

/// Default cache file for `--source top --limit N` inside the validated tmpfs root (`<root>/top-N.txt`).
fn default_top_cache_path(validated_root: &Path, limit: usize) -> PathBuf {
    validated_root.join(format!("top-{limit}.txt"))
}

/// Classification of an HTTP status code from crates.io API calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HttpOutcome {
    Ok,
    Retryable(u16),
    Fatal(u16),
}

fn classify_http_status(code: u16) -> HttpOutcome {
    if (200..300).contains(&code) {
        HttpOutcome::Ok
    } else if code == 429 || (500..600).contains(&code) {
        HttpOutcome::Retryable(code)
    } else {
        HttpOutcome::Fatal(code)
    }
}

/// Splits `curl -w "\n%{http_code}"` stdout into `(body, status_code)`.
fn parse_curl_http_response(raw: &str) -> Result<(&str, u16), String> {
    let trimmed = raw.trim_end_matches(['\r', '\n']);
    let (body, code_str) = match trimmed.rsplit_once('\n') {
        Some((b, c)) => (b, c.trim()),
        None => ("", trimmed.trim()),
    };
    let code = code_str
        .parse::<u16>()
        .map_err(|_| format!("invalid HTTP status trailer from curl: {code_str:?}"))?;
    Ok((body, code))
}

/// Exponential backoff duration for crates.io API retries (polite 2s base on 429, 1s base on 5xx/transient).
fn retry_backoff_for_attempt(attempt: usize, http_code: Option<u16>) -> Duration {
    let base = if http_code == Some(429) {
        CRATES_IO_429_BASE_BACKOFF_SECS
    } else {
        CRATES_IO_5XX_BASE_BACKOFF_SECS
    };
    let shift = u32::try_from(attempt.saturating_sub(1)).unwrap_or(0).min(5);
    let secs = base
        .saturating_mul(1u64 << shift)
        .min(CRATES_IO_MAX_BACKOFF_SECS);
    Duration::from_secs(secs)
}

/// Fetches one crates.io API page (`page`, `per_page=100`, `sort=downloads`) with retry/backoff on HTTP 429/5xx.
fn fetch_crates_io_page(page: usize, expected_pages: usize) -> Result<String, String> {
    let url = format!(
        "https://crates.io/api/v1/crates?page={page}&per_page={CRATES_IO_PAGE_SIZE}&sort=downloads"
    );
    let mut last_err = String::new();
    for attempt in 1..=CRATES_IO_MAX_RETRIES {
        if attempt == 1 {
            write_stderr(&format!(
                "{SCRIPT}: fetching crates.io page {page}/{expected_pages}...\n"
            ));
        }
        let ran_opt = run_within(
            &[
                "curl",
                "-sSL",
                "--max-time",
                "30",
                "-A",
                USER_AGENT,
                "-w",
                "\n%{http_code}",
                &url,
            ],
            Path::new("/"),
            CURL_TIMEOUT,
        )?;
        let retry_code = match ran_opt {
            None => {
                last_err = format!("crates.io API timed out on page {page}");
                None
            }
            Some(ran) if ran.status != 0 => {
                last_err = format!(
                    "crates.io API curl error on page {page} (exit {}): {}",
                    ran.status,
                    ran.err().trim()
                );
                None
            }
            Some(ran) => {
                let raw_out = ran.out();
                let (body, code) = parse_curl_http_response(&raw_out)?;
                match classify_http_status(code) {
                    HttpOutcome::Ok => return Ok(body.to_owned()),
                    HttpOutcome::Retryable(c) => {
                        last_err = format!("crates.io API page {page} returned HTTP {c}");
                        Some(c)
                    }
                    HttpOutcome::Fatal(c) => {
                        return Err(format!(
                            "crates.io API page {page} failed with non-retryable HTTP {c}"
                        ));
                    }
                }
            }
        };
        if attempt < CRATES_IO_MAX_RETRIES {
            let wait = retry_backoff_for_attempt(attempt, retry_code);
            write_stderr(&format!(
                "{SCRIPT}: {last_err}; retrying in {}s (attempt {}/{CRATES_IO_MAX_RETRIES})...\n",
                wait.as_secs(),
                attempt + 1
            ));
            #[expect(
                clippy::disallowed_methods,
                reason = "crates.io API retry requires exponential backoff after HTTP 429/5xx or transient network errors"
            )]
            std::thread::sleep(wait);
        }
    }
    Err(format!(
        "{last_err} (exhausted {CRATES_IO_MAX_RETRIES} attempts)"
    ))
}

/// Atomically writes a cached Top-N list as `.json` (when extension is `.json`) or plain `<name> <version>` lines.
fn write_top_cache(cache: &Path, specs: &[CrateSpec]) -> Result<(), String> {
    if let Some(parent) = cache.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = std::fs::create_dir_all(parent)
    {
        return Err(format!("failed to create {}: {e}", parent.display()));
    }
    let content = if cache.extension().and_then(|e| e.to_str()) == Some("json") {
        let items: Vec<Value> = specs
            .iter()
            .map(|c| {
                let mut m = json::map();
                m.put("name", json::text(&c.name));
                m.put("version", json::text(&c.version));
                Value::Map(m)
            })
            .collect();
        let mut root_obj = json::map();
        root_obj.put("crates", json::list(items));
        format!("{}\n", json::to_string_pretty(&Value::Map(root_obj)))
    } else {
        let mut text = String::with_capacity(specs.len().saturating_mul(24));
        for c in specs {
            push_line(&mut text, format_args!("{} {}", c.name, c.version));
        }
        text
    };
    let tmp_path = cache.with_extension(format!("tmp.{}", std::process::id()));
    std::fs::write(&tmp_path, content)
        .map_err(|e| format!("failed to write temp cache list {}: {e}", tmp_path.display()))?;
    std::fs::rename(&tmp_path, cache).map_err(|e| {
        if tmp_path.exists() && std::fs::remove_file(&tmp_path).is_err() {
            // Best-effort cleanup of temp cache file.
        }
        format!("failed to finalize cache list {}: {e}", cache.display())
    })
}

/// Fetches Top-N crates.io packages by downloads using `curl` with polite 1 req/sec pacing,
/// retry/backoff on HTTP 429/5xx, and cached `<root>/top-N.txt` resume support.
fn load_top_crates(limit: usize, cache_list: Option<&Path>) -> Result<Vec<CrateSpec>, String> {
    if let Some(cache) = cache_list
        && cache.is_file()
    {
        let cached = load_list_file(cache, Some(limit))?;
        if !cached.is_empty() {
            write_stderr(&format!(
                "{SCRIPT}: loading cached top-crates list from {} ({} crates)\n",
                cache.display(),
                cached.len()
            ));
            return Ok(cached);
        }
    }

    let mut out = Vec::with_capacity(limit);
    let mut seen = BTreeSet::new();
    let expected_pages = limit.div_ceil(CRATES_IO_PAGE_SIZE).max(1);
    let max_pages = expected_pages.saturating_add(2);
    for page in 1..=max_pages {
        if out.len() >= limit {
            break;
        }
        if page > 1 {
            #[expect(
                clippy::disallowed_methods,
                reason = "crates.io crawler policy requires >= 1 second delay between API requests"
            )]
            std::thread::sleep(CRATES_IO_RATE_LIMIT);
        }
        let body = fetch_crates_io_page(page, expected_pages)?;
        let page_crates = parse_crates_json(&body, None)?;
        if page_crates.is_empty() {
            break;
        }
        for spec in page_crates {
            if seen.insert(spec.name.clone()) {
                out.push(spec);
                if out.len() >= limit {
                    break;
                }
            }
        }
    }

    if let Some(cache) = cache_list {
        write_top_cache(cache, &out)?;
        write_stderr(&format!(
            "{SCRIPT}: cached {} top crates to {}\n",
            out.len(),
            cache.display()
        ));
    }
    Ok(out)
}

/// Parses `<name>-<version>.crate` filename into `(name, version)`.
fn parse_crate_tarball_filename(filename: &str) -> Option<(String, String)> {
    let stem = filename.strip_suffix(".crate")?;
    let bytes = stem.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'-'
            && let Some(&next) = bytes.get(idx + 1)
            && next.is_ascii_digit()
        {
            let name = &stem[..idx];
            let version = &stem[idx + 1..];
            if !name.is_empty() && version.contains('.') {
                return Some((name.to_owned(), version.to_owned()));
            }
        }
    }
    None
}

/// Simple numeric semver key for choosing the newest cached version per crate.
fn semver_sort_key(ver: &str) -> (u64, u64, u64, bool, String) {
    let (core, pre) = match ver.split_once('-') {
        Some((c, p)) => (c, Some(p)),
        None => (ver, None),
    };
    let mut parts = core.split('.');
    let major = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let minor = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    let patch = parts.next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
    // Stable releases sort after pre-releases of the same major.minor.patch.
    (major, minor, patch, pre.is_none(), pre.unwrap_or("").to_owned())
}

/// Scans `/home/ix/.cargo/registry/cache` read-only for `*.crate` tarballs.
fn load_local_cache_crates(cache_dir: &Path, limit: Option<usize>) -> Result<Vec<CrateSpec>, String> {
    if !cache_dir.is_dir() {
        return Err(format!("local cache directory does not exist: {}", cache_dir.display()));
    }
    let mut best: BTreeMap<String, (String, PathBuf)> = BTreeMap::new();
    let mut stack = vec![cache_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(meta) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_file()
                && let Some(fname) = path.file_name().and_then(|s| s.to_str())
                && let Some((name, version)) = parse_crate_tarball_filename(fname)
            {
                let replace = match best.get(&name) {
                    None => true,
                    Some((cur_ver, _)) => semver_sort_key(&version) > semver_sort_key(cur_ver),
                };
                if replace {
                    best.insert(name, (version, path));
                }
            }
        }
    }
    let mut out: Vec<CrateSpec> = best
        .into_iter()
        .map(|(name, (version, tarball))| CrateSpec {
            name,
            version,
            tarball: Some(tarball),
        })
        .collect();
    if let Some(max) = limit {
        out.truncate(max);
    }
    Ok(out)
}

/// Loads already-completed crates from a JSONL checkpoint file.
fn load_checkpoint(path: &Path) -> Result<BTreeMap<(String, String), CrateResult>, String> {
    let mut completed = BTreeMap::new();
    if !path.exists() {
        return Ok(completed);
    }
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read checkpoint {}: {e}", path.display()))?;
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let row = CrateResult::from_json_line(line)
            .map_err(|e| format!("{}:{}: {e}", path.display(), idx + 1))?;
        completed.insert((row.name.clone(), row.version.clone()), row);
    }
    Ok(completed)
}

/// Appends one compact JSONL line to the checkpoint file and flushes immediately.
fn append_checkpoint(path: &Path, row: &CrateResult) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create checkpoint dir {}: {e}", parent.display()))?;
    }
    let mut file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("failed to open checkpoint {}: {e}", path.display()))?;
    let line = row.to_json_line();
    file.write_all(line.as_bytes())
        .and_then(|()| file.write_all(b"\n"))
        .and_then(|()| file.flush())
        .map_err(|e| format!("failed to append checkpoint {}: {e}", path.display()))
}

/// Strips ANSI CSI escape sequences so error matching and signature clustering stay clean.
fn strip_ansi(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == 0x1b && bytes.get(i + 1) == Some(&b'[') {
            i += 2;
            while i < bytes.len() {
                let b = bytes[i];
                i += 1;
                if (0x40..=0x7e).contains(&b) {
                    break;
                }
            }
            continue;
        }
        if let Some(ch) = text[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= max_chars {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}

fn collapse_whitespace(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_space = false;
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !prev_space && !out.is_empty() {
                out.push(' ');
                prev_space = true;
            }
        } else {
            out.push(ch);
            prev_space = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

fn is_panic_or_crash_line(line: &str) -> bool {
    let lower = line.to_ascii_lowercase();
    lower.contains("panicked at")
        || lower.contains("fatal runtime error")
        || lower.contains("internal compiler error")
        || lower.contains("segmentation fault")
        || lower.contains("illegal instruction")
        || lower.contains("sigsegv")
        || lower.contains("sigabrt")
        || lower.contains("sigtrap")
        || lower.contains("sigill")
        || lower.contains("sigbus")
        || lower.contains("assertion failed")
        || lower.contains("assertion `")
        || lower.contains("index out of bounds")
        || lower.contains("stack overflow")
}

fn is_generic_summary_error(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("error: aborting due to")
        || t.starts_with("error: could not compile")
        || t.starts_with("error: build failed")
        || t.starts_with("error: check failed")
        || (t.contains("errors: blaze ") && !t.starts_with("error["))
}

/// Non-fatal advisory warnings emitted by Blaze (such as code-db merkle indexing warnings) that
/// must never mask a crate's actual compile/refusal error.
fn is_non_fatal_warning_line(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("blaze: could not index disk read")
        || t.contains("blaze-code-db merkle error:")
        || t.starts_with("warning:")
        || t.starts_with("warning[")
}

/// High-signal Blaze compiler diagnostic lines that do not start with `error[`/`error:`.
fn is_blaze_failure_line(line: &str) -> bool {
    let lower = line.to_ascii_lowercase();
    (line.starts_with("note:") && lower.contains("refused"))
        || line.contains("Head could not be frozen")
        || line.contains("MacroModule")
}

/// Extracts the highest-signal single error line from combined `stderr` + `stdout`.
fn extract_first_error(combined: &str) -> String {
    let clean = strip_ansi(combined);
    let lines: Vec<&str> = clean
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let signal_lines: Vec<&str> = lines
        .iter()
        .copied()
        .filter(|l| !is_non_fatal_warning_line(l))
        .collect();

    // Priority 1: panics, ICEs, fatal aborts.
    for (idx, line) in signal_lines.iter().enumerate() {
        if is_panic_or_crash_line(line) {
            if line.contains("panicked at")
                && let Some(next) = signal_lines.get(idx + 1)
                && !next.starts_with("note:")
                && !next.starts_with("stack backtrace:")
            {
                return truncate_chars(
                    &collapse_whitespace(&format!("{line}: {next}")),
                    MAX_FIRST_ERROR_CHARS,
                );
            }
            return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
        }
    }

    // Priority 2: specific `error[E...]:` or `error:` lines (excluding generic summary footers).
    let mut fallback_error: Option<&str> = None;
    for line in &signal_lines {
        if line.starts_with("error[") || line.starts_with("error:") {
            if !is_generic_summary_error(line) {
                return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
            }
            if fallback_error.is_none() {
                fallback_error = Some(line);
            }
        }
    }

    // Priority 3: high-signal Blaze compiler refusals & front-end diagnostics
    // (`note: ... refused`, `Head could not be frozen`, `MacroModule`).
    for line in &signal_lines {
        if is_blaze_failure_line(line) {
            return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
        }
    }

    // Priority 4: broader failure lines.
    for line in &signal_lines {
        let lower = line.to_ascii_lowercase();
        if lower.contains("unsupported")
            || lower.contains("not implemented")
            || lower.contains("refused")
            || lower.contains("failed to ")
            || lower.contains("cannot ")
            || lower.contains(" error:")
            || lower.starts_with("test result: failed")
        {
            return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
        }
    }

    if let Some(err) = fallback_error {
        return truncate_chars(&collapse_whitespace(err), MAX_FIRST_ERROR_CHARS);
    }

    // Fallback: skip the `blaze <ver>` banner line if present.
    for line in &signal_lines {
        if !line.starts_with("blaze ") {
            return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
        }
    }
    signal_lines
        .first()
        .or_else(|| lines.first())
        .map(|l| truncate_chars(&collapse_whitespace(l), MAX_FIRST_ERROR_CHARS))
        .unwrap_or_default()
}

/// Classifies the run outcome into one of the six canonical [`Status`] categories.
fn classify_status(ended: Ended, combined: &str, first_error: &str) -> (Status, i32) {
    match ended {
        Ended::TimedOut { .. } => (Status::Timeout, -124),
        Ended::Exited(m) => {
            if m.status == 0 {
                return (Status::Ok, 0);
            }
            let lower_all = strip_ansi(combined).to_ascii_lowercase();
            let lower_first = first_error.to_ascii_lowercase();
            if m.status < 0
                || m.status >= 128
                || is_panic_or_crash_line(first_error)
                || lower_all.contains("panicked at")
                || lower_all.contains("fatal runtime error")
                || lower_all.contains("internal compiler error")
                || lower_all.contains("segmentation fault")
            {
                return (Status::CrashSignal, m.status);
            }
            if is_fetch_error(&lower_first) || is_fetch_error(&lower_all) {
                return (Status::FetchErr, m.status);
            }
            if is_platform_skip(&lower_first, &lower_all) {
                return (Status::SkippedPlatform, m.status);
            }
            (Status::CompileErr, m.status)
        }
    }
}

fn is_fetch_error(lower: &str) -> bool {
    lower.contains("failed to fetch")
        || lower.contains("failed to download")
        || lower.contains("sparse index")
        || lower.contains("404 not found")
        || lower.contains("connection refused")
        || lower.contains("dns lookup")
        || lower.contains("no matching package named")
        || lower.contains("could not resolve")
        || lower.contains("checksum mismatch")
        || lower.contains("offline mode")
}

fn is_platform_skip(lower_first: &str, lower_all: &str) -> bool {
    let has_compile_err_macro = lower_all.contains("compile_error!")
        || lower_first.contains("only supported on")
        || lower_first.contains("only compiles on")
        || lower_first.contains("unsupported target")
        || lower_first.contains("unsupported platform")
        || lower_first.contains("unsupported os");
    if !has_compile_err_macro {
        return false;
    }
    lower_all.contains("windows")
        || lower_all.contains("macos")
        || lower_all.contains("darwin")
        || lower_all.contains("wasm")
        || lower_all.contains("redox")
        || lower_all.contains("fuchsia")
        || lower_all.contains("android")
        || lower_all.contains("ios")
        || lower_all.contains("target_os")
        || lower_all.contains("target_arch")
}

/// Replaces path tokens, hex addresses, hashes, thread names, AST node indices, and backticked
/// identifiers so identical failure modes across distinct crates collapse into one crisp Pareto cluster.
fn normalize_error_text(raw: &str) -> String {
    let clean = collapse_whitespace(&strip_ansi(raw));
    let clean = normalize_panic_thread_name(&clean);
    let clean = strip_blaze_diag_noise(&clean);
    // Replace backticked segments (`foo::bar`) with ``<id>`` unless they are short keywords/syntax
    // or standard compiler error codes.
    let mut backtick_norm = String::with_capacity(clean.len());
    let mut chars = clean.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '`' {
            let mut inner = String::new();
            let mut closed = false;
            for c in chars.by_ref() {
                if c == '`' {
                    closed = true;
                    break;
                }
                inner.push(c);
            }
            if closed {
                if inner.len() <= 3 && inner.chars().all(|c| !c.is_alphanumeric()) {
                    backtick_norm.push('`');
                    backtick_norm.push_str(&inner);
                    backtick_norm.push('`');
                } else {
                    backtick_norm.push_str("`<id>`");
                }
            } else {
                backtick_norm.push('`');
                backtick_norm.push_str(&inner);
            }
        } else {
            backtick_norm.push(ch);
        }
    }

    // Token-level normalization for paths, hex addresses, 64-hex digests, and crate-ver tokens.
    let mut tokens = Vec::new();
    for tok in backtick_norm.split(' ') {
        let norm_tok = normalize_token(tok);
        tokens.push(norm_tok);
    }
    truncate_chars(&tokens.join(" "), MAX_SIGNATURE_CHARS)
}

/// Strips noisy per-item prefixes (`note: \`file.rs\`: body \`foo\`: `) and trailing
/// `, range: Range { ...` byte-offset noise from Blaze diagnostics so the root cause stays front and center.
fn strip_blaze_diag_noise(s: &str) -> String {
    let mut cur = s;
    if let Some(after_note) = cur.strip_prefix("note: `")
        && let Some(idx) = after_note.find("`: body `")
    {
        let after_body = &after_note[idx + "`: body `".len()..];
        if let Some(end_body) = after_body.find("`: ") {
            cur = &after_body[end_body + "`: ".len()..];
        }
    }
    if let Some(range_pos) = cur.find(", range: Range {") {
        cur = &cur[..range_pos];
    }
    // Normalize `PTy(11)` / `PExpr(42)` / `PPat(7)` / `PStmt(3)` / `ItemKey(123)` node numbers.
    let mut out = String::with_capacity(cur.len());
    let bytes = cur.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let mut matched = false;
        for tag in ["PTy(", "PExpr(", "PPat(", "PStmt(", "PItem(", "Local(", "Block("] {
            if cur[i..].starts_with(tag) {
                let num_start = i + tag.len();
                let mut num_end = num_start;
                while num_end < bytes.len() && bytes[num_end].is_ascii_digit() {
                    num_end += 1;
                }
                if num_end > num_start && bytes.get(num_end) == Some(&b')') {
                    out.push_str(tag);
                    out.push_str("<n>)");
                    i = num_end + 1;
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            if let Some(ch) = cur[i..].chars().next() {
                out.push(ch);
                i += ch.len_utf8();
            } else {
                break;
            }
        }
    }
    out
}

fn normalize_panic_thread_name(s: &str) -> String {
    let Some(start) = s.find("thread '") else {
        return s.to_owned();
    };
    let after = start + "thread '".len();
    let Some(rel_end) = s[after..].find("' panicked") else {
        return s.to_owned();
    };
    let end = after + rel_end;
    let mut out = String::with_capacity(s.len());
    out.push_str(&s[..after]);
    out.push_str("<thread>");
    out.push_str(&s[end..]);
    out
}

fn normalize_token(tok: &str) -> String {
    // Strip trailing punctuation to inspect the core token, then re-attach.
    let trimmed = tok.trim_end_matches([',', ';', ')', ']', ':']);
    let suffix = &tok[trimmed.len()..];

    // Preserve panic source locations like `crates/blaze-typeck/src/foo.rs:123:45` as `crates/blaze-typeck/src/foo.rs:<line>`
    // while collapsing temp workspace paths `/tmp/blaze-corpus-...` to `<tmp>`.
    if trimmed.starts_with("/tmp/") || trimmed.starts_with("/dev/shm/") || trimmed.starts_with("/home/") {
        return format!("<path>{suffix}");
    }
    if trimmed.contains(".rs:") {
        if let Some((file, _rest)) = trimmed.split_once(".rs:") {
            let file_tail = if file.contains("crates/blaze-") {
                if let Some(pos) = file.find("crates/blaze-") {
                    &file[pos..]
                } else {
                    file
                }
            } else {
                "<src>"
            };
            return format!("{file_tail}.rs:<line>{suffix}");
        }
    }
    if trimmed.starts_with("0x")
        && trimmed.len() >= 6
        && trimmed[2..].bytes().all(|b| b.is_ascii_hexdigit())
    {
        return format!("0x<hex>{suffix}");
    }
    if trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return format!("<hash>{suffix}");
    }
    // Pure integers > 1 digit (counts, line numbers, offsets) -> `<n>` (keep small codes like 0/1/2).
    if trimmed.len() >= 2 && trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return format!("<n>{suffix}");
    }
    tok.to_owned()
}

/// Computes the canonical Pareto cluster key for one crate result.
fn normalize_signature(status: Status, exit_code: i32, first_error: &str, timeout_secs: u64) -> String {
    match status {
        Status::Ok => "ok".to_owned(),
        Status::Timeout => format!("timeout: exceeded {timeout_secs}s"),
        Status::CrashSignal => {
            let norm = normalize_error_text(first_error);
            if norm.is_empty() {
                format!("signal: exit={exit_code}")
            } else {
                truncate_chars(&format!("crash(exit={exit_code}): {norm}"), MAX_SIGNATURE_CHARS)
            }
        }
        Status::FetchErr => {
            let norm = normalize_error_text(first_error);
            if norm.is_empty() {
                "fetch: unknown error".to_owned()
            } else {
                truncate_chars(&format!("fetch: {norm}"), MAX_SIGNATURE_CHARS)
            }
        }
        Status::SkippedPlatform => {
            let norm = normalize_error_text(first_error);
            if norm.is_empty() {
                "platform: unsupported target".to_owned()
            } else {
                truncate_chars(&format!("platform: {norm}"), MAX_SIGNATURE_CHARS)
            }
        }
        Status::CompileErr => {
            let norm = normalize_error_text(first_error);
            if norm.is_empty() {
                format!("compile_err(exit={exit_code}): <no diagnostic>")
            } else {
                norm
            }
        }
    }
}

/// Converts a crate name (`proc-macro2`) to its Rust identifier (`proc_macro2`).
fn crate_ident(name: &str) -> String {
    name.replace('-', "_")
}

const MAX_LOCK_PACKAGES: usize = 512;

/// Parsed semantic version `major.minor.patch[-pre]`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct SemVer {
    major: u64,
    minor: u64,
    patch: u64,
    pre: Option<String>,
}

impl SemVer {
    fn parse(raw: &str) -> Option<SemVer> {
        let no_build = raw.split_once('+').map_or(raw, |(a, _)| a);
        let (core, pre) = match no_build.split_once('-') {
            Some((c, p)) if !p.is_empty() => (c, Some(p.to_owned())),
            _ => (no_build, None),
        };
        let mut parts = core.split('.');
        let major = parts.next()?.parse::<u64>().ok()?;
        let minor = parts.next().unwrap_or("0").parse::<u64>().ok()?;
        let patch = parts.next().unwrap_or("0").parse::<u64>().ok()?;
        Some(SemVer { major, minor, patch, pre })
    }

    fn cmp_tuple(&self) -> (u64, u64, u64, bool, &str) {
        (
            self.major,
            self.minor,
            self.patch,
            self.pre.is_none(),
            self.pre.as_deref().unwrap_or(""),
        )
    }

    fn cmp_ver(&self, other: &SemVer) -> std::cmp::Ordering {
        self.cmp_tuple().cmp(&other.cmp_tuple())
    }
}

/// Evaluates whether `ver` satisfies one Cargo SemVer requirement string (e.g. `^1.2`, `>=0.4, <2`, `~1.0.3`, `*`).
fn semver_matches(req: &str, ver: &SemVer) -> bool {
    let trimmed = req.trim();
    if trimmed.is_empty() || trimmed == "*" {
        return ver.pre.is_none();
    }
    let mut allow_pre = false;
    let parts: Vec<&str> = trimmed.split(',').map(str::trim).filter(|s| !s.is_empty()).collect();
    if parts.is_empty() {
        return ver.pre.is_none();
    }
    for part in &parts {
        if part.contains('-') {
            allow_pre = true;
        }
    }
    if ver.pre.is_some() && !allow_pre {
        return false;
    }
    parts.iter().all(|part| comparator_matches(part, ver))
}

fn comparator_matches(raw: &str, ver: &SemVer) -> bool {
    let s = raw.trim();
    if s == "*" {
        return true;
    }
    let (op, rest) = if let Some(r) = s.strip_prefix(">=") {
        (">=", r.trim())
    } else if let Some(r) = s.strip_prefix("<=") {
        ("<=", r.trim())
    } else if let Some(r) = s.strip_prefix('>') {
        (">", r.trim())
    } else if let Some(r) = s.strip_prefix('<') {
        ("<", r.trim())
    } else if let Some(r) = s.strip_prefix('=') {
        ("=", r.trim())
    } else if let Some(r) = s.strip_prefix('~') {
        ("~", r.trim())
    } else if let Some(r) = s.strip_prefix('^') {
        ("^", r.trim())
    } else {
        ("^", s)
    };

    let no_build = rest.split_once('+').map_or(rest, |(a, _)| a);
    let (core, pre) = match no_build.split_once('-') {
        Some((c, p)) if !p.is_empty() => (c, Some(p.to_owned())),
        _ => (no_build, None),
    };
    let nums: Vec<&str> = core.split('.').collect();
    let parse_num = |idx: usize| -> Option<u64> {
        let tok = *nums.get(idx)?;
        if tok == "*" || tok == "x" || tok == "X" {
            None
        } else {
            tok.parse::<u64>().ok()
        }
    };
    let Some(major) = parse_num(0) else {
        return true;
    };
    let minor = parse_num(1);
    let patch = parse_num(2);
    let target = SemVer {
        major,
        minor: minor.unwrap_or(0),
        patch: patch.unwrap_or(0),
        pre,
    };

    match op {
        ">=" => ver.cmp_ver(&target) != std::cmp::Ordering::Less,
        ">" => ver.cmp_ver(&target) == std::cmp::Ordering::Greater,
        "<=" => match (minor, patch) {
            (None, _) => ver.major <= major,
            (Some(m), None) => (ver.major, ver.minor) <= (major, m),
            (Some(_), Some(_)) => ver.cmp_ver(&target) != std::cmp::Ordering::Greater,
        },
        "<" => ver.cmp_ver(&target) == std::cmp::Ordering::Less,
        "=" => match (minor, patch) {
            (None, _) => ver.major == major,
            (Some(m), None) => ver.major == major && ver.minor == m,
            (Some(_), Some(_)) => ver.cmp_ver(&target) == std::cmp::Ordering::Equal,
        },
        "~" => {
            if ver.cmp_ver(&target) == std::cmp::Ordering::Less {
                return false;
            }
            match minor {
                None => ver.major == major,
                Some(m) => ver.major == major && ver.minor == m,
            }
        }
        _ => {
            // Caret `^` (Cargo default)
            if ver.cmp_ver(&target) == std::cmp::Ordering::Less {
                return false;
            }
            if major > 0 {
                ver.major == major
            } else if let Some(m) = minor {
                if m > 0 {
                    ver.major == 0 && ver.minor == m
                } else if let Some(p) = patch {
                    ver.major == 0 && ver.minor == 0 && ver.patch == p
                } else {
                    ver.major == 0 && ver.minor == 0
                }
            } else {
                ver.major == 0
            }
        }
    }
}

/// One dependency entry from the crates.io sparse index.
#[derive(Debug, Clone)]
struct IndexDep {
    /// Dependency key in the dependent crate's manifest (may be renamed).
    alias: String,
    /// Actual crates.io package name.
    package: String,
    req: String,
    optional: bool,
    default_features: bool,
    features: Vec<String>,
    kind: String,
}

/// One version record from the crates.io sparse index NDJSON.
#[derive(Debug, Clone)]
struct IndexVersion {
    name: String,
    vers: String,
    semver: SemVer,
    cksum: String,
    yanked: bool,
    deps: Vec<IndexDep>,
    features: BTreeMap<String, Vec<String>>,
}

/// Computes the RFC 2789 crates.io sparse-index relative path for `crate_name`.
fn sparse_index_relpath(crate_name: &str) -> String {
    let lower = crate_name.to_ascii_lowercase();
    match lower.len() {
        1 => format!("1/{lower}"),
        2 => format!("2/{lower}"),
        3 => format!("3/{}/{lower}", &lower[..1]),
        _ => format!("{}/{}/{lower}", &lower[..2], &lower[2..4]),
    }
}

fn parse_sparse_index_ndjson(text: &str) -> Vec<IndexVersion> {
    let mut out = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Some(obj) = json::parse(trimmed).ok().and_then(Value::into_map) else {
            continue;
        };
        let Some(name) = obj.get("name").and_then(Value::as_str) else {
            continue;
        };
        let Some(vers) = obj.get("vers").and_then(Value::as_str) else {
            continue;
        };
        let Some(semver) = SemVer::parse(vers) else {
            continue;
        };
        let cksum = obj
            .get("cksum")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let yanked = obj.get("yanked").and_then(Value::as_bool).unwrap_or(false);

        let mut deps = Vec::new();
        if let Some(dep_list) = obj.get("deps").and_then(Value::as_list) {
            for dep_val in dep_list {
                let Some(dm) = dep_val.as_map() else {
                    continue;
                };
                let Some(alias) = dm.get("name").and_then(Value::as_str) else {
                    continue;
                };
                let package = dm
                    .get("package")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .unwrap_or(alias)
                    .to_owned();
                let req = dm
                    .get("req")
                    .and_then(Value::as_str)
                    .unwrap_or("*")
                    .to_owned();
                let optional = dm.get("optional").and_then(Value::as_bool).unwrap_or(false);
                let default_features = dm
                    .get("default_features")
                    .and_then(Value::as_bool)
                    .unwrap_or(true);
                let kind = dm
                    .get("kind")
                    .and_then(Value::as_str)
                    .unwrap_or("normal")
                    .to_owned();
                let mut features = Vec::new();
                if let Some(flist) = dm.get("features").and_then(Value::as_list) {
                    for f in flist {
                        if let Some(fs) = f.as_str() {
                            features.push(fs.to_owned());
                        }
                    }
                }
                deps.push(IndexDep {
                    alias: alias.to_owned(),
                    package,
                    req,
                    optional,
                    default_features,
                    features,
                    kind,
                });
            }
        }

        let mut features: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for key in ["features", "features2"] {
            if let Some(fmap) = obj.get(key).and_then(Value::as_map) {
                for (fk, fv) in fmap.iter() {
                    if let Some(flist) = fv.as_list() {
                        let entry = features.entry(fk.to_owned()).or_default();
                        for item in flist {
                            if let Some(s) = item.as_str() {
                                entry.push(s.to_owned());
                            }
                        }
                    }
                }
            }
        }

        out.push(IndexVersion {
            name: name.to_owned(),
            vers: vers.to_owned(),
            semver,
            cksum,
            yanked,
            deps,
            features,
        });
    }
    out
}

/// Thread-safe on-tmpfs cache for crates.io sparse-index metadata.
struct SparseIndexCache {
    dir: PathBuf,
    offline: bool,
    mem: Mutex<BTreeMap<String, Vec<IndexVersion>>>,
}

impl SparseIndexCache {
    fn new(dir: PathBuf, offline: bool) -> SparseIndexCache {
        SparseIndexCache {
            dir,
            offline,
            mem: Mutex::new(BTreeMap::new()),
        }
    }

    fn get(&self, crate_name: &str) -> Result<Vec<IndexVersion>, String> {
        let lower = crate_name.to_ascii_lowercase();
        {
            let guard = self
                .mem
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(cached) = guard.get(&lower) {
                return Ok(cached.clone());
            }
        }

        let cache_file = self.dir.join(format!("{lower}.ndjson"));
        let text = if cache_file.is_file() {
            std::fs::read_to_string(&cache_file)
                .map_err(|e| format!("failed to read sparse index cache {}: {e}", cache_file.display()))?
        } else {
            if self.offline {
                return Err(format!(
                    "offline mode: sparse index entry missing for `{crate_name}`"
                ));
            }
            let rel = sparse_index_relpath(&lower);
            let url = format!("https://index.crates.io/{rel}");
            let ran = run_within(
                &["curl", "-fsSL", "--max-time", "20", "-A", USER_AGENT, &url],
                &self.dir,
                CURL_TIMEOUT,
            )?
            .ok_or_else(|| format!("sparse index timed out for `{crate_name}`"))?;
            if ran.status != 0 {
                return Err(format!(
                    "sparse index fetch failed for `{crate_name}` (exit {}): {}",
                    ran.status,
                    ran.err().trim()
                ));
            }
            let body = ran.out();
            // Atomic temp+rename write into tmpfs cache so concurrent workers never read partial files.
            let tmp_name = format!(
                "{lower}.{}.{:?}.tmp",
                std::process::id(),
                std::thread::current().id()
            );
            let tmp_path = self.dir.join(tmp_name.replace(['(', ')', ' '], "_"));
            if std::fs::write(&tmp_path, &body).is_ok()
                && std::fs::rename(&tmp_path, &cache_file).is_err()
                && tmp_path.exists()
                && std::fs::remove_file(&tmp_path).is_err()
            {
                // Best-effort cleanup of stale tmp file.
            }
            body
        };

        let parsed = parse_sparse_index_ndjson(&text);
        if parsed.is_empty() {
            return Err(format!(
                "sparse index returned no valid versions for `{crate_name}`"
            ));
        }
        {
            let mut guard = self
                .mem
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            guard.insert(lower, parsed.clone());
        }
        Ok(parsed)
    }
}

/// Expands enabled features for a package to determine which optional deps and child features are active.
fn expand_active_features(
    ver: &IndexVersion,
    use_default: bool,
    extra_features: &[String],
) -> (BTreeSet<String>, BTreeMap<String, Vec<String>>) {
    let optional_aliases: BTreeSet<&str> = ver
        .deps
        .iter()
        .filter(|d| d.optional)
        .map(|d| d.alias.as_str())
        .collect();
    let mut enabled_feats: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = Vec::new();
    if use_default && ver.features.contains_key("default") {
        queue.push("default".to_owned());
    }
    for f in extra_features {
        queue.push(f.clone());
    }

    let mut enabled_opt_deps: BTreeSet<String> = BTreeSet::new();
    let mut dep_extra_feats: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut weak_dep_feats: BTreeMap<String, Vec<String>> = BTreeMap::new();

    while let Some(feat) = queue.pop() {
        if !enabled_feats.insert(feat.clone()) {
            continue;
        }
        if optional_aliases.contains(feat.as_str()) {
            enabled_opt_deps.insert(feat.clone());
        }
        if let Some(items) = ver.features.get(&feat) {
            for rhs in items {
                if let Some(dep_name) = rhs.strip_prefix("dep:") {
                    enabled_opt_deps.insert(dep_name.to_owned());
                } else if let Some((dep_name, sub_feat)) = rhs.split_once("?/") {
                    weak_dep_feats
                        .entry(dep_name.to_owned())
                        .or_default()
                        .push(sub_feat.to_owned());
                } else if let Some((dep_name, sub_feat)) = rhs.split_once('/') {
                    if optional_aliases.contains(dep_name) {
                        enabled_opt_deps.insert(dep_name.to_owned());
                    }
                    dep_extra_feats
                        .entry(dep_name.to_owned())
                        .or_default()
                        .push(sub_feat.to_owned());
                } else {
                    if optional_aliases.contains(rhs.as_str()) {
                        enabled_opt_deps.insert(rhs.clone());
                    }
                    if !enabled_feats.contains(rhs) {
                        queue.push(rhs.clone());
                    }
                }
            }
        }
    }

    for (dep_name, feats) in weak_dep_feats {
        if enabled_opt_deps.contains(&dep_name)
            || ver
                .deps
                .iter()
                .any(|d| !d.optional && d.alias == dep_name)
        {
            dep_extra_feats.entry(dep_name).or_default().extend(feats);
        }
    }

    (enabled_opt_deps, dep_extra_feats)
}

/// Resolves a complete Cargo.lock v3 graph using only the crates.io sparse index (zero `cargo`, zero `rustc`).
fn resolve_cargo_lock(
    spec: &CrateSpec,
    include_root_dev: bool,
    wrapper_root_name: Option<&str>,
    index: &SparseIndexCache,
) -> Result<String, String> {
    let root_versions = index.get(&spec.name)?;
    let root_rec = root_versions
        .iter()
        .find(|v| v.vers == spec.version)
        .cloned()
        .ok_or_else(|| {
            format!(
                "sparse index: exact version {}@{} not found",
                spec.name, spec.version
            )
        })?;

    // Map `(name, vers)` -> (IndexVersion, resolved dep `(name, vers)` edges).
    let mut pkgs: BTreeMap<(String, String), (IndexVersion, BTreeSet<(String, String)>)> =
        BTreeMap::new();
    // Already-selected versions per crate name (prefer reusing matching version to minimize duplicates).
    let mut selected_by_name: BTreeMap<String, Vec<IndexVersion>> = BTreeMap::new();
    // Track `(name, vers, default_features, sorted_extra_features)` states already expanded.
    let mut expanded_states: BTreeSet<(String, String, bool, Vec<String>)> = BTreeSet::new();

    let root_key = (root_rec.name.clone(), root_rec.vers.clone());
    selected_by_name
        .entry(root_rec.name.clone())
        .or_default()
        .push(root_rec.clone());
    pkgs.insert(root_key.clone(), (root_rec.clone(), BTreeSet::new()));

    let mut queue: Vec<(IndexVersion, bool, bool, Vec<String>)> =
        vec![(root_rec, true, true, Vec::new())];

    while let Some((pkg, is_root, use_default, mut extra_feats)) = queue.pop() {
        extra_feats.sort();
        extra_feats.dedup();
        let state_key = (pkg.name.clone(), pkg.vers.clone(), use_default, extra_feats.clone());
        if !expanded_states.insert(state_key) {
            continue;
        }
        let (enabled_opt_deps, dep_extra_feats) =
            expand_active_features(&pkg, use_default, &extra_feats);

        let pkg_key = (pkg.name.clone(), pkg.vers.clone());
        for dep in &pkg.deps {
            let include_kind = match dep.kind.as_str() {
                "normal" | "build" => true,
                "dev" => is_root && include_root_dev,
                _ => false,
            };
            if !include_kind {
                continue;
            }
            if dep.optional && !enabled_opt_deps.contains(&dep.alias) {
                continue;
            }

            // Pick an already-selected matching version if available, else highest non-yanked matching in index.
            let chosen = selected_by_name
                .get(&dep.package)
                .and_then(|existing| {
                    existing
                        .iter()
                        .filter(|v| semver_matches(&dep.req, &v.semver))
                        .max_by(|a, b| a.semver.cmp_ver(&b.semver))
                        .cloned()
                });
            let chosen = match chosen {
                Some(v) => v,
                None => {
                    let candidates = index.get(&dep.package)?;
                    let picked = candidates
                        .iter()
                        .filter(|v| !v.yanked && semver_matches(&dep.req, &v.semver))
                        .max_by(|a, b| a.semver.cmp_ver(&b.semver))
                        .or_else(|| {
                            candidates
                                .iter()
                                .filter(|v| semver_matches(&dep.req, &v.semver))
                                .max_by(|a, b| a.semver.cmp_ver(&b.semver))
                        })
                        .cloned()
                        .ok_or_else(|| {
                            format!(
                                "no matching package named `{}` satisfying `{}` (required by {}@{})",
                                dep.package, dep.req, pkg.name, pkg.vers
                            )
                        })?;
                    selected_by_name
                        .entry(picked.name.clone())
                        .or_default()
                        .push(picked.clone());
                    picked
                }
            };

            let dep_key = (chosen.name.clone(), chosen.vers.clone());
            if let Some((_, edges)) = pkgs.get_mut(&pkg_key) {
                edges.insert(dep_key.clone());
            }
            if !pkgs.contains_key(&dep_key) {
                if pkgs.len() >= MAX_LOCK_PACKAGES {
                    return Err(format!(
                        "dependency graph for {}@{} exceeded {MAX_LOCK_PACKAGES} packages",
                        spec.name, spec.version
                    ));
                }
                pkgs.insert(dep_key, (chosen.clone(), BTreeSet::new()));
            }
            let mut child_feats = dep.features.clone();
            if let Some(from_parent) = dep_extra_feats.get(&dep.alias) {
                child_feats.extend(from_parent.iter().cloned());
            }
            queue.push((chosen, false, dep.default_features, child_feats));
        }
    }

    // Count how many distinct versions exist per crate name to format Cargo.lock `dependencies` entries.
    let mut name_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (name, _) in pkgs.keys() {
        *name_counts.entry(name.clone()).or_insert(0) += 1;
    }

    let format_dep_ref = |name: &str, vers: &str| -> String {
        if name_counts.get(name).copied().unwrap_or(0) > 1 {
            format!("{name} {vers}")
        } else {
            name.to_owned()
        }
    };

    let mut lock = String::from("# Generated by blaze scripts/corpus (sparse-index resolver)\nversion = 3\n");
    if let Some(wrapper) = wrapper_root_name {
        push_line(&mut lock, format_args!(""));
        push_line(&mut lock, format_args!("[[package]]"));
        push_line(&mut lock, format_args!("name = \"{wrapper}\""));
        push_line(&mut lock, format_args!("version = \"0.0.0\""));
        push_line(&mut lock, format_args!("dependencies = ["));
        push_line(
            &mut lock,
            format_args!(" \"{}\",", format_dep_ref(&spec.name, &spec.version)),
        );
        push_line(&mut lock, format_args!("]"));
    }

    for ((name, vers), (rec, edges)) in &pkgs {
        let is_unpacked_root = wrapper_root_name.is_none() && name == &spec.name && vers == &spec.version;
        push_line(&mut lock, format_args!(""));
        push_line(&mut lock, format_args!("[[package]]"));
        push_line(&mut lock, format_args!("name = \"{name}\""));
        push_line(&mut lock, format_args!("version = \"{vers}\""));
        if !is_unpacked_root {
            push_line(
                &mut lock,
                format_args!("source = \"registry+https://github.com/rust-lang/crates.io-index\""),
            );
            if !rec.cksum.is_empty() {
                push_line(&mut lock, format_args!("checksum = \"{}\"", rec.cksum));
            }
        }
        if !edges.is_empty() {
            let mut dep_lines: Vec<String> = edges
                .iter()
                .map(|(dn, dv)| format_dep_ref(dn, dv))
                .collect();
            dep_lines.sort();
            dep_lines.dedup();
            push_line(&mut lock, format_args!("dependencies = ["));
            for dl in dep_lines {
                push_line(&mut lock, format_args!(" \"{dl}\","));
            }
            push_line(&mut lock, format_args!("]"));
        }
    }
    Ok(lock)
}

/// Result of stripping dev-dependencies and extra test/bench/example targets for `--kind check`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct StrippedManifest {
    manifest: String,
    extra_paths: Vec<String>,
}

/// Extracts the quoted string value from a simple `path = "..."` TOML line inside a stripped target table.
fn extract_toml_path_value(trimmed_line: &str) -> Option<String> {
    let rest = trimmed_line.strip_prefix("path")?;
    let rest = rest.trim_start();
    let rest = rest.strip_prefix('=')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    let value = rest[..end].trim();
    if value.is_empty() {
        None
    } else {
        Some(value.to_owned())
    }
}

/// Strips `[dev-dependencies]`, `[target.*.dev-dependencies]`, `[[bench]]`, `[[test]]`, and
/// `[[example]]` sections from an unpacked crate's `Cargo.toml` when running `--kind check`,
/// forces `autotests = false` / `autoexamples = false` / `autobenches = false` in `[package]`,
/// and records any explicit `path = "..."` entries from stripped target sections so those files
/// can also be removed from the temporary check workspace (preventing ownerless-body failures).
fn strip_dev_and_extra_targets_from_toml(toml_text: &str) -> StrippedManifest {
    let mut out = String::with_capacity(toml_text.len() + 64);
    let mut extra_paths = Vec::new();
    let mut skip_section = false;
    let mut skip_is_extra_target = false;
    let mut in_package = false;
    let mut saw_autotests = false;
    let mut saw_autoexamples = false;
    let mut saw_autobenches = false;

    let flush_package_auto_flags =
        |buf: &mut String, saw_t: bool, saw_e: bool, saw_b: bool| {
            if !saw_t {
                buf.push_str("autotests = false\n");
            }
            if !saw_e {
                buf.push_str("autoexamples = false\n");
            }
            if !saw_b {
                buf.push_str("autobenches = false\n");
            }
        };

    for raw_line in toml_text.lines() {
        let trimmed = raw_line.trim();
        if trimmed.starts_with('[') && !trimmed.starts_with("[#") {
            if in_package {
                flush_package_auto_flags(&mut out, saw_autotests, saw_autoexamples, saw_autobenches);
                in_package = false;
            }
            let header = trimmed.split('#').next().unwrap_or(trimmed).trim();
            let inner = header
                .trim_start_matches('[')
                .trim_end_matches(']')
                .trim();
            let is_array = header.starts_with("[[");
            in_package = !is_array && inner == "package";
            skip_is_extra_target = is_array && matches!(inner, "bench" | "test" | "example");
            skip_section = skip_is_extra_target
                || inner == "dev-dependencies"
                || inner.starts_with("dev-dependencies.")
                || inner.ends_with(".dev-dependencies")
                || inner.contains(".dev-dependencies.");
        }
        if skip_section {
            if skip_is_extra_target
                && let Some(p) = extract_toml_path_value(trimmed)
            {
                extra_paths.push(p);
            }
            continue;
        }
        if in_package {
            if let Some(key) = trimmed.split('=').next().map(str::trim) {
                if key == "autotests" {
                    saw_autotests = true;
                    out.push_str("autotests = false\n");
                    continue;
                }
                if key == "autoexamples" {
                    saw_autoexamples = true;
                    out.push_str("autoexamples = false\n");
                    continue;
                }
                if key == "autobenches" {
                    saw_autobenches = true;
                    out.push_str("autobenches = false\n");
                    continue;
                }
            }
        }
        out.push_str(raw_line);
        out.push('\n');
    }
    if in_package {
        flush_package_auto_flags(&mut out, saw_autotests, saw_autoexamples, saw_autobenches);
    }
    StrippedManifest {
        manifest: out,
        extra_paths,
    }
}

/// Removes `tests/`, `benches/`, `examples/`, and any explicit non-`src/` extra target files from
/// a temporary unpacked crate workspace during `--kind check` so `blaze check` never flags stripped
/// test/bench/example targets as ownerless bodies (`EXIT=3`).
fn remove_extra_target_files_for_check(unpacked: &Path, extra_paths: &[String]) {
    for dir_name in ["tests", "benches", "examples"] {
        let dir = unpacked.join(dir_name);
        if dir.exists() && remove_tree_writable(&dir).is_err() {
            // Best-effort cleanup of stripped extra target directories.
        }
    }
    for rel in extra_paths {
        let p = Path::new(rel);
        if p.is_absolute() {
            continue;
        }
        let mut safe = true;
        let mut first_comp: Option<&std::ffi::OsStr> = None;
        for comp in p.components() {
            match comp {
                Component::Normal(part) => {
                    if first_comp.is_none() {
                        first_comp = Some(part);
                    }
                }
                Component::CurDir => {}
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                    safe = false;
                    break;
                }
            }
        }
        if !safe || first_comp.is_none() || first_comp == Some(std::ffi::OsStr::new("src")) {
            continue;
        }
        let target = unpacked.join(p);
        if target.is_file() && std::fs::remove_file(&target).is_err() {
            // Best-effort cleanup of explicit extra target file.
        }
    }
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || !b.is_ascii()
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || !b.is_ascii()
}

fn skip_line_comment(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 2;
    let mut depth = 1usize;
    while i + 1 < bytes.len() && depth > 0 {
        if bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    if depth > 0 { bytes.len() } else { i }
}

fn skip_quoted_string(bytes: &[u8], quote_pos: usize) -> usize {
    let mut i = quote_pos + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] == b'"' {
            return i + 1;
        }
        i += 1;
    }
    bytes.len()
}

fn try_skip_raw_string(bytes: &[u8], start: usize) -> Option<usize> {
    let r_pos = if bytes.get(start) == Some(&b'r') {
        start
    } else if matches!(bytes.get(start), Some(&b'b' | &b'c'))
        && bytes.get(start + 1) == Some(&b'r')
    {
        start + 1
    } else {
        return None;
    };
    let mut j = r_pos + 1;
    let mut hashes = 0usize;
    while bytes.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    if bytes.get(j) != Some(&b'"') {
        return None;
    }
    j += 1;
    while j < bytes.len() {
        if bytes[j] == b'"' {
            let mut k = j + 1;
            let mut matched = 0usize;
            while matched < hashes && bytes.get(k) == Some(&b'#') {
                matched += 1;
                k += 1;
            }
            if matched == hashes {
                return Some(k);
            }
        }
        j += 1;
    }
    Some(bytes.len())
}

fn try_skip_char_literal(src: &str, quote_pos: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let next = *bytes.get(quote_pos + 1)?;
    if next == b'\\' {
        let mut i = quote_pos + 2;
        if i >= bytes.len() {
            return None;
        }
        i += 1;
        while i < bytes.len() && bytes[i] != b'\'' && bytes[i] != b'\n' {
            i += 1;
        }
        if bytes.get(i) == Some(&b'\'') {
            return Some(i + 1);
        }
        return None;
    }
    if next == b'\'' || next == b'\n' {
        return None;
    }
    let ch = src[quote_pos + 1..].chars().next()?;
    let end = quote_pos + 1 + ch.len_utf8();
    if bytes.get(end) == Some(&b'\'') {
        Some(end + 1)
    } else {
        None
    }
}

/// If `pos` starts a comment, string, raw string, byte/c string, or char literal, returns its end index.
fn try_skip_non_code(src: &str, pos: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let b = *bytes.get(pos)?;
    if b == b'/' && bytes.get(pos + 1) == Some(&b'/') {
        return Some(skip_line_comment(bytes, pos + 2));
    }
    if b == b'/' && bytes.get(pos + 1) == Some(&b'*') {
        return Some(skip_block_comment(bytes, pos));
    }
    if b == b'"' {
        return Some(skip_quoted_string(bytes, pos));
    }
    let prev_ident = pos > 0 && is_ident_continue(bytes[pos - 1]);
    if !prev_ident {
        if let Some(end) = try_skip_raw_string(bytes, pos) {
            return Some(end);
        }
        if matches!(b, b'b' | b'c') && bytes.get(pos + 1) == Some(&b'"') {
            return Some(skip_quoted_string(bytes, pos + 1));
        }
        if b == b'b'
            && bytes.get(pos + 1) == Some(&b'\'')
            && let Some(end) = try_skip_char_literal(src, pos + 1)
        {
            return Some(end);
        }
    }
    if b == b'\''
        && let Some(end) = try_skip_char_literal(src, pos)
    {
        return Some(end);
    }
    None
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(bytes, i + 2);
        } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i = skip_block_comment(bytes, i);
        } else {
            break;
        }
    }
    i
}

fn find_matching_delim(src: &str, open_pos: usize, open: u8, close: u8) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(open_pos) != Some(&open) {
        return None;
    }
    let mut depth = 1usize;
    let mut i = open_pos + 1;
    while i < bytes.len() {
        if let Some(next) = try_skip_non_code(src, i) {
            i = next;
            continue;
        }
        if bytes[i] == open {
            depth += 1;
        } else if bytes[i] == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn scan_ident_end(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && is_ident_continue(bytes[i]) {
        i += 1;
    }
    i
}

/// Always-false cfg predicate used to neutralize `cfg(test)` and bare `#[test]` in `--kind check`
/// unpacked workspaces. Using an unset `feature = "..."` (rather than `any()`) ensures `blaze`'s
/// plan-time `engine_plan_cfg` treats `mod tests;` as `Unknown` (so external `src/.../tests.rs`
/// files remain owned as cfg-excluded `Outside::FileNotHeld` rather than `ownerless` `EXIT=3`)
/// while `Names`/`Expand` evaluate it to `false` in both `Target::Lib` and `Target::TestLib`.
const DISABLED_TEST_CFG_ATOM: &str = "feature = \"__blaze_corpus_disabled_test\"";

/// Rewrites bare `test` cfg predicate atoms to [`DISABLED_TEST_CFG_ATOM`] inside a `cfg(...)` /
/// `cfg!(...)` predicate, preserving comments, string literals, `feature = "test"`, `test_debug`,
/// `foo::test`, and `$test`.
fn rewrite_cfg_predicate(pred: &str) -> String {
    let bytes = pred.as_bytes();
    let mut out = String::with_capacity(pred.len() + 32);
    let mut i = 0usize;
    let mut prev_sig: Option<u8> = None;

    while i < bytes.len() {
        if let Some(end) = try_skip_non_code(pred, i) {
            out.push_str(&pred[i..end]);
            if !bytes[i].is_ascii_whitespace() && !(bytes[i] == b'/' && matches!(bytes.get(i + 1), Some(&b'/' | &b'*'))) {
                prev_sig = Some(b'"');
            }
            i = end;
            continue;
        }
        if bytes[i].is_ascii_whitespace() {
            out.push(char::from(bytes[i]));
            i += 1;
            continue;
        }
        // Preserve raw identifiers like `r#test` verbatim.
        if bytes[i] == b'r'
            && bytes.get(i + 1) == Some(&b'#')
            && bytes.get(i + 2).is_some_and(|&b| is_ident_start(b))
        {
            let end = scan_ident_end(bytes, i + 2);
            out.push_str(&pred[i..end]);
            prev_sig = Some(b'a');
            i = end;
            continue;
        }
        if is_ident_start(bytes[i]) {
            let end = scan_ident_end(bytes, i);
            let ident = &pred[i..end];
            if ident == "test"
                && !matches!(prev_sig, Some(b':' | b'=' | b'$' | b'.'))
            {
                let after = skip_ws_and_comments(bytes, end);
                let next_b = bytes.get(after).copied();
                if !matches!(next_b, Some(b'=' | b'(' | b':')) {
                    out.push_str(DISABLED_TEST_CFG_ATOM);
                    prev_sig = Some(b'"');
                    i = end;
                    continue;
                }
            }
            out.push_str(ident);
            prev_sig = Some(b'a');
            i = end;
            continue;
        }
        if let Some(ch) = pred[i..].chars().next() {
            out.push(ch);
            if ch.is_ascii() {
                prev_sig = Some(bytes[i]);
            }
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

/// Rewrites `cfg_attr(<pred>, <attr...>)` inner arguments: rewrites `<pred>` via
/// [`rewrite_cfg_predicate`], and also disables nested `cfg(...)`, `cfg_attr(...)`, or bare `test`
/// in `<attr...>` (e.g. `#[cfg_attr(not(target_arch = "wasm32"), test)]`).
fn rewrite_cfg_attr_inner(inner: &str) -> String {
    let bytes = inner.as_bytes();
    let mut parts: Vec<(usize, usize)> = Vec::new();
    let mut seg_start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0usize;

    while i < bytes.len() {
        if let Some(end) = try_skip_non_code(inner, i) {
            i = end;
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b',' if paren == 0 && bracket == 0 && brace == 0 => {
                parts.push((seg_start, i));
                seg_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push((seg_start, bytes.len()));

    let mut out = String::with_capacity(inner.len() + 16);
    for (idx, &(s, e)) in parts.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let slice = &inner[s..e];
        if idx == 0 {
            out.push_str(&rewrite_cfg_predicate(slice));
        } else {
            out.push_str(&rewrite_nested_attr_item(slice));
        }
    }
    out
}

fn rewrite_nested_attr_item(item: &str) -> String {
    let bytes = item.as_bytes();
    let start = skip_ws_and_comments(bytes, 0);
    if start >= bytes.len() || !is_ident_start(bytes[start]) {
        return item.to_owned();
    }
    let ident_end = scan_ident_end(bytes, start);
    let ident = &item[start..ident_end];
    let after_ident = skip_ws_and_comments(bytes, ident_end);

    if ident == "test" && after_ident >= bytes.len() {
        let mut out = String::with_capacity(item.len() + DISABLED_TEST_CFG_ATOM.len() + 8);
        out.push_str(&item[..start]);
        out.push_str("cfg(");
        out.push_str(DISABLED_TEST_CFG_ATOM);
        out.push(')');
        out.push_str(&item[ident_end..]);
        return out;
    }
    if matches!(ident, "cfg" | "cfg_attr")
        && bytes.get(after_ident) == Some(&b'(')
        && let Some(close) = find_matching_delim(item, after_ident, b'(', b')')
    {
        let tail = skip_ws_and_comments(bytes, close + 1);
        if tail >= bytes.len() {
            let arg_inner = &item[after_ident + 1..close];
            let rewritten = if ident == "cfg" {
                rewrite_cfg_predicate(arg_inner)
            } else {
                rewrite_cfg_attr_inner(arg_inner)
            };
            let mut out = String::with_capacity(item.len() + 16);
            out.push_str(&item[..after_ident + 1]);
            out.push_str(&rewritten);
            out.push_str(&item[close..]);
            return out;
        }
    }
    item.to_owned()
}

/// Token-aware rewriter that disables `cfg(test)` predicates (`#[cfg(...)]`, `#![cfg(...)]`,
/// `#[cfg_attr(...)]`, `#![cfg_attr(...)]`, `cfg!(...)`) and standalone `#[test]` attributes in
/// temporary unpacked crate sources for `--kind check`.
///
/// Why: `blaze check` unconditionally checks `Target::TestLib`/`Target::TestBin` with `cfg(test)`
/// enabled (`engine_check.rs`, `blaze-unit-graph`) and has no `--lib` flag, while `--mode wrapper`
/// skips `BodyCheck` on dependencies. Neutralizing `test` -> `any()` in the unpacked temp copy
/// keeps 100% of real library/binary bodies checked while eliminating false dev-dep failures.
fn neutralize_cfg_test_in_rust_source(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len() + 32);
    let mut i = 0usize;

    while i < bytes.len() {
        if let Some(end) = try_skip_non_code(src, i) {
            out.push_str(&src[i..end]);
            i = end;
            continue;
        }

        // Preserve raw identifiers (`r#cfg`, `r#test`) verbatim.
        if bytes[i] == b'r'
            && bytes.get(i + 1) == Some(&b'#')
            && bytes.get(i + 2).is_some_and(|&b| is_ident_start(b))
        {
            let end = scan_ident_end(bytes, i + 2);
            out.push_str(&src[i..end]);
            i = end;
            continue;
        }

        // Handle attributes `#[...]` and `#![...]`.
        if bytes[i] == b'#' {
            let mut j = i + 1;
            let is_inner = bytes.get(j) == Some(&b'!');
            if is_inner {
                j += 1;
            }
            j = skip_ws_and_comments(bytes, j);
            if bytes.get(j) == Some(&b'[')
                && let Some(close_bracket) = find_matching_delim(src, j, b'[', b']')
            {
                let attr_inner = &src[j + 1..close_bracket];
                let inner_bytes = attr_inner.as_bytes();
                let name_start = skip_ws_and_comments(inner_bytes, 0);
                if name_start < inner_bytes.len() && is_ident_start(inner_bytes[name_start]) {
                    let name_end = scan_ident_end(inner_bytes, name_start);
                    let name = &attr_inner[name_start..name_end];
                    let after_name = skip_ws_and_comments(inner_bytes, name_end);

                    if !is_inner && name == "test" && after_name >= inner_bytes.len() {
                        out.push_str("#[cfg(");
                        out.push_str(DISABLED_TEST_CFG_ATOM);
                        out.push_str(")]");
                        i = close_bracket + 1;
                        continue;
                    }
                    if matches!(name, "cfg" | "cfg_attr")
                        && inner_bytes.get(after_name) == Some(&b'(')
                        && let Some(close_paren) =
                            find_matching_delim(attr_inner, after_name, b'(', b')')
                        && skip_ws_and_comments(inner_bytes, close_paren + 1) >= inner_bytes.len()
                    {
                        let arg_inner = &attr_inner[after_name + 1..close_paren];
                        let rewritten = if name == "cfg" {
                            rewrite_cfg_predicate(arg_inner)
                        } else {
                            rewrite_cfg_attr_inner(arg_inner)
                        };
                        out.push_str(&src[i..j + 1 + after_name + 1]);
                        out.push_str(&rewritten);
                        out.push_str(&attr_inner[close_paren..]);
                        out.push(']');
                        i = close_bracket + 1;
                        continue;
                    }
                }
                out.push_str(&src[i..=close_bracket]);
                i = close_bracket + 1;
                continue;
            }
        }

        // Handle `cfg!(...)` / `cfg![...]` / `cfg!{...}` macro expressions.
        if bytes[i] == b'c'
            && src[i..].starts_with("cfg")
            && (i == 0 || (!is_ident_continue(bytes[i - 1]) && bytes[i - 1] != b'.'))
            && bytes.get(i + 3).is_none_or(|&b| !is_ident_continue(b))
        {
            let bang_pos = skip_ws_and_comments(bytes, i + 3);
            if bytes.get(bang_pos) == Some(&b'!') {
                let delim_pos = skip_ws_and_comments(bytes, bang_pos + 1);
                let delims = match bytes.get(delim_pos).copied() {
                    Some(b'(') => Some((b'(', b')')),
                    Some(b'[') => Some((b'[', b']')),
                    Some(b'{') => Some((b'{', b'}')),
                    _ => None,
                };
                if let Some((open, close)) = delims
                    && let Some(close_pos) = find_matching_delim(src, delim_pos, open, close)
                {
                    let pred = &src[delim_pos + 1..close_pos];
                    let rewritten = rewrite_cfg_predicate(pred);
                    out.push_str(&src[i..delim_pos + 1]);
                    out.push_str(&rewritten);
                    out.push(char::from(close));
                    i = close_pos + 1;
                    continue;
                }
            }
        }

        if let Some(ch) = src[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

/// Applies [`neutralize_cfg_test_in_rust_source`] to all `.rs` files in a temporary unpacked crate
/// directory (skipping symlinks and `target/`).
fn neutralize_cfg_test_in_tree(root: &Path) -> Result<(), String> {
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = std::fs::read_dir(&dir)
            .map_err(|e| format!("failed to read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry =
                entry.map_err(|e| format!("dir entry error in {}: {e}", dir.display()))?;
            let path = entry.path();
            let meta = std::fs::symlink_metadata(&path)
                .map_err(|e| format!("stat failed on {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                if entry.file_name() != "target" && entry.file_name() != ".blaze" {
                    stack.push(path);
                }
            } else if meta.is_file()
                && path.extension().and_then(|e| e.to_str()) == Some("rs")
            {
                let Ok(orig) = std::fs::read_to_string(&path) else {
                    continue;
                };
                let rewritten = neutralize_cfg_test_in_rust_source(&orig);
                if rewritten != orig {
                    std::fs::write(&path, rewritten).map_err(|e| {
                        format!("failed to rewrite {}: {e}", path.display())
                    })?;
                }
            }
        }
    }
    Ok(())
}

/// Prepares the per-crate temp workspace strictly under `<root>/work/<name>-<version>`.
fn prepare_crate_workspace(
    spec: &CrateSpec,
    work_dir: &Path,
    kind: Kind,
    mode: Mode,
    offline: bool,
    index: &SparseIndexCache,
) -> Result<PathBuf, String> {
    if work_dir.exists() {
        remove_tree_writable(work_dir)
            .map_err(|e| format!("failed to clear {}: {e}", work_dir.display()))?;
    }
    std::fs::create_dir_all(work_dir)
        .map_err(|e| format!("failed to create {}: {e}", work_dir.display()))?;

    let effective_mode = match mode {
        Mode::Wrapper => Mode::Wrapper,
        Mode::Unpack => Mode::Unpack,
        Mode::Auto => Mode::Unpack,
    };

    match effective_mode {
        Mode::Wrapper => {
            let src_dir = work_dir.join("src");
            std::fs::create_dir_all(&src_dir)
                .map_err(|e| format!("failed to create {}: {e}", src_dir.display()))?;
            let manifest = format!(
                "[package]\nname = \"blaze-corpus-probe\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[dependencies]\n{} = \"={}\"\n",
                spec.name, spec.version
            );
            std::fs::write(work_dir.join("Cargo.toml"), manifest)
                .map_err(|e| format!("failed to write Cargo.toml: {e}"))?;
            let ident = crate_ident(&spec.name);
            let lib_rs = format!(
                "#![allow(unused_imports)]\nextern crate {ident} as _corpus_target;\npub fn _corpus_probe() {{}}\n"
            );
            std::fs::write(src_dir.join("lib.rs"), lib_rs)
                .map_err(|e| format!("failed to write src/lib.rs: {e}"))?;
            let lock = resolve_cargo_lock(spec, false, Some("blaze-corpus-probe"), index)?;
            std::fs::write(work_dir.join("Cargo.lock"), lock)
                .map_err(|e| format!("failed to write Cargo.lock: {e}"))?;
            Ok(work_dir.to_path_buf())
        }
        Mode::Unpack | Mode::Auto => {
            let tarball_path = match &spec.tarball {
                Some(cached) => cached.clone(),
                None => {
                    if offline {
                        return Err(format!(
                            "offline mode: no local tarball for {}-{}",
                            spec.name, spec.version
                        ));
                    }
                    let dl = work_dir.join(format!("{}-{}.crate", spec.name, spec.version));
                    let url = format!(
                        "https://static.crates.io/crates/{}/{}-{}.crate",
                        spec.name, spec.name, spec.version
                    );
                    let dl_str = dl.to_string_lossy().into_owned();
                    let ran = run_within(
                        &[
                            "curl",
                            "-fsSL",
                            "--max-time",
                            "30",
                            "-A",
                            USER_AGENT,
                            "-o",
                            &dl_str,
                            &url,
                        ],
                        work_dir,
                        CURL_TIMEOUT,
                    )?
                    .ok_or_else(|| format!("download timed out for {url}"))?;
                    if ran.status != 0 {
                        return Err(format!(
                            "failed to download {url} (exit {}): {}",
                            ran.status,
                            ran.err().trim()
                        ));
                    }
                    dl
                }
            };
            let tb_str = tarball_path.to_string_lossy().into_owned();
            let wd_str = work_dir.to_string_lossy().into_owned();
            let ran = run_within(
                &["tar", "-xzf", &tb_str, "-C", &wd_str],
                work_dir,
                TAR_TIMEOUT,
            )?
            .ok_or_else(|| format!("tar extraction timed out for {}", tarball_path.display()))?;
            if ran.status != 0 {
                return Err(format!(
                    "tar extraction failed for {} (exit {}): {}",
                    tarball_path.display(),
                    ran.status,
                    ran.err().trim()
                ));
            }
            let unpacked = work_dir.join(format!("{}-{}", spec.name, spec.version));
            let manifest_path = unpacked.join("Cargo.toml");
            if !manifest_path.is_file() {
                return Err(format!(
                    "unpacked tarball missing Cargo.toml at {}",
                    unpacked.display()
                ));
            }
            if kind == Kind::Check {
                let raw_toml = std::fs::read_to_string(&manifest_path)
                    .map_err(|e| format!("failed to read {}: {e}", manifest_path.display()))?;
                let stripped = strip_dev_and_extra_targets_from_toml(&raw_toml);
                std::fs::write(&manifest_path, &stripped.manifest)
                    .map_err(|e| format!("failed to write {}: {e}", manifest_path.display()))?;
                remove_extra_target_files_for_check(&unpacked, &stripped.extra_paths);
                neutralize_cfg_test_in_tree(&unpacked)?;
            }
            let lock = resolve_cargo_lock(spec, kind == Kind::Test, None, index)?;
            std::fs::write(unpacked.join("Cargo.lock"), lock)
                .map_err(|e| format!("failed to write Cargo.lock: {e}"))?;
            Ok(unpacked)
        }
    }
}

/// Live outcome counters for periodic Top-N progress summaries.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct RunningCounts {
    done: usize,
    ok: usize,
    compile_err: usize,
    timeout: usize,
    crash_signal: usize,
    fetch_err: usize,
    skipped_platform: usize,
}

impl RunningCounts {
    fn from_results(results: &[CrateResult]) -> RunningCounts {
        let mut counts = RunningCounts::default();
        for r in results {
            counts.record(r.status);
        }
        counts
    }

    fn record(&mut self, status: Status) {
        self.done += 1;
        match status {
            Status::Ok => self.ok += 1,
            Status::CompileErr => self.compile_err += 1,
            Status::Timeout => self.timeout += 1,
            Status::CrashSignal => self.crash_signal += 1,
            Status::FetchErr => self.fetch_err += 1,
            Status::SkippedPlatform => self.skipped_platform += 1,
        }
    }
}

fn format_compact_bytes(bytes: u64) -> String {
    if bytes >= GIB_BYTES {
        let gib10 = (u128::from(bytes) * 10 + u128::from(GIB_BYTES) / 2) / u128::from(GIB_BYTES);
        format!("{}.{}GiB", gib10 / 10, gib10 % 10)
    } else {
        let mib10 = (u128::from(bytes) * 10 + u128::from(MIB_BYTES) / 2) / u128::from(MIB_BYTES);
        format!("{}.{}MiB", mib10 / 10, mib10 % 10)
    }
}

/// Formats a crisp periodic summary line emitted every 25 crates (e.g. `[250/1000] ok=198 err=34 timeout=18 tmpfs=4.2GiB`).
fn format_progress_summary(
    done: usize,
    total: usize,
    counts: &RunningCounts,
    tmpfs_bytes: u64,
) -> String {
    let mut line = format!(
        "[{done}/{total}] ok={} err={} timeout={}",
        counts.ok, counts.compile_err, counts.timeout
    );
    if counts.crash_signal > 0 && write!(line, " crash={}", counts.crash_signal).is_err() {
        // String fmt::Write is infallible.
    }
    if counts.fetch_err > 0 && write!(line, " fetch={}", counts.fetch_err).is_err() {
        // String fmt::Write is infallible.
    }
    if counts.skipped_platform > 0 && write!(line, " skip={}", counts.skipped_platform).is_err() {
        // String fmt::Write is infallible.
    }
    if write!(line, " tmpfs={}", format_compact_bytes(tmpfs_bytes)).is_err() {
        // String fmt::Write is infallible.
    }
    line
}

/// Shared state tracking tmpfs budget, peak usage, GC runs, live counts, and checkpoint appending.
struct RunnerState {
    checkpoint_path: PathBuf,
    root: PathBuf,
    max_tmpfs_bytes: u64,
    peak_tmpfs_bytes: u64,
    gc_runs: u32,
    completed_since_check: usize,
    counts: RunningCounts,
    halted_reason: Option<String>,
}

/// Checks current tmpfs usage; if above `max_tmpfs_bytes`, runs `blaze gc` once across all store
/// shards and halts if still over budget.
fn check_tmpfs_budget(
    state: &Mutex<RunnerState>,
    halted: &AtomicBool,
    blaze_bin: &str,
    shard_envs: &[Vec<(&str, OsString)>],
    logs_dir: &Path,
    force: bool,
) {
    let mut guard = state
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.completed_since_check += 1;
    if !force && guard.completed_since_check < TMPFS_CHECK_INTERVAL_CRATES {
        return;
    }
    guard.completed_since_check = 0;
    let used = dir_size_bytes(&guard.root);
    if used > guard.peak_tmpfs_bytes {
        guard.peak_tmpfs_bytes = used;
    }
    if used < guard.max_tmpfs_bytes {
        return;
    }

    write_stderr(&format!(
        "{SCRIPT}: tmpfs usage {} reached limit {}; running `blaze gc` across {} shard(s)...\n",
        format_mib_gib(used),
        format_mib_gib(guard.max_tmpfs_bytes),
        shard_envs.len()
    ));
    let argv = vec![blaze_bin.to_owned(), "gc".to_owned()];
    for (shard_idx, env) in shard_envs.iter().enumerate() {
        let gc_log = logs_dir.join(format!("gc-shard-{shard_idx}"));
        if let Err(err) = child::run_logged(&argv, &guard.root, env, &gc_log, GC_TIMEOUT) {
            write_stderr(&format!(
                "{SCRIPT}: warning: `blaze gc` (shard {shard_idx}) failed: {err}\n"
            ));
        }
        for ext in ["out", "err"] {
            let p = gc_log.with_extension(ext);
            if p.exists() && std::fs::remove_file(&p).is_err() {
                // Best-effort log cleanup.
            }
        }
    }
    guard.gc_runs += 1;

    let after = dir_size_bytes(&guard.root);
    if after > guard.peak_tmpfs_bytes {
        guard.peak_tmpfs_bytes = after;
    }
    if after >= guard.max_tmpfs_bytes {
        let msg = format!(
            "tmpfs budget exceeded after gc: {} >= {}",
            format_mib_gib(after),
            format_mib_gib(guard.max_tmpfs_bytes)
        );
        write_stderr(&format!("{SCRIPT}: halting run: {msg}\n"));
        guard.halted_reason = Some(msg);
        halted.store(true, Ordering::Relaxed);
    }
}

fn format_mib_gib(bytes: u64) -> String {
    if bytes >= GIB_BYTES {
        let gib100 = (u128::from(bytes) * 100 + u128::from(GIB_BYTES) / 2) / u128::from(GIB_BYTES);
        format!("{}.{:02} GiB", gib100 / 100, gib100 % 100)
    } else {
        let mib10 = (u128::from(bytes) * 10 + u128::from(MIB_BYTES) / 2) / u128::from(MIB_BYTES);
        format!("{}.{} MiB", mib10 / 10, mib10 % 10)
    }
}

fn format_pct1(num: usize, den: usize) -> String {
    if den == 0 {
        return "0.0%".to_owned();
    }
    let scaled = (u128::try_from(num).unwrap_or(0) * 1000 + u128::try_from(den).unwrap_or(1) / 2)
        / u128::try_from(den).unwrap_or(1);
    format!("{}.{}%", scaled / 10, scaled % 10)
}

fn format_mib_per_crate(peak_bytes: u64, crates: usize) -> String {
    if crates == 0 {
        return "0.00 MiB/crate".to_owned();
    }
    let denom = u128::from(MIB_BYTES) * u128::try_from(crates).unwrap_or(1);
    let scaled = (u128::from(peak_bytes) * 100 + denom / 2) / denom;
    format!("{}.{:02} MiB/crate", scaled / 100, scaled % 100)
}

/// Runs one crate inside `<root>/work/<name>-<version>`, records its result, and removes its
/// temp workspace and log files immediately.
fn run_one_crate(
    spec: &CrateSpec,
    args: &Args,
    work_root: &Path,
    logs_dir: &Path,
    child_env: &[(&str, OsString)],
    index: &SparseIndexCache,
) -> CrateResult {
    let safe_dir_name = format!(
        "{}-{}",
        spec.name.replace('/', "_"),
        spec.version.replace('/', "_")
    );
    let crate_work = work_root.join(&safe_dir_name);
    let log_stem = logs_dir.join(&safe_dir_name);
    let started = Instant::now();

    let project_dir =
        match prepare_crate_workspace(spec, &crate_work, args.kind, args.mode, args.offline, index) {
            Ok(dir) => dir,
            Err(err) => {
                if let Err(rm_err) = remove_tree_writable(&crate_work) {
                    write_stderr(&format!(
                        "{SCRIPT}: warning: failed to remove {}: {rm_err}\n",
                        crate_work.display()
                    ));
                }
                let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                let first_error = truncate_chars(&collapse_whitespace(&err), MAX_FIRST_ERROR_CHARS);
                let status = if is_fetch_error(&first_error.to_ascii_lowercase()) {
                    Status::FetchErr
                } else {
                    Status::CompileErr
                };
                let signature = normalize_signature(status, -1, &first_error, args.timeout_secs);
                return CrateResult {
                    name: spec.name.clone(),
                    version: spec.version.clone(),
                    status,
                    exit_code: -1,
                    wall_ms,
                    rss_bytes: 0,
                    first_error,
                    signature,
                };
            }
        };

    let mut argv = vec![
        args.blaze.clone(),
        args.kind.as_str().to_owned(),
        "--workers".to_owned(),
        args.blaze_workers.to_string(),
    ];
    if args.offline {
        argv.push("--offline".to_owned());
    }
    let limit = Duration::from_secs(args.timeout_secs);
    let ended = child::run_logged(&argv, &project_dir, child_env, &log_stem, limit);

    let out_path = log_stem.with_extension("out");
    let err_path = log_stem.with_extension("err");
    let stderr_text = read_text_lossy(&err_path).unwrap_or_default();
    let stdout_text = read_text_lossy(&out_path).unwrap_or_default();

    // Immediately clean up the crate's workspace and temp log files (bounded tmpfs!).
    if let Err(rm_err) = remove_tree_writable(&crate_work) {
        write_stderr(&format!(
            "{SCRIPT}: warning: failed to remove {}: {rm_err}\n",
            crate_work.display()
        ));
    }
    if out_path.exists() && std::fs::remove_file(&out_path).is_err() {
        // Best-effort temp log cleanup.
    }
    if err_path.exists() && std::fs::remove_file(&err_path).is_err() {
        // Best-effort temp log cleanup.
    }

    match ended {
        Ok(outcome) => {
            let (wall_ms, rss_bytes) = match outcome {
                Ended::Exited(m) => (m.wall_ns / 1_000_000, m.rss_bytes),
                Ended::TimedOut { after } => {
                    (u64::try_from(after.as_millis()).unwrap_or(args.timeout_secs * 1000), 0)
                }
            };
            let mut combined = String::with_capacity(stderr_text.len() + stdout_text.len() + 2);
            combined.push_str(&stderr_text);
            if !combined.ends_with('\n') && !combined.is_empty() {
                combined.push('\n');
            }
            combined.push_str(&stdout_text);

            let first_error = if matches!(outcome, Ended::Exited(m) if m.status == 0) {
                String::new()
            } else if matches!(outcome, Ended::TimedOut { .. }) {
                let tail = extract_first_error(&combined);
                if tail.is_empty() {
                    format!("timed out after {}s", args.timeout_secs)
                } else {
                    truncate_chars(
                        &format!("timed out after {}s (last: {tail})", args.timeout_secs),
                        MAX_FIRST_ERROR_CHARS,
                    )
                }
            } else {
                extract_first_error(&combined)
            };
            let (status, exit_code) = classify_status(outcome, &combined, &first_error);
            let signature = normalize_signature(status, exit_code, &first_error, args.timeout_secs);
            CrateResult {
                name: spec.name.clone(),
                version: spec.version.clone(),
                status,
                exit_code,
                wall_ms,
                rss_bytes,
                first_error,
                signature,
            }
        }
        Err(spawn_err) => {
            let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
            let first_error = truncate_chars(&collapse_whitespace(&spawn_err), MAX_FIRST_ERROR_CHARS);
            let signature = normalize_signature(Status::CrashSignal, -1, &first_error, args.timeout_secs);
            CrateResult {
                name: spec.name.clone(),
                version: spec.version.clone(),
                status: Status::CrashSignal,
                exit_code: -1,
                wall_ms,
                rss_bytes: 0,
                first_error,
                signature,
            }
        }
    }
}

/// One aggregated Pareto failure cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FailureCluster {
    signature: String,
    status: Status,
    count: usize,
    examples: Vec<String>,
    sample_error: String,
}

fn build_pareto_clusters(results: &[CrateResult]) -> Vec<FailureCluster> {
    let mut grouped: BTreeMap<String, FailureCluster> = BTreeMap::new();
    for r in results {
        if !r.status.is_failure() {
            continue;
        }
        let key = r.signature.clone();
        let entry = grouped.entry(key).or_insert_with(|| FailureCluster {
            signature: r.signature.clone(),
            status: r.status,
            count: 0,
            examples: Vec::new(),
            sample_error: r.first_error.clone(),
        });
        entry.count += 1;
        if entry.examples.len() < 5 {
            entry.examples.push(format!("{}@{}", r.name, r.version));
        }
    }
    let mut clusters: Vec<FailureCluster> = grouped.into_values().collect();
    clusters.sort_by(|a, b| b.count.cmp(&a.count).then_with(|| a.signature.cmp(&b.signature)));
    clusters
}

fn escape_md_cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ").replace('\r', "")
}

/// Summary metadata for the Pareto Markdown report.
struct ReportMeta {
    blaze_version: String,
    source: Source,
    kind: Kind,
    mode: Mode,
    jobs: usize,
    blaze_workers: usize,
    store_shards: usize,
    timeout_secs: u64,
    total_target: usize,
    resumed_count: usize,
    total_wall_ms: u64,
    peak_tmpfs_bytes: u64,
    gc_runs: u32,
    halted_reason: Option<String>,
}

fn render_pareto_report(results: &[CrateResult], meta: &ReportMeta) -> String {
    let mut out = String::new();
    let total = results.len();
    let count_of = |st: Status| results.iter().filter(|r| r.status == st).count();
    let ok = count_of(Status::Ok);
    let compile_err = count_of(Status::CompileErr);
    let crash_signal = count_of(Status::CrashSignal);
    let timeout = count_of(Status::Timeout);
    let fetch_err = count_of(Status::FetchErr);
    let skipped_platform = count_of(Status::SkippedPlatform);
    let total_failures = compile_err + crash_signal + timeout + fetch_err;

    let mut walls: Vec<u64> = results.iter().map(|r| r.wall_ms).collect();
    walls.sort_unstable();
    let median_ms = walls.get(walls.len() / 2).copied().unwrap_or(0);
    let p95_idx = if walls.is_empty() {
        0
    } else {
        (walls.len() * 95) / 100
    };
    let p95_ms = walls.get(p95_idx.min(walls.len().saturating_sub(1))).copied().unwrap_or(0);
    let max_ms = walls.last().copied().unwrap_or(0);

    push_line(&mut out, format_args!("# Blaze Crates.io Corpus Report"));
    push_line(&mut out, format_args!(""));
    push_line(
        &mut out,
        format_args!(
            "- **Timestamp (UTC):** {}",
            utc_now()
        ),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Blaze:** `{}`",
            meta.blaze_version.trim()
        ),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Host:** `{}-{}` ({} logical cores) · **Jobs:** {} × `--workers {}` · **Store Shards:** {} · **Timeout:** {}s",
            std::env::consts::OS,
            std::env::consts::ARCH,
            host_cores(),
            meta.jobs,
            meta.blaze_workers,
            meta.store_shards,
            meta.timeout_secs
        ),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Run:** source=`{}` kind=`{}` mode=`{}` · **Crates:** {}/{} completed ({} resumed from checkpoint)",
            meta.source.as_str(),
            meta.kind.as_str(),
            meta.mode.as_str(),
            total,
            meta.total_target,
            meta.resumed_count
        ),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Wall Time:** {}.{:01}s (median {} ms · p95 {} ms · max {} ms)",
            meta.total_wall_ms / 1000,
            (meta.total_wall_ms % 1000) / 100,
            median_ms,
            p95_ms,
            max_ms
        ),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Peak `tmpfs` Footprint:** {} ({}) · **GC runs:** {}",
            format_mib_gib(meta.peak_tmpfs_bytes),
            format_mib_per_crate(meta.peak_tmpfs_bytes, total),
            meta.gc_runs
        ),
    );
    if let Some(reason) = &meta.halted_reason {
        push_line(&mut out, format_args!("- **Halt Reason:** {reason}"));
    }

    push_line(&mut out, format_args!(""));
    push_line(&mut out, format_args!("## Outcome Breakdown"));
    push_line(&mut out, format_args!(""));
    push_line(&mut out, format_args!("| Status | Count | Share |"));
    push_line(&mut out, format_args!("|---|---:|---:|"));
    for (label, count) in [
        ("ok", ok),
        ("compile_err", compile_err),
        ("crash_signal", crash_signal),
        ("timeout", timeout),
        ("fetch_err", fetch_err),
        ("skipped_platform", skipped_platform),
    ] {
        push_line(
            &mut out,
            format_args!("| `{label}` | {count} | {} |", format_pct1(count, total)),
        );
    }

    let clusters = build_pareto_clusters(results);
    push_line(&mut out, format_args!(""));
    push_line(
        &mut out,
        format_args!(
            "## Pareto Failure Cluster Leaderboard ({} unique clusters across {} failures)",
            clusters.len(),
            total_failures
        ),
    );
    push_line(&mut out, format_args!(""));
    if clusters.is_empty() {
        push_line(&mut out, format_args!("No failures recorded."));
    } else {
        push_line(
            &mut out,
            format_args!("| Rank | Crates | % Fails | Cum % | Status | Failure Signature | Example Crates | Sample Exact Error |"),
        );
        push_line(
            &mut out,
            format_args!("|---:|---:|---:|---:|---|---|---|---|"),
        );
        let mut cum = 0usize;
        for (idx, cl) in clusters.iter().take(25).enumerate() {
            cum += cl.count;
            push_line(
                &mut out,
                format_args!(
                    "| {} | {} | {} | {} | `{}` | `{}` | {} | `{}` |",
                    idx + 1,
                    cl.count,
                    format_pct1(cl.count, total_failures),
                    format_pct1(cum, total_failures),
                    cl.status.as_str(),
                    escape_md_cell(&cl.signature),
                    escape_md_cell(&cl.examples.join(", ")),
                    escape_md_cell(&truncate_chars(&cl.sample_error, 120))
                ),
            );
        }
    }

    let passing: Vec<String> = results
        .iter()
        .filter(|r| r.status == Status::Ok)
        .map(|r| format!("{}@{}", r.name, r.version))
        .collect();
    if !passing.is_empty() {
        push_line(&mut out, format_args!(""));
        push_line(
            &mut out,
            format_args!("## Passing Crates ({})", passing.len()),
        );
        push_line(&mut out, format_args!(""));
        push_line(&mut out, format_args!("{}", passing.join(", ")));
    }

    out
}

fn query_blaze_version(blaze_bin: &str) -> String {
    match run_within(&[blaze_bin, "--version"], Path::new("/"), VERSION_TIMEOUT) {
        Ok(Some(ran)) if ran.status == 0 => {
            let line = ran.out().lines().next().unwrap_or("").trim().to_owned();
            if line.is_empty() {
                blaze_bin.to_owned()
            } else {
                line
            }
        }
        _ => blaze_bin.to_owned(),
    }
}

fn warm_one_shard(
    blaze_bin: &str,
    warm_workers: usize,
    work_root: &Path,
    logs_dir: &Path,
    shard_idx: usize,
    child_env: &[(&str, OsString)],
) -> Result<u64, String> {
    let warm_log = logs_dir.join(format!("warm-toolchain-shard-{shard_idx}"));
    let warm_dir = work_root.join(format!("_warmup-shard-{shard_idx}"));
    let warm_src = warm_dir.join("src");
    let setup_ok = std::fs::create_dir_all(&warm_src).is_ok()
        && std::fs::write(
            warm_dir.join("Cargo.toml"),
            "[package]\nname = \"blaze-corpus-warmup\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
        )
        .is_ok()
        && std::fs::write(warm_dir.join("build.rs"), "fn main() {}\n").is_ok()
        && std::fs::write(warm_src.join("lib.rs"), "pub fn _warm() -> usize { 0 }\n").is_ok();
    let result = if setup_ok {
        let warm_argv = vec![
            blaze_bin.to_owned(),
            "check".to_owned(),
            "--workers".to_owned(),
            warm_workers.to_string(),
        ];
        match child::run_logged(&warm_argv, &warm_dir, child_env, &warm_log, WARM_TIMEOUT) {
            Ok(Ended::Exited(m)) if m.status == 0 => Ok(m.wall_ns),
            Ok(other) => {
                let err_tail =
                    read_text_lossy(&warm_log.with_extension("err")).unwrap_or_default();
                Err(format!(
                    "ended with {other:?} ({})",
                    extract_first_error(&err_tail)
                ))
            }
            Err(e) => Err(format!("failed to run: {e}")),
        }
    } else {
        Err(format!("failed to prepare warmup dir {}", warm_dir.display()))
    };
    if warm_dir.exists()
        && let Err(e) = remove_tree_writable(&warm_dir)
    {
        write_stderr(&format!(
            "{SCRIPT}: warning: failed to remove {}: {e}\n",
            warm_dir.display()
        ));
    }
    for ext in ["out", "err"] {
        let p = warm_log.with_extension(ext);
        if p.exists() && std::fs::remove_file(&p).is_err() {
            // Best-effort log cleanup.
        }
    }
    result
}

fn run_corpus(args: &Args) {
    let root = match validate_tmpfs_root(&args.root) {
        Ok(p) => p,
        Err(e) => fail(SCRIPT, &e),
    };
    if let Err(e) = check_linux_tmpfs_mount(&root) {
        fail(SCRIPT, &e);
    }

    let host = match HostEnv::capture() {
        Ok(h) => h,
        Err(e) => fail(SCRIPT, &e),
    };

    let cargo_home = root.join("cargo-home");
    let work_root = root.join("work");
    let logs_dir = root.join("logs");
    let sparse_index_dir = root.join("sparse-index");
    for dir in [&root, &cargo_home, &work_root, &logs_dir, &sparse_index_dir] {
        if let Err(e) = std::fs::create_dir_all(dir) {
            fail(SCRIPT, &format!("failed to create {}: {e}", dir.display()));
        }
    }
    let sparse_index = SparseIndexCache::new(sparse_index_dir, args.offline);

    let toolchain_source = match prepare_shared_toolchain_source(&args.blaze, &host, &root) {
        Ok(p) => p,
        Err(e) => fail(SCRIPT, &e),
    };

    let specs = match args.source {
        Source::Harness => load_harness_crates(&args.harness_path, args.effective_limit()),
        Source::Top => {
            let limit = args.effective_limit().unwrap_or(DEFAULT_TOP_LIMIT);
            let default_cache = default_top_cache_path(&root, limit);
            let cache_path = args.list.as_deref().unwrap_or(default_cache.as_path());
            load_top_crates(limit, Some(cache_path))
        }
        Source::LocalCache => load_local_cache_crates(&args.local_cache, args.effective_limit()),
        Source::List => match &args.list {
            Some(path) => load_list_file(path, args.effective_limit()),
            None => Err("list path is required when source is list".to_owned()),
        },
    };
    let specs = match specs {
        Ok(s) if !s.is_empty() => s,
        Ok(_) => fail(SCRIPT, "crate list is empty"),
        Err(e) => fail(SCRIPT, &e),
    };

    let checkpoint_path = args.checkpoint_path(&root);
    let existing = match load_checkpoint(&checkpoint_path) {
        Ok(m) => m,
        Err(e) => fail(SCRIPT, &e),
    };

    let mut pending = Vec::new();
    let mut resumed_results = Vec::new();
    for spec in &specs {
        let key = (spec.name.clone(), spec.version.clone());
        if let Some(done) = existing.get(&key) {
            resumed_results.push(done.clone());
        } else {
            pending.push(spec.clone());
        }
    }

    let worker_count = args.jobs.clamp(1, pending.len().max(1));
    let shard_count = if pending.is_empty() {
        1
    } else {
        args.store_shards.min(worker_count).max(1)
    };
    let mut shard_envs: Vec<Vec<(&'static str, OsString)>> = Vec::with_capacity(shard_count);
    for shard_idx in 0..shard_count {
        let shard_home = shard_home_path(&root, shard_idx, shard_count);
        if let Err(e) = std::fs::create_dir_all(&shard_home) {
            fail(SCRIPT, &format!("failed to create {}: {e}", shard_home.display()));
        }
        if let Err(e) = seed_tmpfs_blaze_home(&toolchain_source, &shard_home) {
            fail(SCRIPT, &e);
        }
        shard_envs.push(host.child_env(&shard_home, &cargo_home));
    }

    let blaze_version = query_blaze_version(&args.blaze);

    write_stderr(&format!(
        "{SCRIPT}: {blaze_version} · source={} kind={} mode={} · {} total ({} resumed, {} pending) · jobs={}×workers={} · shards={} · root={}\n",
        args.source.as_str(),
        args.kind.as_str(),
        args.mode.as_str(),
        specs.len(),
        resumed_results.len(),
        pending.len(),
        args.jobs,
        args.blaze_workers,
        shard_count,
        root.display()
    ));

    let run_started = Instant::now();

    // Warm stdlib/toolchain records AND native build-script sysroot once per shard before
    // fanning out N workers by checking a tiny 3-line probe crate with a 1-line `build.rs`.
    // This populates both `core`/`alloc`/`std` Names+Heads and `native-sysroot-v1` so
    // concurrent crates (including those with `build.rs` like syn/getrandom/libc/serde) never
    // race cold-compiling stdlib or native sysroots under per-crate timeouts.
    if args.warm_toolchain && !pending.is_empty() {
        let total_warm_budget = args
            .jobs
            .saturating_mul(args.blaze_workers)
            .clamp(8, host_cores().min(32));
        let warm_workers = (total_warm_budget / shard_count).max(2);
        write_stderr(&format!(
            "{SCRIPT}: warming stdlib + build-script sysroot across {shard_count} shard(s) in tmpfs (--workers {warm_workers} each)...\n"
        ));
        if shard_count == 1 {
            if let Some(env0) = shard_envs.first() {
                match warm_one_shard(&args.blaze, warm_workers, &work_root, &logs_dir, 0, env0) {
                    Ok(wall_ns) => {
                        write_stderr(&format!(
                            "{SCRIPT}: warmup ok in {}.{:01}s\n",
                            wall_ns / 1_000_000_000,
                            (wall_ns % 1_000_000_000) / 100_000_000
                        ));
                    }
                    Err(msg) => {
                        write_stderr(&format!("{SCRIPT}: warning: warmup {msg}\n"));
                    }
                }
            }
        } else {
            let warm_msgs: Mutex<Vec<String>> = Mutex::new(Vec::with_capacity(shard_count));
            std::thread::scope(|scope| {
                for (shard_idx, shard_env) in shard_envs.iter().enumerate() {
                    let blaze_ref = args.blaze.as_str();
                    let work_root_ref = &work_root;
                    let logs_dir_ref = &logs_dir;
                    let warm_msgs_ref = &warm_msgs;
                    let spawn_res = std::thread::Builder::new()
                        .name(format!("corpus-warm-{shard_idx}"))
                        .spawn_scoped(scope, move || {
                            let msg = match warm_one_shard(
                                blaze_ref,
                                warm_workers,
                                work_root_ref,
                                logs_dir_ref,
                                shard_idx,
                                shard_env,
                            ) {
                                Ok(wall_ns) => format!(
                                    "{SCRIPT}: warmup shard {shard_idx} ok in {}.{:01}s\n",
                                    wall_ns / 1_000_000_000,
                                    (wall_ns % 1_000_000_000) / 100_000_000
                                ),
                                Err(err) => {
                                    format!("{SCRIPT}: warning: warmup shard {shard_idx} {err}\n")
                                }
                            };
                            let mut guard = warm_msgs_ref
                                .lock()
                                .unwrap_or_else(std::sync::PoisonError::into_inner);
                            guard.push(msg);
                        });
                    if let Err(e) = spawn_res {
                        fail(SCRIPT, &format!("failed to spawn warmup shard {shard_idx}: {e}"));
                    }
                }
            });
            let msgs = warm_msgs
                .into_inner()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            for msg in msgs {
                write_stderr(&msg);
            }
        }
    }

    let initial_bytes = dir_size_bytes(&root);
    let initial_counts = RunningCounts::from_results(&resumed_results);
    let state = Mutex::new(RunnerState {
        checkpoint_path: checkpoint_path.clone(),
        root: root.clone(),
        max_tmpfs_bytes: args.max_tmpfs_gib.saturating_mul(GIB_BYTES),
        peak_tmpfs_bytes: initial_bytes,
        gc_runs: 0,
        completed_since_check: 0,
        counts: initial_counts,
        halted_reason: None,
    });
    let halted = AtomicBool::new(false);
    let total_target = specs.len();

    let next_idx = AtomicUsize::new(0);
    let results_buf: Mutex<Vec<CrateResult>> = Mutex::new(Vec::with_capacity(pending.len()));
    let progress_buf: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let active_workers = AtomicUsize::new(0);

    if !pending.is_empty() {
        std::thread::scope(|scope| {
            for worker_id in 0..worker_count {
                active_workers.fetch_add(1, Ordering::Relaxed);
                let pending_ref = &pending;
                let work_root_ref = &work_root;
                let logs_dir_ref = &logs_dir;
                let shard_envs_ref = shard_envs.as_slice();
                let worker_env_ref = shard_envs_ref
                    .get(worker_id % shard_envs_ref.len())
                    .map_or(&[][..], Vec::as_slice);
                let sparse_index_ref = &sparse_index;
                let state_ref = &state;
                let halted_ref = &halted;
                let next_idx_ref = &next_idx;
                let results_buf_ref = &results_buf;
                let progress_buf_ref = &progress_buf;
                let active_workers_ref = &active_workers;

                let spawn_res = std::thread::Builder::new()
                    .name(format!("corpus-w{worker_id}"))
                    .spawn_scoped(scope, move || {
                        loop {
                            if halted_ref.load(Ordering::Relaxed) {
                                break;
                            }
                            let idx = next_idx_ref.fetch_add(1, Ordering::Relaxed);
                            let Some(spec) = pending_ref.get(idx) else {
                                break;
                            };
                            let res = run_one_crate(
                                spec,
                                args,
                                work_root_ref,
                                logs_dir_ref,
                                worker_env_ref,
                                sparse_index_ref,
                            );
                            let (done_n, summary_line) = {
                                let mut guard = state_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                if let Err(e) = append_checkpoint(&guard.checkpoint_path, &res) {
                                    let mut pbuf = progress_buf_ref
                                        .lock()
                                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                                    pbuf.push(format!("{SCRIPT}: warning: {e}\n"));
                                }
                                guard.counts.record(res.status);
                                let done_n = guard.counts.done;
                                let summary = if done_n % PROGRESS_SUMMARY_INTERVAL == 0
                                    || done_n == total_target
                                {
                                    let used = dir_size_bytes(&guard.root);
                                    if used > guard.peak_tmpfs_bytes {
                                        guard.peak_tmpfs_bytes = used;
                                    }
                                    Some(format!(
                                        "{SCRIPT}: {}\n",
                                        format_progress_summary(
                                            done_n,
                                            total_target,
                                            &guard.counts,
                                            used,
                                        )
                                    ))
                                } else {
                                    None
                                };
                                (done_n, summary)
                            };
                            check_tmpfs_budget(
                                state_ref,
                                halted_ref,
                                &args.blaze,
                                shard_envs_ref,
                                logs_dir_ref,
                                false,
                            );
                            let line = format!(
                                "{SCRIPT}: [{done_n}/{total_target}] {}@{} -> {} ({} ms) {}\n",
                                res.name,
                                res.version,
                                res.status.as_str(),
                                res.wall_ms,
                                if res.status == Status::Ok {
                                    ""
                                } else {
                                    res.signature.as_str()
                                }
                            );
                            {
                                let mut pbuf = progress_buf_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                pbuf.push(line);
                                if let Some(sline) = summary_line {
                                    pbuf.push(sline);
                                }
                            }
                            {
                                let mut rbuf = results_buf_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                rbuf.push(res);
                            }
                        }
                        active_workers_ref.fetch_sub(1, Ordering::Release);
                    });
                if let Err(e) = spawn_res {
                    active_workers.fetch_sub(1, Ordering::Release);
                    fail(SCRIPT, &format!("failed to spawn worker {worker_id}: {e}"));
                }
            }

            // Main thread drains progress lines to stderr so only the main thread locks stderr.
            loop {
                let drained = {
                    let mut pbuf = progress_buf
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    std::mem::take(&mut *pbuf)
                };
                for line in drained {
                    write_stderr(&line);
                }
                if active_workers.load(Ordering::Acquire) == 0 {
                    break;
                }
                #[expect(
                    clippy::disallowed_methods,
                    reason = "corpus main thread polls worker progress queue every 100ms to stream stderr cleanly"
                )]
                std::thread::sleep(Duration::from_millis(100));
            }
            let remaining = {
                let mut pbuf = progress_buf
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                std::mem::take(&mut *pbuf)
            };
            for line in remaining {
                write_stderr(&line);
            }
        });
    }

    let fresh_results = results_buf
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);

    // Final exact tmpfs peak measurement.
    check_tmpfs_budget(&state, &halted, &args.blaze, &shard_envs, &logs_dir, true);

    let (peak_tmpfs_bytes, gc_runs, halted_reason) = {
        let guard = state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        (guard.peak_tmpfs_bytes, guard.gc_runs, guard.halted_reason.clone())
    };

    // Merge resumed + fresh in input spec order.
    let mut by_key: BTreeMap<(String, String), CrateResult> = BTreeMap::new();
    for r in resumed_results.iter().chain(fresh_results.iter()) {
        by_key.insert((r.name.clone(), r.version.clone()), r.clone());
    }
    let ordered: Vec<CrateResult> = specs
        .iter()
        .filter_map(|s| by_key.get(&(s.name.clone(), s.version.clone())).cloned())
        .collect();

    let total_wall_ms = u64::try_from(run_started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let meta = ReportMeta {
        blaze_version,
        source: args.source,
        kind: args.kind,
        mode: args.mode,
        jobs: args.jobs,
        blaze_workers: args.blaze_workers,
        store_shards: shard_count,
        timeout_secs: args.timeout_secs,
        total_target,
        resumed_count: resumed_results.len(),
        total_wall_ms,
        peak_tmpfs_bytes,
        gc_runs,
        halted_reason,
    };

    let report_md = render_pareto_report(&ordered, &meta);
    if let Some(report_path) = &args.report {
        if let Some(parent) = report_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            fail(SCRIPT, &format!("failed to create report dir {}: {e}", parent.display()));
        }
        if let Err(e) = std::fs::write(report_path, &report_md) {
            fail(SCRIPT, &format!("failed to write report {}: {e}", report_path.display()));
        }
    }
    write_stdout(&report_md);
}

fn run_selftest_cases() {
    let check = |holds: bool, what: &str| expect(SCRIPT, holds, what);

    // 1. Strict tmpfs path enforcement (zero vda / `/home/` churn).
    #[expect(
        blaze::tmp_path,
        reason = "selftest verifies tmpfs root enforcement accepts /tmp/blaze-corpus-* and /dev/shm/* and rejects /home and traversal paths"
    )]
    {
        check(
            validate_tmpfs_root(Path::new("/tmp/blaze-corpus-run")).is_ok(),
            "accepts /tmp/blaze-corpus-run",
        );
        check(
            validate_tmpfs_root(Path::new("/dev/shm/blaze-corpus-test")).is_ok(),
            "accepts /dev/shm/blaze-corpus-test",
        );
        check(
            validate_tmpfs_root(Path::new("/tmp")).is_err(),
            "refuses bare /tmp",
        );
        check(
            validate_tmpfs_root(Path::new("/home/ix/blaze-corpus")).is_err(),
            "refuses /home/ix path",
        );
        check(
            validate_tmpfs_root(Path::new("relative/corpus")).is_err(),
            "refuses relative path",
        );
        check(
            validate_tmpfs_root(Path::new("/tmp/blaze-corpus/../../home/ix")).is_err(),
            "refuses parent traversal escaping /tmp",
        );
    }

    // 2. JSONL checkpoint write + resume + malformed-line refusal.
    let tmp = TempDir::new("blaze-corpus-selftest-")
        .unwrap_or_else(|e| fail(SCRIPT, &format!("TempDir failed: {e}")));
    let ckpt = tmp.path().join("checkpoint.jsonl");
    let row_ok = CrateResult {
        name: "serde".to_owned(),
        version: "1.0.219".to_owned(),
        status: Status::Ok,
        exit_code: 0,
        wall_ms: 412,
        rss_bytes: 24_000_000,
        first_error: String::new(),
        signature: "ok".to_owned(),
    };
    let row_err = CrateResult {
        name: "tokio".to_owned(),
        version: "1.44.0".to_owned(),
        status: Status::CompileErr,
        exit_code: 1,
        wall_ms: 1500,
        rss_bytes: 80_000_000,
        first_error: "error[E0433]: failed to resolve: use of undeclared crate `mio`".to_owned(),
        signature: "error[E0433]: failed to resolve: use of undeclared crate `<id>`".to_owned(),
    };
    check(
        append_checkpoint(&ckpt, &row_ok).is_ok() && append_checkpoint(&ckpt, &row_err).is_ok(),
        "append_checkpoint writes compact JSONL rows",
    );
    let loaded = load_checkpoint(&ckpt)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("load_checkpoint failed: {e}")));
    check(
        loaded.len() == 2
            && loaded.get(&("serde".to_owned(), "1.0.219".to_owned())) == Some(&row_ok)
            && loaded.get(&("tokio".to_owned(), "1.44.0".to_owned())) == Some(&row_err),
        "checkpoint round-trips and resumes exact CrateResult rows",
    );
    let bad_ckpt = tmp.path().join("bad.jsonl");
    check(
        std::fs::write(&bad_ckpt, "{bad json}\n").is_ok()
            && load_checkpoint(&bad_ckpt).is_err_and(|m| m.contains(":1:")),
        "load_checkpoint refuses corrupt JSONL naming line",
    );

    // 3. Error normalization and Pareto failure clustering.
    let err_a = "\x1b[31merror[E0433]\x1b[0m: failed to resolve: use of undeclared crate `foo_bar` at /tmp/blaze-corpus-run/work/foo/src/lib.rs:42:7";
    let err_b = "error[E0433]: failed to resolve: use of undeclared crate `baz_qux` at /tmp/blaze-corpus-run/work/baz/src/lib.rs:99:12";
    let first_a = extract_first_error(err_a);
    let first_b = extract_first_error(err_b);
    let sig_a = normalize_signature(Status::CompileErr, 1, &first_a, 60);
    let sig_b = normalize_signature(Status::CompileErr, 1, &first_b, 60);
    check(
        sig_a == sig_b && sig_a.contains("E0433") && sig_a.contains("`<id>`"),
        &format!("identical compiler errors cluster into one signature: `{sig_a}` vs `{sig_b}`"),
    );

    let panic_a = "thread 'worker-3' panicked at crates/blaze-typeck/src/infer.rs:512:9:\nindex out of bounds: the len is 12 but the index is 14";
    let panic_b = "thread 'worker-7' panicked at crates/blaze-typeck/src/infer.rs:512:9:\nindex out of bounds: the len is 40 but the index is 42";
    let p_sig_a = normalize_signature(Status::CrashSignal, 101, &extract_first_error(panic_a), 60);
    let p_sig_b = normalize_signature(Status::CrashSignal, 101, &extract_first_error(panic_b), 60);
    check(
        p_sig_a == p_sig_b && p_sig_a.contains("crates/blaze-typeck/src/infer.rs:<line>"),
        &format!("identical ICE panics cluster cleanly: `{p_sig_a}` vs `{p_sig_b}`"),
    );

    let cluster_rows = vec![
        row_ok.clone(),
        CrateResult {
            name: "a".to_owned(),
            version: "1.0.0".to_owned(),
            status: Status::CompileErr,
            exit_code: 1,
            wall_ms: 100,
            rss_bytes: 0,
            first_error: first_a,
            signature: sig_a.clone(),
        },
        CrateResult {
            name: "b".to_owned(),
            version: "2.0.0".to_owned(),
            status: Status::CompileErr,
            exit_code: 1,
            wall_ms: 200,
            rss_bytes: 0,
            first_error: first_b,
            signature: sig_b,
        },
        CrateResult {
            name: "c".to_owned(),
            version: "0.1.0".to_owned(),
            status: Status::Timeout,
            exit_code: -124,
            wall_ms: 60_000,
            rss_bytes: 0,
            first_error: "timed out after 60s".to_owned(),
            signature: "timeout: exceeded 60s".to_owned(),
        },
    ];
    let clusters = build_pareto_clusters(&cluster_rows);
    check(
        clusters.len() == 2 && clusters[0].count == 2 && clusters[0].signature == sig_a && clusters[1].count == 1,
        "Pareto cluster leaderboard ranks largest failure cluster first",
    );

    // 4. Tarball filename parsing & CLI/JSON parsing parity.
    check(
        parse_crate_tarball_filename("proc-macro2-1.0.94.crate")
            == Some(("proc-macro2".to_owned(), "1.0.94".to_owned()))
            && parse_crate_tarball_filename("rand_chacha-0.10.0-alpha.1.crate")
                == Some(("rand_chacha".to_owned(), "0.10.0-alpha.1".to_owned())),
        "parse_crate_tarball_filename splits hyphenated crate names and versions accurately",
    );

    let cli_args = parse_cli_flags(&[
        "--source".to_owned(),
        "top".to_owned(),
        "--limit".to_owned(),
        "100".to_owned(),
        "--jobs".to_owned(),
        "12".to_owned(),
        "--timeout-secs".to_owned(),
        "45".to_owned(),
        "--max-tmpfs-gib".to_owned(),
        "24".to_owned(),
        "--kind".to_owned(),
        "check".to_owned(),
    ]);
    check(
        cli_args.as_ref().is_ok_and(|a| {
            a.source == Source::Top
                && a.limit == Some(100)
                && a.jobs == 12
                && a.timeout_secs == 45
                && a.max_tmpfs_gib == 24
                && a.kind == Kind::Check
        }),
        "CLI flag adapter parses flags into canonical Args",
    );
    check(
        parse_cli_flags(&["--root".to_owned(), "/home/ix/bad".to_owned()]).is_err(),
        "CLI flag adapter rejects non-tmpfs --root",
    );
    let json_val = json::parse(r#"{"source":"top","limit":50,"jobs":8,"max_tmpfs_gib":16}"#)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("selftest json parse failed: {e}")));
    let json_args = input::of::<Args>(&json_val, "");
    check(
        json_args.as_ref().is_ok_and(|a| a.source == Source::Top && a.limit == Some(50) && a.max_tmpfs_gib == 16),
        "strict JSON Input parses into canonical Args",
    );
    let bad_json = json::parse(r#"{"unknown_field": 1}"#)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("selftest bad json parse failed: {e}")));
    check(
        input::of::<Args>(&bad_json, "").is_err(),
        "strict JSON Input refuses unknown fields",
    );

    drop(tmp);
}

fn selftest() {
    run_selftest_cases();
    write_stdout(&format!("{SCRIPT} selftest: ok\n"));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [one] if one == "selftest" => selftest(),
        [one] if one == "-h" || one == "--help" => {
            write_stdout(DOC);
            exit(0)
        }
        [one] if !one.starts_with('-') => {
            let parsed = input::parse::<Args>(one, SCRIPT);
            run_corpus(&parsed);
        }
        [first, ..] if first.starts_with('-') => match parse_cli_flags(&args) {
            Ok(parsed) => run_corpus(&parsed),
            Err(msg) => fail(SCRIPT, &msg),
        },
        _ => {
            write_stderr(&format!("usage: {SCRIPT} '<json>' | --source ... | selftest\n\n{DOC}"));
            exit(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selftest_passes() {
        run_selftest_cases();
    }

    #[test]
    fn tmpfs_enforcement_rejects_vda_and_traversal() {
        assert!(validate_tmpfs_root(Path::new("/home/ix/work")).is_err());
        assert!(validate_tmpfs_root(Path::new("/var/tmp/work")).is_err());
        assert!(validate_tmpfs_root(Path::new("work")).is_err());
        assert!(validate_tmpfs_root(Path::new("/tmp/../home/ix/work")).is_err());
        assert!(validate_tmpfs_root(Path::new("/tmp")).is_err());
        #[expect(
            blaze::tmp_path,
            reason = "unit test verifies valid /tmp subdirectory acceptance"
        )]
        let ok = validate_tmpfs_root(Path::new("/tmp/blaze-corpus-unit"));
        assert!(ok.is_ok());
    }

    #[test]
    fn checkpoint_resume_skips_completed_and_preserves_order() {
        let tmp = TempDir::new("blaze-corpus-unit-ckpt-").expect("tempdir");
        let ckpt = tmp.path().join("state.jsonl");
        let first = CrateResult {
            name: "alpha".to_owned(),
            version: "1.0.0".to_owned(),
            status: Status::Ok,
            exit_code: 0,
            wall_ms: 120,
            rss_bytes: 10_000_000,
            first_error: String::new(),
            signature: "ok".to_owned(),
        };
        let second = CrateResult {
            name: "beta".to_owned(),
            version: "2.1.0".to_owned(),
            status: Status::Timeout,
            exit_code: -124,
            wall_ms: 60_000,
            rss_bytes: 0,
            first_error: "timed out after 60s".to_owned(),
            signature: "timeout: exceeded 60s".to_owned(),
        };
        append_checkpoint(&ckpt, &first).expect("append first");
        append_checkpoint(&ckpt, &second).expect("append second");
        let loaded = load_checkpoint(&ckpt).expect("reload");
        assert_eq!(loaded.len(), 2);
        assert_eq!(loaded.get(&("alpha".to_owned(), "1.0.0".to_owned())), Some(&first));
        assert_eq!(loaded.get(&("beta".to_owned(), "2.1.0".to_owned())), Some(&second));
    }

    #[test]
    fn error_signature_clustering_normalizes_paths_and_identifiers() {
        let e1 = extract_first_error(
            "error[E0277]: the trait bound `MyType: Send` is not satisfied at /tmp/blaze-corpus-run/work/a/src/lib.rs:10:5",
        );
        let e2 = extract_first_error(
            "error[E0277]: the trait bound `OtherType: Sync` is not satisfied at /tmp/blaze-corpus-run/work/b/src/main.rs:88:1",
        );
        let s1 = normalize_signature(Status::CompileErr, 1, &e1, 60);
        let s2 = normalize_signature(Status::CompileErr, 1, &e2, 60);
        assert_eq!(s1, s2);
        assert!(s1.contains("E0277"));
        assert!(s1.contains("<path>"));
    }

    #[test]
    fn pareto_report_contains_metrics_and_clusters() {
        let rows = vec![
            CrateResult {
                name: "itoa".to_owned(),
                version: "1.0.18".to_owned(),
                status: Status::Ok,
                exit_code: 0,
                wall_ms: 300,
                rss_bytes: 20_000_000,
                first_error: String::new(),
                signature: "ok".to_owned(),
            },
            CrateResult {
                name: "foo".to_owned(),
                version: "0.1.0".to_owned(),
                status: Status::CompileErr,
                exit_code: 1,
                wall_ms: 500,
                rss_bytes: 25_000_000,
                first_error: "error: unsupported macro".to_owned(),
                signature: "error: unsupported macro".to_owned(),
            },
        ];
        let meta = ReportMeta {
            blaze_version: "blaze 0.20261205.0".to_owned(),
            source: Source::Top,
            kind: Kind::Check,
            mode: Mode::Wrapper,
            jobs: 8,
            blaze_workers: 2,
            store_shards: 1,
            timeout_secs: 60,
            total_target: 2,
            resumed_count: 0,
            total_wall_ms: 800,
            peak_tmpfs_bytes: 100 * MIB_BYTES,
            gc_runs: 0,
            halted_reason: None,
        };
        let md = render_pareto_report(&rows, &meta);
        assert!(md.contains("50.00 MiB/crate"));
        assert!(md.contains("error: unsupported macro"));
        assert!(md.contains("itoa@1.0.18"));
    }

    #[test]
    fn semver_and_sparse_index_resolver_generate_valid_lockfile() {
        assert_eq!(sparse_index_relpath("a"), "1/a");
        assert_eq!(sparse_index_relpath("cc"), "2/cc");
        assert_eq!(sparse_index_relpath("syn"), "3/s/syn");
        assert_eq!(sparse_index_relpath("Serde"), "se/rd/serde");

        let v105 = SemVer::parse("1.0.5").expect("semver");
        let v120 = SemVer::parse("1.2.0").expect("semver");
        let v200 = SemVer::parse("2.0.0").expect("semver");
        let v023 = SemVer::parse("0.2.3").expect("semver");
        let v030 = SemVer::parse("0.3.0").expect("semver");
        assert!(semver_matches("^1.0", &v120));
        assert!(!semver_matches("^1.0", &v200));
        assert!(semver_matches("~1.0.1", &v105));
        assert!(!semver_matches("~1.0.1", &v120));
        assert!(semver_matches("^0.2.1", &v023));
        assert!(!semver_matches("^0.2.1", &v030));
        assert!(semver_matches(">=1.0.0, <2.0.0", &v120));

        let tmp = TempDir::new("blaze-corpus-unit-idx-").expect("tempdir");
        let idx_dir = tmp.path().join("sparse");
        std::fs::create_dir_all(&idx_dir).expect("mkdir");
        std::fs::write(
            idx_dir.join("alpha.ndjson"),
            r#"{"name":"alpha","vers":"1.0.0","deps":[{"name":"beta_alias","package":"beta","req":"^0.2","features":[],"optional":false,"default_features":true,"kind":"normal"},{"name":"crit","req":"^0.8","features":[],"optional":false,"default_features":true,"kind":"dev"}],"cksum":"aaaa","features":{},"yanked":false}"#,
        )
        .expect("write alpha");
        std::fs::write(
            idx_dir.join("beta.ndjson"),
            concat!(
                r#"{"name":"beta","vers":"0.2.1","deps":[],"cksum":"bbbb1","features":{},"yanked":false}"#,
                "\n",
                r#"{"name":"beta","vers":"0.2.9","deps":[],"cksum":"bbbb9","features":{},"yanked":false}"#,
                "\n",
                r#"{"name":"beta","vers":"0.3.0","deps":[],"cksum":"bbbb3","features":{},"yanked":false}"#
            ),
        )
        .expect("write beta");
        let cache = SparseIndexCache::new(idx_dir, true);
        let spec = CrateSpec {
            name: "alpha".to_owned(),
            version: "1.0.0".to_owned(),
            tarball: None,
        };
        let lock = resolve_cargo_lock(&spec, false, None, &cache).expect("resolve");
        assert!(lock.contains("name = \"alpha\""));
        assert!(lock.contains("name = \"beta\""));
        assert!(lock.contains("version = \"0.2.9\""));
        assert!(lock.contains("checksum = \"bbbb9\""));
        assert!(!lock.contains("crit"));
    }

    #[test]
    fn strip_dev_and_extra_targets_preserves_lib_and_drops_benches() {
        let sample = "\
[package]
name = \"itoa\"
version = \"1.0.18\"
autotests = true

[lib]
path = \"src/lib.rs\"

[[bench]]
name = \"bench\"
path = \"custom/bench.rs\"

[dependencies.foo]
version = \"1\"

[target.\"cfg(not(miri))\".dev-dependencies.criterion]
version = \"0.8\"

[build-dependencies]
cc = \"1\"
";
        let stripped = strip_dev_and_extra_targets_from_toml(sample);
        assert!(stripped.manifest.contains("[package]"));
        assert!(stripped.manifest.contains("autotests = false"));
        assert!(stripped.manifest.contains("autoexamples = false"));
        assert!(stripped.manifest.contains("autobenches = false"));
        assert!(!stripped.manifest.contains("autotests = true"));
        assert!(stripped.manifest.contains("[lib]"));
        assert!(stripped.manifest.contains("[dependencies.foo]"));
        assert!(stripped.manifest.contains("[build-dependencies]"));
        assert!(!stripped.manifest.contains("[[bench]]"));
        assert!(!stripped.manifest.contains("criterion"));
        assert_eq!(stripped.extra_paths, vec!["custom/bench.rs".to_owned()]);
    }

    #[test]
    fn remove_extra_target_files_cleans_dirs_and_custom_paths_without_touching_src() {
        let tmp = TempDir::new("blaze-corpus-unit-extra-").expect("tempdir");
        let root = tmp.path();
        std::fs::create_dir_all(root.join("src")).expect("src dir");
        std::fs::create_dir_all(root.join("tests")).expect("tests dir");
        std::fs::create_dir_all(root.join("benches")).expect("benches dir");
        std::fs::create_dir_all(root.join("examples")).expect("examples dir");
        std::fs::create_dir_all(root.join("extra")).expect("extra dir");
        std::fs::write(root.join("src/lib.rs"), "pub fn ok() {}\n").expect("write lib");
        std::fs::write(root.join("tests/it.rs"), "#[test] fn a() {}\n").expect("write test");
        std::fs::write(root.join("benches/b.rs"), "fn main() {}\n").expect("write bench");
        std::fs::write(root.join("examples/e.rs"), "fn main() {}\n").expect("write example");
        std::fs::write(root.join("extra/bench.rs"), "fn main() {}\n").expect("write extra");

        remove_extra_target_files_for_check(
            root,
            &[
                "extra/bench.rs".to_owned(),
                "src/lib.rs".to_owned(),
                "../escape.rs".to_owned(),
            ],
        );
        assert!(root.join("src/lib.rs").is_file());
        assert!(!root.join("tests").exists());
        assert!(!root.join("benches").exists());
        assert!(!root.join("examples").exists());
        assert!(!root.join("extra/bench.rs").exists());
    }

    #[test]
    fn neutralize_cfg_test_disables_test_items_and_preserves_library_code() {
        let input = "\
#![cfg_attr(not(test), no_std)]
// #[cfg(test)] inside line comment stays untouched
/* #[cfg(test)] /* nested */ inside block comment */

pub const DOC_STR: &str = \"#[cfg(test)] cfg!(test)\";
pub const RAW_STR: &str = r#\"#[cfg(test)] #[test]\"#;

#[cfg(feature = \"test\")]
pub fn feature_named_test() -> bool {
    let x = 't';
    let _y: &'static str = \"test\";
    let test_debug = true;
    test_debug && x == 't' && !cfg!(test)
}

#[cfg(test_debug)]
pub fn debug_only() {}

#[cfg(not(all(loom, test)))]
pub fn real_impl() {}

#[cfg(any(test, fuzzing))]
pub fn fuzz_helper() {}

#[cfg(all(test, not(loom)))]
mod inline_tests {
    use itertools::Itertools;
    use proptest::prelude::*;
}

#[cfg_attr(test, allow(dead_code))]
pub fn only_allowed_in_test() {}

#[cfg_attr(not(target_arch = \"wasm32\"), test)]
fn wasm_gated_test() {}

#[test]
fn bare_unit_test() {}
";
        let out = neutralize_cfg_test_in_rust_source(input);
        let d = DISABLED_TEST_CFG_ATOM;
        assert!(out.contains(&format!("#![cfg_attr(not({d}), no_std)]")));
        assert!(out.contains("// #[cfg(test)] inside line comment stays untouched"));
        assert!(out.contains("/* #[cfg(test)] /* nested */ inside block comment */"));
        assert!(out.contains("pub const DOC_STR: &str = \"#[cfg(test)] cfg!(test)\";"));
        assert!(out.contains("pub const RAW_STR: &str = r#\"#[cfg(test)] #[test]\"#;"));
        assert!(out.contains("#[cfg(feature = \"test\")]"));
        assert!(out.contains(&format!("!cfg!({d})")));
        assert!(out.contains("#[cfg(test_debug)]"));
        assert!(out.contains(&format!("#[cfg(not(all(loom, {d})))]")));
        assert!(out.contains(&format!("#[cfg(any({d}, fuzzing))]")));
        assert!(out.contains(&format!("#[cfg(all({d}, not(loom)))]")));
        assert!(out.contains(&format!("#[cfg_attr({d}, allow(dead_code))]")));
        assert!(out.contains(&format!("#[cfg_attr(not(target_arch = \"wasm32\"), cfg({d}))]")));
        assert!(out.contains(&format!("#[cfg({d})]\nfn bare_unit_test() {{}}")));
    }

    #[test]
    fn top_cache_txt_round_trips_and_skips_network_on_resume() {
        let tmp = TempDir::new("blaze-corpus-unit-topcache-").expect("tempdir");
        let cache = default_top_cache_path(tmp.path(), 1000);
        assert_eq!(cache, tmp.path().join("top-1000.txt"));

        let specs = vec![
            CrateSpec {
                name: "serde".to_owned(),
                version: "1.0.228".to_owned(),
                tarball: None,
            },
            CrateSpec {
                name: "indexmap".to_owned(),
                version: "2.14.2".to_owned(),
                tarball: None,
            },
            CrateSpec {
                name: "base64".to_owned(),
                version: "0.23.1".to_owned(),
                tarball: None,
            },
        ];
        write_top_cache(&cache, &specs).expect("write top-1000.txt");
        let raw = std::fs::read_to_string(&cache).expect("read top-1000.txt");
        assert_eq!(raw, "serde 1.0.228\nindexmap 2.14.2\nbase64 0.23.1\n");

        // Resume via load_top_crates reads the cached file directly and honours `limit`.
        let reloaded = load_top_crates(2, Some(&cache)).expect("load cached top");
        assert_eq!(reloaded.len(), 2);
        assert_eq!(reloaded[0], specs[0]);
        assert_eq!(reloaded[1], specs[1]);
    }

    #[test]
    fn crates_io_http_retry_and_backoff_handle_429_and_5xx() {
        let (body, code) = parse_curl_http_response("{\"crates\":[]}\n200\n").expect("parse 200");
        assert_eq!(body, "{\"crates\":[]}");
        assert_eq!(code, 200);
        assert_eq!(classify_http_status(200), HttpOutcome::Ok);
        assert_eq!(classify_http_status(429), HttpOutcome::Retryable(429));
        assert_eq!(classify_http_status(503), HttpOutcome::Retryable(503));
        assert_eq!(classify_http_status(404), HttpOutcome::Fatal(404));

        assert_eq!(retry_backoff_for_attempt(1, Some(429)), Duration::from_secs(2));
        assert_eq!(retry_backoff_for_attempt(2, Some(429)), Duration::from_secs(4));
        assert_eq!(retry_backoff_for_attempt(5, Some(429)), Duration::from_secs(30));
        assert_eq!(retry_backoff_for_attempt(1, Some(502)), Duration::from_secs(1));
        assert_eq!(retry_backoff_for_attempt(3, Some(502)), Duration::from_secs(4));
    }

    #[test]
    fn periodic_progress_summary_formats_compact_counts_and_tmpfs() {
        let counts = RunningCounts {
            done: 250,
            ok: 198,
            compile_err: 34,
            timeout: 18,
            crash_signal: 0,
            fetch_err: 0,
            skipped_platform: 0,
        };
        let bytes_4_2_gib = (GIB_BYTES * 42) / 10;
        assert_eq!(
            format_progress_summary(250, 1000, &counts, bytes_4_2_gib),
            "[250/1000] ok=198 err=34 timeout=18 tmpfs=4.2GiB"
        );
        let counts_with_crash = RunningCounts {
            crash_signal: 2,
            skipped_platform: 1,
            ..counts
        };
        assert_eq!(
            format_progress_summary(250, 1000, &counts_with_crash, 512 * MIB_BYTES),
            "[250/1000] ok=198 err=34 timeout=18 crash=2 skip=1 tmpfs=512.0MiB"
        );
    }

    #[cfg(unix)]
    #[test]
    fn copy_tree_safe_symlinks_preserves_clang_relative_symlinks_and_refuses_escapes() {
        let tmp = TempDir::new("blaze-corpus-unit-clang-sym-").expect("tempdir");
        let src_tc = tmp.path().join("src-toolchain");
        let clang_bin = src_tc.join("clang/abc123/bin");
        let clang_lib = src_tc.join("clang/abc123/lib");
        std::fs::create_dir_all(&clang_bin).expect("mkdir clang bin");
        std::fs::create_dir_all(&clang_lib).expect("mkdir clang lib");
        std::fs::write(clang_bin.join("clang-23"), b"fake-clang-23").expect("write clang-23");
        std::fs::write(clang_bin.join("lld"), b"fake-lld").expect("write lld");
        std::fs::write(clang_lib.join("libclang.so.23.1.4"), b"fake-libclang")
            .expect("write libclang");

        create_symlink(Path::new("clang-23"), &clang_bin.join("clang")).expect("link clang");
        create_symlink(Path::new("clang"), &clang_bin.join("clang++")).expect("link clang++");
        create_symlink(Path::new("lld"), &clang_bin.join("ld.lld")).expect("link ld.lld");
        create_symlink(
            Path::new("libclang.so.23.1.4"),
            &clang_lib.join("libclang.so.23.1"),
        )
        .expect("link libclang.so.23.1");
        create_symlink(
            Path::new("libclang.so.23.1"),
            &clang_lib.join("libclang.so"),
        )
        .expect("link libclang.so");
        create_symlink(Path::new("../bin/clang-23"), &clang_lib.join("parent-ok"))
            .expect("link parent-ok");

        let dst_tc = tmp.path().join("dst-toolchain");
        copy_tree_safe_symlinks(&src_tc, &dst_tc).expect("copy safe symlinks");

        let dst_clang = dst_tc.join("clang/abc123/bin/clang");
        let dst_clangxx = dst_tc.join("clang/abc123/bin/clang++");
        let dst_lld = dst_tc.join("clang/abc123/bin/ld.lld");
        let dst_lib = dst_tc.join("clang/abc123/lib/libclang.so");
        let dst_parent_ok = dst_tc.join("clang/abc123/lib/parent-ok");
        assert!(std::fs::symlink_metadata(&dst_clang).expect("stat clang").file_type().is_symlink());
        assert_eq!(std::fs::read_link(&dst_clang).expect("read_link clang"), Path::new("clang-23"));
        assert_eq!(std::fs::read_link(&dst_clangxx).expect("read_link clang++"), Path::new("clang"));
        assert_eq!(std::fs::read_link(&dst_lld).expect("read_link ld.lld"), Path::new("lld"));
        assert_eq!(
            std::fs::read_link(&dst_lib).expect("read_link libclang.so"),
            Path::new("libclang.so.23.1")
        );
        assert_eq!(std::fs::read(&dst_clangxx).expect("follow clang++"), b"fake-clang-23");
        assert_eq!(std::fs::read(&dst_lld).expect("follow ld.lld"), b"fake-lld");
        assert_eq!(std::fs::read(&dst_lib).expect("follow libclang.so"), b"fake-libclang");
        assert_eq!(std::fs::read(&dst_parent_ok).expect("follow parent-ok"), b"fake-clang-23");

        // Seeding a shard home symlinks `toolchain/` directly with zero copy overhead.
        let shard0 = shard_home_path(tmp.path(), 0, 2);
        let shard1 = shard_home_path(tmp.path(), 1, 2);
        seed_tmpfs_blaze_home(&dst_tc, &shard0).expect("seed shard 0");
        seed_tmpfs_blaze_home(&dst_tc, &shard1).expect("seed shard 1");
        let s0_tc = shard0.join(blaze_paths::home::TOOLCHAIN);
        let s1_tc = shard1.join(blaze_paths::home::TOOLCHAIN);
        assert!(std::fs::symlink_metadata(&s0_tc).expect("stat s0 tc").file_type().is_symlink());
        assert!(std::fs::symlink_metadata(&s1_tc).expect("stat s1 tc").file_type().is_symlink());
        assert_eq!(
            std::fs::read(s0_tc.join("clang/abc123/bin/clang")).expect("read via shard0"),
            b"fake-clang-23"
        );
        assert_eq!(
            std::fs::read(s1_tc.join("clang/abc123/bin/ld.lld")).expect("read via shard1"),
            b"fake-lld"
        );

        // Escaping relative symlink MUST be refused.
        let esc_src = tmp.path().join("esc-src");
        std::fs::create_dir_all(esc_src.join("clang/bin")).expect("mkdir esc");
        create_symlink(
            Path::new("../../../etc/passwd"),
            &esc_src.join("clang/bin/escape"),
        )
        .expect("create escaping link");
        let esc_err = copy_tree_safe_symlinks(&esc_src, &tmp.path().join("esc-dst"))
            .expect_err("escaping symlink must be refused");
        assert!(esc_err.contains("escaping symlink"), "unexpected err: {esc_err}");

        // Absolute symlink MUST be refused.
        let abs_src = tmp.path().join("abs-src");
        std::fs::create_dir_all(abs_src.join("clang/bin")).expect("mkdir abs");
        create_symlink(Path::new("/etc/passwd"), &abs_src.join("clang/bin/abs"))
            .expect("create absolute link");
        let abs_err = copy_tree_safe_symlinks(&abs_src, &tmp.path().join("abs-dst"))
            .expect_err("absolute symlink must be refused");
        assert!(abs_err.contains("absolute symlink"), "unexpected err: {abs_err}");
    }

    #[test]
    fn extract_first_error_ignores_merkle_index_warnings_and_prefers_real_errors() {
        let merkle_warn = "blaze: could not index disk read src/lib.rs: blaze-code-db merkle error: duplicate ItemKey 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef in module tree";

        // 1. Real `error[E...]` wins over leading merkle warning.
        let with_e_code = format!(
            "blaze 0.2-dev (src-abc, nightly)\n{merkle_warn}\nerror[E0433]: failed to resolve: use of undeclared crate `mio`\n"
        );
        let first1 = extract_first_error(&with_e_code);
        assert!(first1.starts_with("error[E0433]:"), "got: {first1}");
        assert!(!first1.contains("merkle error"), "got: {first1}");

        // 2. `note: ... refused` wins over leading merkle warning and generic summary.
        let with_refused = format!(
            "{merkle_warn}\nnote: `src/lib.rs`: body `foo`: refused: unsupported inline asm\nerror: check failed\n"
        );
        let first2 = extract_first_error(&with_refused);
        assert!(first2.contains("refused: unsupported inline asm"), "got: {first2}");
        let sig2 = normalize_signature(Status::CompileErr, 1, &first2, 60);
        assert_eq!(sig2, "refused: unsupported inline asm");

        // 3. `Head could not be frozen` wins over merkle warning.
        let with_head = format!(
            "{merkle_warn}\nHead could not be frozen for crate `serde_derive`\n"
        );
        let first3 = extract_first_error(&with_head);
        assert!(first3.contains("Head could not be frozen"), "got: {first3}");
        assert!(!first3.contains("merkle error"), "got: {first3}");

        // 4. `MacroModule` failure wins over merkle warning.
        let with_macro = format!(
            "{merkle_warn}\nMacroModule expansion refused for `syn::derive`\n"
        );
        let first4 = extract_first_error(&with_macro);
        assert!(first4.contains("MacroModule"), "got: {first4}");
        assert!(!first4.contains("merkle error"), "got: {first4}");
    }

    #[test]
    fn store_shards_cli_json_and_home_paths() {
        let cli = parse_cli_flags(&[
            "--jobs".to_owned(),
            "8".to_owned(),
            "--store-shards".to_owned(),
            "4".to_owned(),
        ])
        .expect("parse --store-shards 4");
        assert_eq!(cli.store_shards, 4);
        assert!(parse_cli_flags(&["--store-shards".to_owned(), "0".to_owned()]).is_err());
        assert!(parse_cli_flags(&["--store-shards".to_owned(), "65".to_owned()]).is_err());

        let jval = json::parse(r#"{"store_shards": 4, "jobs": 8}"#).expect("json");
        let parsed = input::of::<Args>(&jval, "").expect("parse json store_shards");
        assert_eq!(parsed.store_shards, 4);

        #[expect(
            blaze::tmp_path,
            reason = "unit test verifies shard home path naming under /tmp"
        )]
        let root = Path::new("/tmp/blaze-corpus-shard-unit");
        assert_eq!(shard_home_path(root, 0, 1), root.join("home"));
        assert_eq!(shard_home_path(root, 0, 4), root.join("home-shard-0"));
        assert_eq!(shard_home_path(root, 3, 4), root.join("home-shard-3"));
    }
}
