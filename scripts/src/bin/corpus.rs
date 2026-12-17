//! corpus: pure-Blaze `tmpfs`-isolated crates.io corpus runner with resumable JSONL checkpointing,
//! bounded `tmpfs` budget enforcement, and Pareto failure-cluster reporting.
//!
//! Workspaces and logs live under a dedicated scratch root. Runs share the host Blaze
//! store by default. Isolated runs keep their store inside tmpfs.
//!
//!     blaze run -q -p scripts --bin corpus -- '{"source": "harness", "blaze": "/tmp/inst/bin/blaze"}'
//!     blaze run -q -p scripts --bin corpus -- --source top
//!     blaze run -q -p scripts --bin corpus -- --source local-cache --limit 50 --no-promote
//!     blaze run -q -p scripts --bin corpus -- selftest

// `#[expect(blaze::..)]` names a blaze lint; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

const DOC: &str = r#"corpus: Blaze ecosystem compatibility and blast-radius reports.

    corpus '<json>'
    corpus --source harness|top|local-cache|list [options]
    corpus --suite flagship|crater|rustc-suites [options]
    corpus selftest

Typed JSON fields (rule 42, unknown fields refused) / equivalent CLI flags:

    source          "harness" | "top" | "local-cache" | "list" (default "harness", or "list" if list set)
    limit           optional max crate count (default 500 for "top"/"local-cache", all for "harness"/"list")
    list            optional path to crate list file (JSON or `<name> <version>` lines; overrides `<root>/top-N.txt` cache)
    harness_path    path to harness corpus.json (default "harness/corpus.json"; CLI: --harness)
    local_cache     read-only registry/cache under CARGO_HOME or $HOME/.cargo (CLI: --local-cache)
    kind            "check" | "build" | "test" for single-stage runs (default "check", --kind)
    order           "curriculum" (default, small leaves first) | "downloads" | "fastest" (--order)
    promote         check, build, then test registry crates (default true, --promote | --no-promote)
    hermetic_tests  prefer library tests, fail fast, skip network cases (default true,
                    --hermetic-tests | --no-hermetic-tests)
    mode            "auto" | "wrapper" | "unpack" (default "auto"; CLI: --mode). Wrappers stop at build.
    blaze           path to blaze binary (default "blaze"; CLI: --blaze)
    root            scratch root strictly under /tmp/ or /dev/shm/ (default "/tmp/blaze-corpus-run"; CLI: --root)
    jobs            concurrent crate workers 1..=64 (default 8; CLI: --jobs)
    blaze_workers   --workers per blaze subprocess 1..=64 (default 2; CLI: --blaze-workers)
    store_shards    number of sharded BLAZE_HOME stores 1..=64 (default 1; CLI: --store-shards)
    timeout_secs    time budget in seconds 1..=3600 (default 60, --timeout-secs)
    stall_secs      kill after continuous inactivity for 2..=3600 seconds (default 15, --stall-secs)
                    minimum allows for whole-second ps CPU time and sampling jitter
    max_tmpfs_gib   tmpfs budget ceiling in GiB 1..=120 before gc/halt (default 32; CLI: --max-tmpfs-gib)
    checkpoint      flat JSONL results (--checkpoint). DAG runs resume from the ledger and can also export this file.
    report          optional Markdown Pareto report output path (CLI: --report)
    offline         pass --offline to blaze (default false; CLI: --offline)
    warm_toolchain  warm the flat suite toolchain once before fanning out (default true; CLI: --no-warm)
    suite           optional "flagship" | "crater" | "rustc-suites" (CLI: --suite)
    shared_store    reuse the host store (default true, --shared-store | --isolated-store)
    blaze_home      optional shared store home (default $BLAZE_HOME or $HOME/.blaze; CLI: --blaze-home)
    flagship_manifest path to pinned repos (default "tools/corpus-flagship.txt"; CLI: --flagship-manifest)
    fuel_limit      BLAZE_FUEL_LIMIT for child binaries that support it (default 1000000; CLI: --fuel)
    json_report     optional structured report path (CLI: --json-report)
    baseline        previous JSON report or DAG ledger JSONL for comparison (--baseline).
                    DAG scheduling and checkpoint reuse use the run's ledger independently.
    rustc_repos_dir optional checkout directory (default "<root>/rustc-suites"; CLI: --rustc-repos-dir)
    only            array of names or exact name@version selectors (CLI: repeat --only)
    dag             opt flagship or rustc-suites into DAG execution (--dag). Registry runs always use it.
    rerun           retry failures and recheck passes if the compiler changed (default false, --rerun)
    ratchet         regression summary path, JSON for .json or blaze-tab otherwise (--ratchet)
                    --rerun and --ratchet fail on correctness regressions after writing reports
    fix_queue       ranked fixes (default "<root>/fix-queue.json", --fix-queue)
    clusters_tab    ranked clusters (default "<root>/clusters.tab", --clusters-tab)
    iteration       "frontier" | "cluster" | "repros-only" | "full-sweep" (default frontier with history,
                    full sweep otherwise). Use --frontier, --failed-only, --cluster <id>, --repros-only, --full-sweep.
    cluster         cluster ID, required for cluster iteration
    top             select the top N registry crates, 1..=5000 (CLI: --top)
    sync_mirror     populate missing archives in this directory (CLI: --sync-mirror)
    mirror          consult this archive and top-list cache first (CLI: --mirror)
    ledger          JSONL history (default "<root>/ledger.jsonl" for DAG runs, --ledger)
    target_layer    "l0" | "l1" | "l2" | "l3" | "l4" (default l4 for promotion, else from kind, --target-layer)
    max_ms_per_kloc, min_anomaly_ms, max_rss_mb_per_kloc, min_anomaly_rss_mb, timeout_ms
                    anomaly thresholds and time budget (use hyphens in CLI flags)
    shrink          minimize highest blast-radius clusters (default true, --shrink | --no-shrink)
    shrink_top      number of clusters to minimize (default 5; CLI: --shrink-top)
    repro_dir       source reproducer directory (default "tests/corpus_regressions"; CLI: --repro-dir)
    require_valid_rust  require syntax and, with ref_rustc, reference acceptance (default true;
                        CLI: --require-valid-rust | --no-require-valid-rust)
    ref_rustc       optional reference compiler for self-contained crates (--ref-rustc)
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

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/sources.rs"]
mod sources;
#[path = "corpus/ledger.rs"]
mod ledger;
#[path = "corpus/mirror.rs"]
mod mirror;
#[path = "smith/slicer.rs"]
mod slicer;
#[path = "corpus/perses.rs"]
mod perses;
#[path = "corpus/scheduler.rs"]
mod scheduler;
#[path = "corpus/driver.rs"]
mod driver;
#[path = "corpus/promotion.rs"]
mod promotion;
#[path = "corpus/watchdog.rs"]
mod watchdog;
#[path = "corpus/ratchet.rs"]
mod ratchet;
#[path = "corpus/rerun.rs"]
mod rerun;
#[path = "corpus/ladder_cases.rs"]
mod ladder_cases;
#[cfg(test)]
#[path = "corpus/tests.rs"]
mod harness_tests;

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
const DEFAULT_TOP_LIMIT: usize = 500;
const DEFAULT_FUEL_LIMIT: u64 = 1_000_000;
const MAX_FUEL_LIMIT: u64 = 1_000_000_000;
const DEFAULT_FLAGSHIP_MANIFEST: &str = "tools/corpus-flagship.txt";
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
    Build,
    Test,
}

impl Kind {
    fn from_target(layer: ledger::PassLayer) -> Self {
        use ledger::PassLayer;
        match layer {
            PassLayer::None | PassLayer::L0ParseZir | PassLayer::L1ExpandResolve
            | PassLayer::L2CheckTypeckBorrow => Self::Check,
            PassLayer::L3Codegen => Self::Build,
            PassLayer::L4TestParity => Self::Test,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Kind::Check => "check",
            Kind::Build => "build",
            Kind::Test => "test",
        }
    }

    fn parse(s: &str) -> Option<Kind> {
        match s {
            "check" => Some(Kind::Check),
            "build" => Some(Kind::Build),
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
    harness: driver::HarnessOptions,
    suite: Option<Suite>,
    shared_store: bool,
    blaze_home: Option<PathBuf>,
    flagship_manifest: PathBuf,
    fuel_limit: u64,
    json_report: Option<PathBuf>,
    baseline: Option<PathBuf>,
    rustc_repos_dir: Option<PathBuf>,
    only: Vec<String>,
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
            harness: driver::HarnessOptions::default(),
            suite: None,
            shared_store: true,
            blaze_home: None,
            flagship_manifest: PathBuf::from(DEFAULT_FLAGSHIP_MANIFEST),
            fuel_limit: DEFAULT_FUEL_LIMIT,
            json_report: None,
            baseline: None,
            rustc_repos_dir: None,
            only: Vec::new(),
            source: Source::Harness,
            limit: None,
            list: None,
            harness_path: PathBuf::from(DEFAULT_HARNESS_PATH),
            local_cache: PathBuf::new(),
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
    fn selects(&self, name: &str, version: &str) -> bool {
        self.only.is_empty()
            || self.only.iter().any(|selector| match selector.rsplit_once('@') {
                Some((target, revision)) => target == name && revision == version,
                None => selector == name,
            })
    }

    fn effective_limit(&self) -> Option<usize> {
        self.limit.or_else(|| match self.source {
            Source::Top | Source::LocalCache => Some(DEFAULT_TOP_LIMIT),
            Source::Harness | Source::List => {
                (self.suite == Some(Suite::Crater)).then_some(DEFAULT_TOP_LIMIT)
            }
        })
    }

    fn checkpoint_path(&self, validated_root: &Path) -> PathBuf {
        self.checkpoint.clone().unwrap_or_else(|| match self.suite {
            Some(suite) => validated_root.join(format!("checkpoint-{}.jsonl", suite.as_str())),
            None => validated_root.join("checkpoint.jsonl"),
        })
    }
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "dag",
        "order",
        "promote",
        "hermetic_tests",
        "rerun",
        "ratchet",
        "fix_queue",
        "clusters_tab",
        "stall_secs",
        "iteration",
        "cluster",
        "top",
        "sync_mirror",
        "mirror",
        "ledger",
        "target_layer",
        "max_ms_per_kloc",
        "min_anomaly_ms",
        "max_rss_mb_per_kloc",
        "min_anomaly_rss_mb",
        "timeout_ms",
        "shrink",
        "shrink_top",
        "repro_dir",
        "require_valid_rust",
        "ref_rustc",
        "suite",
        "shared_store",
        "blaze_home",
        "flagship_manifest",
        "fuel_limit",
        "json_report",
        "baseline",
        "rustc_repos_dir",
        "only",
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
        let suite =
            f.str_or_null("suite")?.map(|s| Suite::parse(&s).map_err(InputError)).transpose()?;
        let list_raw = f.str_or_null("list")?;
        let default_source = default_source(suite, list_raw.is_some()).as_str();
        let source_raw =
            f.one_of("source", &["harness", "top", "local-cache", "list"], Some(default_source))?;
        let harness = driver::HarnessOptions::from_fields(f)?;
        let source = Source::parse(&source_raw)
            .ok_or_else(|| InputError(format!("{} is invalid: {source_raw}", f.at("source"))))?;

        let limit = if matches!(f.get("limit"), None | Some(Value::Null)) {
            None
        } else {
            let raw = f.int("limit", None)?;
            if raw <= 0 {
                return Err(InputError(format!("{} must be >= 1, not {raw}", f.at("limit"))));
            }
            let n = usize::try_from(raw)
                .map_err(|e| InputError(format!("{} out of range: {raw}: {e}", f.at("limit"))))?;
            Some(n)
        };

        let (source, limit) = harness.top.map_or((source, limit), |top| (Source::Top, Some(top)));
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
            return Err(InputError("field list is required when source is \"list\"".to_owned()));
        }

        let harness_path = PathBuf::from(f.str("harness_path", Some(DEFAULT_HARNESS_PATH))?);
        let local_cache = optional_input_path(f, "local_cache")?.unwrap_or_default();
        let kind_raw = f.one_of("kind", &["check", "build", "test"], Some("check"))?;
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

        let jobs = parse_bounded_usize(f, "jobs", suite_jobs(suite), 1, MAX_JOBS)?;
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
            harness,
            suite,
            shared_store: f.bool("shared_store", Some(true))?,
            blaze_home: optional_input_path(f, "blaze_home")?,
            flagship_manifest: input_path(
                f.str("flagship_manifest", Some(DEFAULT_FLAGSHIP_MANIFEST))?,
                "flagship_manifest",
            )
            .map_err(InputError)?,
            fuel_limit: parse_bounded_u64(f, "fuel_limit", DEFAULT_FUEL_LIMIT, 1, MAX_FUEL_LIMIT)?,
            json_report: optional_input_path(f, "json_report")?,
            baseline: optional_input_path(f, "baseline")?,
            rustc_repos_dir: optional_input_path(f, "rustc_repos_dir")?,
            only: f
                .strs("only")?
                .into_iter()
                .map(validate_selector)
                .collect::<Result<_, _>>()
                .map_err(InputError)?,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Suite {
    Flagship,
    Crater,
    RustcSuites,
}

impl Suite {
    fn parse(value: &str) -> Result<Self, String> {
        match value {
            "flagship" => Ok(Self::Flagship),
            "crater" => Ok(Self::Crater),
            "rustc-suites" => Ok(Self::RustcSuites),
            _ => Err(format!("suite must be flagship|crater|rustc-suites, got {value:?}")),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Flagship => "flagship",
            Self::Crater => "crater",
            Self::RustcSuites => "rustc-suites",
        }
    }
}

fn default_source(suite: Option<Suite>, has_list: bool) -> Source {
    if has_list {
        Source::List
    } else if suite == Some(Suite::Crater) {
        Source::Top
    } else {
        Source::Harness
    }
}

fn suite_jobs(suite: Option<Suite>) -> usize {
    match suite {
        None => DEFAULT_JOBS,
        Some(Suite::Flagship) => host_cores().clamp(1, 10),
        Some(Suite::Crater | Suite::RustcSuites) => host_cores().clamp(1, MAX_JOBS),
    }
}

fn input_path(value: String, field: &str) -> Result<PathBuf, String> {
    if value.trim().is_empty() {
        return Err(format!("{field} must not be empty"));
    }
    Ok(PathBuf::from(value))
}

fn optional_input_path(f: &Fields<'_>, field: &str) -> Result<Option<PathBuf>, InputError> {
    f.str_or_null(field)?.map(|value| input_path(value, field).map_err(InputError)).transpose()
}

fn validate_selector(value: String) -> Result<String, String> {
    match value.rsplit_once('@') {
        Some((name, version)) if !name.trim().is_empty() && !version.trim().is_empty() => Ok(value),
        None if !value.trim().is_empty() => Ok(value),
        Some(_) | None => Err(format!("invalid only selector {value:?}; use a name or name@version")),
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
        .map_err(|e| InputError(format!("{} must be in {min}..={max}, not {raw}: {e}", f.at(name))))?;
    if !(min..=max).contains(&val) {
        return Err(InputError(format!("{} must be in {min}..={max}, not {val}", f.at(name))));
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
        .map_err(|e| InputError(format!("{} must be in {min}..={max}, not {raw}: {e}", f.at(name))))?;
    if !(min..=max).contains(&val) {
        return Err(InputError(format!("{} must be in {min}..={max}, not {val}", f.at(name))));
    }
    Ok(val)
}

fn positive_flag<T>(flag: &str, value: &str, max: T) -> Result<T, String>
where
    T: std::str::FromStr<Err = std::num::ParseIntError> + std::fmt::Display + Ord + From<u8>,
{
    let n = value
        .parse::<T>()
        .map_err(|e| format!("{flag} must be an integer in 1..={max}, got {value:?}: {e}"))?;
    if n < T::from(1) || n > max {
        return Err(format!("{flag} must be in 1..={max}, got {n}"));
    }
    Ok(n)
}

/// Thin CLI flag adapter decoding directly into the canonical [`Args`] struct.
fn parse_cli_flags(argv: &[String]) -> Result<Args, String> {
    let mut args = Args::default();
    let mut source_set = false;
    let mut jobs_set = false;
    let mut i = 0usize;
    while let Some(flag) = argv.get(i).map(String::as_str) {
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            argv.get(*idx).cloned().ok_or_else(|| format!("missing value for {name}"))
        };
        if args.harness.read_flag(flag, &mut i, &next_val)? {
            i += 1;
            continue;
        }
        match flag {
            "--suite" => args.suite = Some(Suite::parse(&next_val(&mut i, flag)?)?),
            "--shared-store" => args.shared_store = true,
            "--isolated-store" => args.shared_store = false,
            "--blaze-home" => args.blaze_home = Some(input_path(next_val(&mut i, flag)?, flag)?),
            "--flagship-manifest" => {
                args.flagship_manifest = input_path(next_val(&mut i, flag)?, flag)?
            }
            "--json-report" => args.json_report = Some(input_path(next_val(&mut i, flag)?, flag)?),
            "--baseline" => args.baseline = Some(input_path(next_val(&mut i, flag)?, flag)?),
            "--rustc-repos-dir" => {
                args.rustc_repos_dir = Some(input_path(next_val(&mut i, flag)?, flag)?)
            }
            "--only" => args.only.push(validate_selector(next_val(&mut i, flag)?)?),
            "--fuel" => {
                args.fuel_limit = positive_flag(flag, &next_val(&mut i, flag)?, MAX_FUEL_LIMIT)?;
            }
            "--source" => {
                let v = next_val(&mut i, "--source")?;
                args.source = Source::parse(&v).ok_or_else(|| {
                    format!("--source must be harness|top|local-cache|list, not {v:?}")
                })?;
                source_set = true;
            }
            "--limit" => {
                args.limit = Some(positive_flag(flag, &next_val(&mut i, flag)?, usize::MAX)?);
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
                args.local_cache = input_path(next_val(&mut i, "--local-cache")?, "--local-cache")?;
            }
            "--kind" => {
                let v = next_val(&mut i, "--kind")?;
                args.kind = Kind::parse(&v)
                    .ok_or_else(|| format!("--kind must be check|build|test, not {v:?}"))?;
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
                args.jobs = positive_flag(flag, &next_val(&mut i, flag)?, MAX_JOBS)?;
                jobs_set = true;
            }
            "--blaze-workers" => {
                args.blaze_workers =
                    positive_flag(flag, &next_val(&mut i, flag)?, MAX_BLAZE_WORKERS)?;
            }
            "--store-shards" => {
                args.store_shards =
                    positive_flag(flag, &next_val(&mut i, flag)?, MAX_STORE_SHARDS)?;
            }
            "--timeout-secs" => {
                args.timeout_secs =
                    positive_flag(flag, &next_val(&mut i, flag)?, MAX_TIMEOUT_SECS)?;
            }
            "--max-tmpfs-gib" => {
                args.max_tmpfs_gib =
                    positive_flag(flag, &next_val(&mut i, flag)?, MAX_TMPFS_GIB)?;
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
    if !source_set {
        args.source = default_source(args.suite, args.list.is_some());
    }
    if let Some(top) = args.harness.top {
        args.source = Source::Top;
        args.limit = Some(top);
    }
    if !jobs_set {
        args.jobs = suite_jobs(args.suite);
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

/// On Linux, checks the scratch mount before writing any corpus data.
fn check_linux_tmpfs_mount(root: &Path, shared_store: bool) -> Result<(), String> {
    if !cfg!(target_os = "linux") {
        return Ok(());
    }
    let mounts =
        std::fs::read_to_string("/proc/mounts").map_err(|e| format!("read /proc/mounts: {e}"))?;
    let mut best_mount = "";
    let mut best_fstype = "";
    for ancestor in root.ancestors() {
        match std::fs::canonicalize(ancestor) {
            Ok(resolved) if resolved == ancestor => break,
            Ok(resolved) => {
                return Err(format!(
                    "scratch path {} resolves to {}",
                    ancestor.display(),
                    resolved.display()
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("resolve {}: {e}", ancestor.display())),
        }
    }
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
    // Shared runs can use disk-backed scratch under /tmp when /dev/shm is unavailable.
    let [tmp_prefix, _] = ALLOWED_TMPFS_PREFIXES;
    if best_fstype != "tmpfs" && !(shared_store && root.starts_with(tmp_prefix)) {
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
    estimated_weight: u64,
    project: Option<Project>,
}

impl CrateSpec {
    fn id(&self) -> String {
        format!("{}@{}", self.name, self.version)
    }

    /// Keep the compressed-size proxy out of measured LOC and resource reports.
    /// Zero asks the scheduler to use the separate package weight.
    fn schedule_loc(&self, prior_loc: u64) -> u64 {
        if prior_loc != 0 {
            return prior_loc;
        }
        let Some(path) = &self.tarball else { return 0 };
        match std::fs::metadata(path) {
            Ok(meta) => (meta.len() / 40).max(1),
            Err(error) => {
                write_stderr(&format!(
                    "{SCRIPT}: cannot estimate size of {}: {error}, using package weight\n",
                    path.display(),
                ));
                0
            }
        }
    }

    fn registry(name: String, version: String, tarball: Option<PathBuf>) -> Self {
        Self {
            estimated_weight: estimate_crate_weight(&name),
            name,
            version,
            tarball,
            project: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FlagshipRepo {
    name: String,
    repo: String,
    tag: String,
    rev: String,
    weight: u64,
    check_args: Vec<String>,
    env: Vec<(String, OsString)>,
}

fn valid_registry_token(value: &str) -> bool {
    !value.is_empty()
        && value != "."
        && value != ".."
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'+'))
}

fn valid_crate_name(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_alphanumeric)
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

fn parse_flagship_manifest(text: &str) -> Result<Vec<FlagshipRepo>, String> {
    let mut repos = Vec::new();
    let mut names = BTreeSet::new();
    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let invalid =
            |field: &str| format!("flagship manifest line {}: invalid {field}", index + 1);
        let columns: Vec<_> = line.split('|').map(str::trim).collect();
        let [name, repo, tag, rev, weight, check_args, env] = columns.as_slice() else {
            return Err(invalid("column count (expected seven)"));
        };
        if !valid_crate_name(name) || !names.insert(*name) {
            return Err(invalid("name (must be a unique path component)"));
        }
        if !repo
            .split_once('/')
            .is_some_and(|(owner, name)| valid_registry_token(owner) && valid_registry_token(name))
        {
            return Err(invalid("repo (expected GitHub owner/repository)"));
        }
        if tag.is_empty() {
            return Err(invalid("tag"));
        }
        if rev.len() != 40 || !rev.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(invalid("rev (expected 40 hexadecimal digits)"));
        }
        let weight =
            weight.parse::<u64>().ok().filter(|n| *n > 0).ok_or_else(|| invalid("weight"))?;
        let check_args = if *check_args == "-" {
            Vec::new()
        } else {
            check_args.split_whitespace().map(str::to_owned).collect()
        };
        let mut extra_env = Vec::new();
        if *env != "-" {
            let mut keys = BTreeSet::new();
            for entry in env.split(',') {
                let (key, value) = entry
                    .trim()
                    .split_once('=')
                    .ok_or_else(|| invalid("env (expected KEY=VALUE)"))?;
                let valid =
                    key.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
                        && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
                if !valid || value.contains('\0') || !keys.insert(key) {
                    return Err(invalid("env key/value"));
                }
                extra_env.push((key.to_owned(), OsString::from(value)));
            }
        }
        repos.push(FlagshipRepo {
            name: (*name).to_owned(),
            repo: (*repo).to_owned(),
            tag: (*tag).to_owned(),
            rev: rev.to_ascii_lowercase(),
            weight,
            check_args,
            env: extra_env,
        });
    }
    Ok(repos)
}

fn load_flagship_manifest(path: &Path) -> Result<Vec<FlagshipRepo>, String> {
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    parse_flagship_manifest(&text).map_err(|e| format!("{}: {e}", path.display()))
}

fn schedule_flat(
    pending: Vec<CrateSpec>,
    order: scheduler::ScheduleOrder,
    baseline: &[CrateResult],
) -> Vec<CrateSpec> {
    let prior: BTreeMap<_, _> = baseline
        .iter()
        .map(|row| ((row.name.as_str(), row.version.as_str()), row.wall_ms))
        .collect();
    // Enumerate before sorting to retain the source's download rank after checkpoint filtering.
    let mut ranked: Vec<_> = pending
        .into_iter()
        .enumerate()
        .map(|(download_rank, spec)| {
            let meta = scheduler::CrateScheduleMeta {
                loc: spec.schedule_loc(0),
                prior_elapsed_ms: prior.get(&(spec.name.as_str(), spec.version.as_str())).copied()
                    .filter(|ms| *ms != 0),
                download_rank,
                weight: spec.estimated_weight,
            };
            ((order.key(0, &meta), spec.id()), spec)
        })
        .collect();
    ranked.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    ranked.into_iter().map(|(_, spec)| spec).collect()
}

fn estimate_crate_weight(name: &str) -> u64 {
    match name {
        "reth" => 1000,
        "bevy" | "polars" | "wasmtime" | "rust-analyzer" => 950,
        "helix" | "freya" | "arrow" | "wgpu" => 700,
        "tokio" | "diesel" | "sqlx" | "nalgebra" => 500,
        "hyper" | "tonic" | "axum" | "clap" | "regex-automata" => 350,
        "syn" | "serde" | "regex" => 200,
        name if name.starts_with("aws-sdk-") || name.starts_with("cranelift-") => 600,
        _ => 100,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Checkpoint {
    kind: Kind,
    blaze_binary_digest: String,
    rev: String,
    execution_profile: String,
}

impl Checkpoint {
    fn profile(spec: &CrateSpec, args: &Args) -> String {
        match &spec.project {
            Some(Project::Flagship(repo)) => {
                // Frame each field independently, retaining argument order and non-UTF8 values.
                let mut hash = blaze_sha256::Sha256::new();
                let mut field = |tag: u8, bytes: &[u8]| {
                    hash.update(&[tag]).update(&bytes.len().to_le_bytes()).update(bytes);
                };
                field(0, repo.rev.as_bytes());
                for arg in &repo.check_args {
                    field(1, arg.as_bytes());
                }
                for (key, value) in &repo.env {
                    field(2, key.as_bytes());
                    field(3, value.as_encoded_bytes());
                }
                format!("{} flagship={}", driver::execution_profile(args), blaze_hex::Hex(&hash.finish()))
            }
            // Mutable local files and archives have no content proof.
            Some(Project::Ui(_) | Project::Glacier(_) | Project::Perf(_)) => String::new(),
            None if spec.tarball.is_some() || args.harness.mirror_dir().is_some()
                || spec.version == "local" => String::new(),
            None => driver::execution_profile(args),
        }
    }

    fn new(spec: &CrateSpec, args: &Args, digest: &str) -> Self {
        let rev = match &spec.project {
            Some(Project::Flagship(repo)) => &repo.rev,
            Some(Project::Ui(_) | Project::Glacier(_) | Project::Perf(_)) | None => &spec.version,
        };
        Self {
            kind: Kind::from_target(driver::effective_target_layer(args)),
            blaze_binary_digest: digest.to_owned(),
            rev: rev.clone(),
            execution_profile: Self::profile(spec, args),
        }
    }
}

/// One completed crate checkpoint row.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CrateResult {
    fail_kind: Option<ledger::FailKind>,
    stages: Option<ledger::StageEvidence>,
    checkpoint: Option<Checkpoint>,
    name: String,
    version: String,
    status: Status,
    exit_code: i32,
    wall_ms: u64,
    warm_ms: Option<u64>,
    rss_bytes: u64,
    first_error: String,
    signature: String,
}

impl CrateResult {
    fn reusable_for(&self, identity: &Checkpoint) -> bool {
        // A local checkout has no immutable revision.
        !identity.execution_profile.is_empty() && self.checkpoint.as_ref() == Some(identity)
    }

    fn to_json_line(&self) -> String {
        json::to_string(&self.to_json_value())
    }

    fn to_json_value(&self) -> Value {
        let mut obj = json::map();
        obj.put("name", json::text(&self.name));
        obj.put("version", json::text(&self.version));
        obj.put("status", json::text(self.status.as_str()));
        obj.put("exit_code", json::of(&self.exit_code));
        obj.put("wall_ms", json::of(&self.wall_ms));
        if let Some(warm_ms) = self.warm_ms {
            obj.put("warm_ms", json::of(&warm_ms));
        }
        obj.put("rss_bytes", json::of(&self.rss_bytes));
        obj.put("first_error", json::text(&self.first_error));
        obj.put("signature", json::text(&self.signature));
        if let Some(failure) = &self.fail_kind {
            obj.put("fail_kind", failure.to_json_value());
        }
        if let Some(stages) = self.stages {
            stages.write(&mut obj);
        }
        if let Some(identity) = &self.checkpoint {
            obj.put("kind", json::text(identity.kind.as_str()));
            obj.put("blaze_binary_digest", json::text(&identity.blaze_binary_digest));
            obj.put("rev", json::text(&identity.rev));
            obj.put("execution_profile", json::text(&identity.execution_profile));
        }
        Value::Map(obj)
    }

    fn from_json_line(line: &str) -> Result<CrateResult, String> {
        let val = json::parse(line).map_err(|e| format!("invalid JSON: {e}"))?;
        Self::from_json_value(&val)
    }

    fn from_json_value(value: &Value) -> Result<CrateResult, String> {
        let Value::Map(obj) = value else {
            return Err("result row must be a JSON object".to_owned());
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
        let status =
            Status::parse(&status_raw).ok_or_else(|| format!("unknown status `{status_raw}`"))?;
        let exit_code_i64 = obj
            .get("exit_code")
            .and_then(Value::as_i64)
            .ok_or_else(|| "missing or non-int field `exit_code`".to_owned())?;
        let exit_code = i32::try_from(exit_code_i64)
            .map_err(|e| format!("exit_code out of range: {exit_code_i64}: {e}"))?;
        let wall_ms = obj
            .get("wall_ms")
            .and_then(Value::as_u64)
            .ok_or_else(|| "missing or non-unsigned field `wall_ms`".to_owned())?;
        let warm_ms = match obj.get("warm_ms") {
            None | Some(Value::Null) => None,
            Some(value) => {
                Some(value.as_u64().ok_or_else(|| "non-unsigned field `warm_ms`".to_owned())?)
            }
        };
        let rss_bytes = obj.get("rss_bytes").and_then(Value::as_u64).unwrap_or(0);
        let first_error = obj.get("first_error").and_then(Value::as_str).unwrap_or("").to_owned();
        let signature = obj.get("signature").and_then(Value::as_str).unwrap_or("").to_owned();
        let checkpoint = obj.get("kind").and_then(Value::as_str).and_then(Kind::parse)
            .map(|kind| {
                let optional = |key: &str| {
                    obj.get(key).and_then(Value::as_str).unwrap_or_default().to_owned()
                };
                Checkpoint {
                    kind,
                    blaze_binary_digest: optional("blaze_binary_digest"),
                    rev: optional("rev"),
                    execution_profile: optional("execution_profile"),
                }
            });
        Ok(CrateResult {
            fail_kind: obj.get("fail_kind").map(ledger::FailKind::from_json_value).transpose()?,
            stages: obj.get("pass_layer").map(|_| ledger::StageEvidence::read(obj)).transpose()?,
            checkpoint,
            name,
            version,
            status,
            exit_code,
            wall_ms,
            warm_ms,
            rss_bytes,
            first_error,
            signature,
        })
    }
}

/// Captured host environment variables read once at startup.
struct HostEnv {
    user_home: PathBuf,
    blaze_home: Option<PathBuf>,
    path: OsString,
    sdkroot: Option<OsString>,
}

impl HostEnv {
    #[expect(
        clippy::disallowed_methods,
        reason = "corpus captures host home, store, executable path and SDK once to construct explicit child environments"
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
        let blaze_home =
            std::env::var_os("BLAZE_HOME").filter(|v| !v.is_empty()).map(PathBuf::from);
        Ok(HostEnv { user_home, blaze_home, path, sdkroot })
    }

    fn child_env_for_store(
        &self,
        shared_blaze_home: Option<&Path>,
        isolated_home: &Path,
        cargo_home: &Path,
        fuel_limit: u64,
    ) -> Vec<(&'static str, OsString)> {
        let blaze_home = shared_blaze_home
            .map_or_else(|| isolated_home.join(blaze_paths::ROOT), Path::to_path_buf);
        let home = if shared_blaze_home.is_some() { &self.user_home } else { isolated_home };
        let mut env = Vec::with_capacity(10);
        env.push(("HOME", home.as_os_str().to_os_string()));
        env.push((blaze_paths::env_vars::BLAZE_HOME, blaze_home.into_os_string()));
        env.push(("CARGO_HOME", cargo_home.as_os_str().to_os_string()));
        env.push(("PATH", self.path.clone()));
        env.push(("TERM", OsString::from("dumb")));
        env.push(("LANG", OsString::from("C.UTF-8")));
        env.push(("BLAZE_NO_DAEMON", OsString::from("1")));
        env.push(("BLAZE_FUEL_LIMIT", OsString::from(fuel_limit.to_string())));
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
                let absolute = std::path::absolute(path)?;
                let p_str = absolute.to_str().ok_or(err)?;
                let ran = run_within(
                    &["/bin/chmod", "-R", "u+w", p_str],
                    Path::new("/"),
                    Duration::from_secs(15),
                ).map_err(std::io::Error::other)?
                    .ok_or_else(|| std::io::Error::other(format!("chmod timed out: {p_str}")))?;
                if ran.status != 0 {
                    return Err(std::io::Error::other(format!("chmod {p_str}: {}", ran.err())));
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
        // Other workers clean up their own workspaces during the measurement.
        let entries = match std::fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(e) if dir != root && e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => fail(SCRIPT, &format!("measure {}: {e}", dir.display())),
        };
        for entry in entries {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => fail(SCRIPT, &format!("measure entry in {}: {e}", dir.display())),
            };
            let path = entry.path();
            let meta = match std::fs::symlink_metadata(&path) {
                Ok(meta) => meta,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => fail(SCRIPT, &format!("measure {}: {e}", path.display())),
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

fn copy_tree_no_symlinks(src: &Path, dst: &Path, depth: usize) -> Result<(), String> {
    if depth > MAX_COPY_DEPTH {
        return Err(format!("copy depth exceeded {MAX_COPY_DEPTH} at {}", src.display()));
    }
    std::fs::create_dir_all(dst).map_err(|e| format!("failed to create {}: {e}", dst.display()))?;
    let entries =
        std::fs::read_dir(src).map_err(|e| format!("failed to read {}: {e}", src.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error in {}: {e}", src.display()))?;
        let sp = entry.path();
        let dp = dst.join(entry.file_name());
        let meta = std::fs::symlink_metadata(&sp)
            .map_err(|e| format!("stat failed on {}: {e}", sp.display()))?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            copy_tree_no_symlinks(&sp, &dp, depth + 1)?;
        } else if meta.is_file() {
            if !dp.exists() {
                std::fs::copy(&sp, &dp).map_err(|e| {
                    format!("failed to copy {} -> {}: {e}", sp.display(), dp.display())
                })?;
            }
        }
    }
    Ok(())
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
    let rel_link = link_path.strip_prefix(src_root).map_err(|e| {
        format!(
            "symlink {} is outside source root {}: {e}",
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
    if let Some(prefix_dir) = bin_path.parent().and_then(Path::parent).filter(|_| bin_path.is_file()) {
        candidates.push(prefix_dir.join(blaze_paths::home::names::TOOLCHAIN));
    }
    candidates
        .push(host.user_home.join(blaze_paths::ROOT).join(blaze_paths::home::names::TOOLCHAIN));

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
        Value::List(items) => items.as_slice(),
        Value::Map(map) => map
            .get("crates")
            .and_then(Value::as_list)
            .ok_or_else(|| "JSON object must contain a `crates` array".to_owned())?,
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) =>
            return Err("crates JSON must be an array or an object with `crates`".to_owned()),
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
        if !valid_crate_name(name)
            || !valid_registry_token(version)
            || SemVer::parse(version).is_none()
        {
            return Err(format!("crates[{idx}] has an invalid crate name or version"));
        }
        if seen.insert(name.to_owned()) {
            out.push(CrateSpec::registry(name.to_owned(), version.to_owned(), None));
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
            parts.next().zip(parts.next())
        };
        let Some((name, version)) = pair else {
            return Err(format!(
                "{}:{}: expected `<name> <version>`, `<name>@<version>`, or `<name>=<version>`",
                path.display(),
                idx + 1
            ));
        };
        if !valid_crate_name(name)
            || !valid_registry_token(version)
            || SemVer::parse(version).is_none()
        {
            return Err(format!("{}:{}: invalid crate name or version", path.display(), idx + 1));
        }
        if seen.insert(name.to_owned()) {
            out.push(CrateSpec::registry(name.to_owned(), version.to_owned(), None));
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
        .map_err(|e| format!("invalid HTTP status trailer from curl: {code_str:?}: {e}"))?;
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
    if let Some(parent) = cache.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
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
    publish_cache(cache, &content)
}

fn publish_cache(cache: &Path, content: &str) -> Result<(), String> {
    atomic::write(cache, content.as_bytes())
        .map_err(|e| format!("write cache {}: {e}", cache.display()))
}

/// Fetches Top-N crates.io packages by downloads using `curl` with polite 1 req/sec pacing,
/// retry/backoff on HTTP 429/5xx, and cached `<root>/top-N.txt` resume support.
fn load_top_crates(limit: usize, cache_list: Option<&Path>) -> Result<Vec<CrateSpec>, String> {
    if let Some(cache) = cache_list {
        if cache.try_exists().map_err(|e| format!("inspect {}: {e}", cache.display()))? {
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
    }

    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let expected_pages = 1 + limit.saturating_sub(1) / CRATES_IO_PAGE_SIZE;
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
        if b == b'-' && bytes.get(idx + 1).is_some_and(u8::is_ascii_digit) {
            let name = stem.get(..idx)?;
            let version = stem.get(idx + 1..)?;
            if valid_crate_name(name)
                && valid_registry_token(version)
                && SemVer::parse(version).is_some()
            {
                return Some((name.to_owned(), version.to_owned()));
            }
        }
    }
    None
}

/// Scans the local registry cache read-only for `*.crate` tarballs.
fn load_local_cache_crates(
    cache_dir: &Path,
    limit: Option<usize>,
    args: &Args,
) -> Result<Vec<CrateSpec>, String> {
    if !cache_dir.is_dir() {
        return Err(format!("local cache directory does not exist: {}", cache_dir.display()));
    }
    let mut best: BTreeMap<String, (String, PathBuf)> = BTreeMap::new();
    let mut stack = vec![cache_dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|e| format!("scan {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("read entry in {}: {e}", dir.display()))?;
            let path = entry.path();
            let meta = std::fs::symlink_metadata(&path)
                .map_err(|e| format!("stat {}: {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_file() {
                let Some((name, version)) = path.file_name().and_then(|s| s.to_str())
                    .and_then(parse_crate_tarball_filename)
                    .filter(|(name, version)| args.selects(name, version))
                else {
                    continue;
                };
                let replace = match best.get(&name) {
                    None => true,
                    Some((cur_ver, cur_path)) => SemVer::parse(&version)
                        .cmp(&SemVer::parse(cur_ver))
                        .then_with(|| cur_path.cmp(&path))
                        .is_gt(),
                };
                if replace {
                    best.insert(name, (version, path));
                }
            }
        }
    }
    let mut out: Vec<CrateSpec> = best
        .into_iter()
        .map(|(name, (version, tarball))| CrateSpec::registry(name, version, Some(tarball)))
        .collect();
    if let Some(max) = limit {
        out.truncate(max);
    }
    Ok(out)
}

/// Loads already-completed crates from a JSONL checkpoint file.
fn load_checkpoint(path: &Path) -> Result<BTreeMap<(String, String), CrateResult>, String> {
    let mut completed = BTreeMap::new();
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(completed),
        Err(e) => return Err(format!("failed to read checkpoint {}: {e}", path.display())),
    };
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
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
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
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.next_if_eq(&'[').is_some() {
            for code in chars.by_ref() {
                if ('@'..='~').contains(&code) {
                    break;
                }
            }
            continue;
        }
        out.push(ch);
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

fn is_fuel_exhaustion(lower: &str) -> bool {
    lower.lines().any(|line| {
        !is_non_fatal_warning_line(line)
            && (line.contains("fuel exhausted")
                || line.contains("out of fuel")
                || line.contains("exceeded fuel limit")
                || line.contains("fuel limit exceeded"))
    })
}

// A successful program may print arbitrary prose. Require a diagnostic prefix
// on the same line, and never replace a terminating signal with a fuel error.
fn fuel_failure(lower: &str, exit_code: i32) -> bool {
    if exit_code < 0 || exit_code >= 128 {
        return false;
    }
    lower.lines().map(str::trim_start).any(|line| {
        (exit_code != 0 || line.starts_with("blaze:") || line.starts_with("error:")
            || line.starts_with("error[") || line.starts_with("note:"))
            && is_fuel_exhaustion(line)
    })
}

/// Warnings that must never mask a compile or refusal error.
fn is_non_fatal_warning_line(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("warning:") || t.starts_with("warning[")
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

    if let Some(line) = signal_lines.iter().find(|line| is_fuel_exhaustion(&line.to_ascii_lowercase()))
    {
        return truncate_chars(&collapse_whitespace(line), MAX_FIRST_ERROR_CHARS);
    }

    // Priority 1: panics, ICEs, fatal aborts.
    for (idx, line) in signal_lines.iter().enumerate() {
        if is_panic_or_crash_line(line) {
            if let Some(next) = signal_lines.get(idx + 1).filter(|next| {
                line.contains("panicked at")
                    && !ledger::is_diagnostic_note(next)
                    && !next.starts_with("stack backtrace:")
            }) {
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
            || lower.contains("has no names record this command")
            || lower.contains("the names record of crate")
            || lower.contains("check scope could not be made")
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
            let clean = strip_ansi(combined);
            let lower_all = clean.to_ascii_lowercase();
            if fuel_failure(&lower_all, m.status) {
                return (Status::CompileErr, m.status);
            }
            if m.status == 0 {
                return if clean.lines().any(is_panic_or_crash_line) {
                    (Status::CrashSignal, 0)
                } else {
                    (Status::Ok, 0)
                };
            }
            let lower_first = first_error.lines().next().unwrap_or_default().trim().to_ascii_lowercase();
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
            if ledger::has_compiler_error(&lower_all) || ledger::has_compiler_error(&lower_first)
                || lower_first.starts_with("note:") || lower_first.starts_with("help:")
            {
                return (Status::CompileErr, m.status);
            }
            if is_fetch_error(&lower_first) {
                return (Status::FetchErr, m.status);
            }
            if ledger::explicit_platform_error(&lower_first, std::env::consts::OS)
                || is_platform_skip(&lower_first, std::env::consts::OS)
            {
                return (Status::SkippedPlatform, m.status);
            }
            (Status::CompileErr, m.status)
        }
    }
}

fn is_fetch_error(lower: &str) -> bool {
    lower.contains("no matching package named")
        || (lower.contains("failed to get") && lower.contains("as a dependency"))
        || (["failed to fetch", "failed to download", "failed to update", "failed to clone",
            "unable to update", "checksum mismatch", "offline mode"]
            .iter().any(|marker| lower.contains(*marker))
            && ["crates.io", "registry", "sparse index", "git repository", "git+", ".git",
                "github.com/", "dependency", ".crate", "failed to download `"]
                .iter().any(|source| lower.contains(*source)))
}

fn is_platform_skip(lower_first: &str, host_os: &str) -> bool {
    // A foreign name in a crate or source path before the diagnostic is insufficient.
    [
        "only supported on",
        "only compiles on",
        "unsupported target",
        "unsupported platform",
        "unsupported os",
    ]
    .iter()
    .any(|marker| {
        lower_first.split_once(*marker).is_some_and(|(_, targets)| {
            ledger::mentions_foreign_platform(targets, host_os)
                && ledger::mentions_foreign_platform(lower_first, host_os)
        })
    })
}

/// Replaces path tokens, hex addresses, hashes, thread names, AST node indices, and backticked
/// identifiers so identical failure modes across distinct crates collapse into one crisp Pareto cluster.
fn normalize_error_text(raw: &str) -> String {
    let clean = collapse_whitespace(&strip_ansi(raw));
    let lower = clean.to_ascii_lowercase();
    if is_fuel_exhaustion(&lower) {
        return "fuel exhausted".to_owned();
    }
    if let Some((_, cause)) = lower.split_once("has no names record this command") {
        let cause = if cause.contains("`cratescope` task failed") {
            "crate scope task failed"
        } else if cause.contains("no `names` task") {
            "no names task"
        } else if cause.contains("`names` task failed") {
            "names task failed"
        } else {
            "missing names record"
        };
        return format!("ScopeRefusal: {cause}");
    }
    let scope = lower
        .find("the names record of crate")
        .and_then(|start| {
            lower.get(start..)?.find("could not be read:").map(|offset| {
                (
                    "ScopeRefusal: names record could not be read",
                    start + offset + "could not be read:".len(),
                )
            })
        })
        .or_else(|| {
            lower.find("check scope could not be made:").map(|start| {
                (
                    "ScopeRefusal: check scope could not be made",
                    start + "check scope could not be made:".len(),
                )
            })
        });
    if let Some((label, cause)) = scope.and_then(|(label, start)| {
        clean.get(start..).map(|tail| (label, tail))
    }) {
        let cause = cause.split(" (engine_bodies.rs").next().unwrap_or("").trim();
        return truncate_chars(
            &format!("{label}: {}", normalize_diagnostic(cause)),
            MAX_SIGNATURE_CHARS,
        );
    }
    normalize_diagnostic(&clean)
}

fn normalize_diagnostic(clean: &str) -> String {
    let clean = normalize_panic_thread_name(clean);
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
                let normalized = normalize_token(&inner);
                if normalized != inner {
                    backtick_norm.push('`');
                    backtick_norm.push_str(&normalized);
                    backtick_norm.push('`');
                } else if inner.len() <= 3 && inner.chars().all(|c| !c.is_alphanumeric()) {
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
    if let Some((_, after_body)) = cur.strip_prefix("note: `")
        .and_then(|note| note.split_once("`: body `"))
    {
        if let Some((_, message)) = after_body.split_once("`: ") {
            cur = message;
        }
    }
    if let Some((message, _)) = cur.split_once(", range: Range {") {
        cur = message;
    }
    // Normalize `PTy(11)` / `PExpr(42)` / `PPat(7)` / `PStmt(3)` / `ItemKey(123)` node numbers.
    let mut out = String::with_capacity(cur.len());
    let bytes = cur.as_bytes();
    let mut i = 0usize;
    while let Some(rest) = cur.get(i..) {
        let mut matched = false;
        for tag in [
            "PTy(", "PExpr(", "PPat(", "PStmt(", "PItem(", "Local(", "Block(", "ItemKey(", "DefId(",
        ] {
            if rest.starts_with(tag) {
                let num_start = i + tag.len();
                let mut num_end = num_start;
                while bytes.get(num_end).is_some_and(u8::is_ascii_digit) {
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
            if let Some(ch) = rest.chars().next() {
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
    let Some((prefix, thread)) = s.split_once("thread '") else {
        return s.to_owned();
    };
    let Some((_, suffix)) = thread.split_once("' panicked") else {
        return s.to_owned();
    };
    format!("{prefix}thread '<thread>' panicked{suffix}")
}

fn normalize_token(tok: &str) -> String {
    let start = tok.trim_start_matches(['(', '[', '"', '\'', '=']);
    let prefix = tok.strip_suffix(start).unwrap_or("");
    let trimmed = start.trim_end_matches([',', ';', ')', ']', ':', '"', '\'']);
    let suffix = start.strip_prefix(trimmed).unwrap_or("");
    let absolute = (trimmed.starts_with('/') && trimmed.len() > 1)
        || matches!(trimmed.as_bytes(), [drive, b':', b'\\' | b'/', ..] if drive.is_ascii_alphabetic());
    if let Some((file, _)) = trimmed.split_once(".rs:").filter(|(_, location)| {
        location.split(':').all(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()))
    }) {
        let path = file.replace('\\', "/");
        if let Some(file_tail) =
            path.find("crates/blaze-").and_then(|pos| path.get(pos..)).filter(|file| file.contains("/src/"))
        {
            return format!("{prefix}{file_tail}.rs:<line>{suffix}");
        }
        return format!("{prefix}<src>.rs:<line>{suffix}");
    }
    if absolute || trimmed.starts_with("src/") || trimmed.starts_with("src\\") {
        return format!("{prefix}<path>{suffix}");
    }
    let mut location = trimmed.rsplitn(3, ':');
    if let (Some(column), Some(line), Some(label)) =
        (location.next(), location.next(), location.next())
    {
        if !column.is_empty() && column.bytes().all(|b| b.is_ascii_digit())
            && !line.is_empty() && line.bytes().all(|b| b.is_ascii_digit())
        {
            return format!("{prefix}{label}:<line>{suffix}");
        }
    }
    if trimmed.strip_prefix("0x").is_some_and(|digits| {
        digits.len() >= 4 && digits.bytes().all(|b| b.is_ascii_hexdigit())
    }) {
        return format!("{prefix}0x<hex>{suffix}");
    }
    if matches!(trimmed.len(), 32 | 40 | 64) && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return format!("{prefix}<hash>{suffix}");
    }
    if trimmed.match_indices(['@', '-']).any(|(i, sep)| {
        let (Some(name), Some(version)) = (trimmed.get(..i), trimmed.get(i + sep.len()..)) else {
            return false;
        };
        !name.is_empty()
            && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
            && version.split_once('.').is_some_and(|(major, rest)| {
                !major.is_empty()
                    && major.bytes().all(|b| b.is_ascii_digit())
                    && rest.as_bytes().first().is_some_and(u8::is_ascii_digit)
            })
    }) {
        return format!("{prefix}<crate>@<version>{suffix}");
    }
    // Pure integers > 1 digit (counts, line numbers, offsets) -> `<n>` (keep small codes like 0/1/2).
    if trimmed.len() >= 2 && trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return format!("{prefix}<n>{suffix}");
    }
    tok.to_owned()
}

/// Computes the canonical Pareto cluster key for one crate result.
fn normalize_signature(
    status: Status,
    exit_code: i32,
    first_error: &str,
    timeout_secs: u64,
) -> String {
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
        let valid_identifiers = |text: &str, prerelease: bool| {
            text.split('.').all(|id| {
                !id.is_empty()
                    && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                    && !(prerelease && id.len() > 1 && id.starts_with('0')
                        && id.bytes().all(|b| b.is_ascii_digit()))
            })
        };
        let no_build = match raw.split_once('+') {
            Some((version, build)) if valid_identifiers(build, false) => version,
            Some(_) => return None,
            None => raw,
        };
        let (core, pre) = match no_build.split_once('-') {
            Some((c, p)) if valid_identifiers(p, true) => (c, Some(p.to_owned())),
            Some(_) => return None,
            None => (no_build, None),
        };
        let number = |s: &str| {
            if s.len() > 1 && s.starts_with('0') {
                return None;
            }
            s.parse::<u64>().ok()
        };
        let mut parts = core.split('.');
        let major = number(parts.next()?)?;
        let minor = number(parts.next()?)?;
        let patch = number(parts.next()?)?;
        if parts.next().is_some() {
            return None;
        }
        Some(SemVer { major, minor, patch, pre })
    }

    fn cmp_ver(&self, other: &SemVer) -> std::cmp::Ordering {
        // Canonical numeric identifiers have no leading zeros. Compare by length
        // then digits so even identifiers wider than u64 sort numerically.
        fn key(id: &str) -> (bool, usize, &str) {
            let numeric = id.bytes().all(|b| b.is_ascii_digit());
            (!numeric, if numeric { id.len() } else { 0 }, id)
        }
        (self.major, self.minor, self.patch, self.pre.is_none())
            .cmp(&(other.major, other.minor, other.patch, other.pre.is_none()))
            .then_with(|| {
                let a = self.pre.as_deref().unwrap_or("");
                let b = other.pre.as_deref().unwrap_or("");
                a.split('.').map(key).cmp(b.split('.').map(key))
            })
    }
}

impl Ord for SemVer {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cmp_ver(other)
    }
}

impl PartialOrd for SemVer {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Evaluates whether `ver` satisfies one Cargo SemVer requirement string (e.g. `^1.2`, `>=0.4, <2`, `~1.0.3`, `*`).
fn semver_matches(req: &str, ver: &SemVer) -> bool {
    // Range membership and prerelease admission apply to the entire conjunction.
    let mut admitted = ver.pre.is_none();
    req.split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .all(|part| comparator_matches(part, ver, &mut admitted))
        && admitted
}

fn comparator_matches(s: &str, ver: &SemVer, admitted: &mut bool) -> bool {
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
        Some((core, _)) => {
            let Some(target) = SemVer::parse(rest) else { return false };
            *admitted |= (target.major, target.minor, target.patch)
                == (ver.major, ver.minor, ver.patch);
            (core, target.pre)
        }
        None => (no_build, None),
    };
    let nums: Vec<&str> = core.split('.').collect();
    let parse_num = |idx: usize| -> Option<u64> {
        let tok = *nums.get(idx)?;
        if tok == "*" || tok == "x" || tok == "X" { None } else { tok.parse::<u64>().ok() }
    };
    let Some(major) = parse_num(0) else {
        return matches!(s, "*" | "x" | "X");
    };
    if nums.len() > 3 || nums.iter().any(|part| {
        !matches!(*part, "*" | "x" | "X") && part.parse::<u64>().is_err()
    }) {
        return false;
    }
    let minor = parse_num(1);
    let patch = parse_num(2);
    if minor.is_none() && patch.is_some() {
        return false;
    }
    // Bare wildcard requirements constrain the specified prefix, unlike explicit caret ranges.
    let op = if rest == s && nums.iter().any(|n| matches!(*n, "*" | "x" | "X")) {
        "="
    } else {
        op
    };
    let target = SemVer { major, minor: minor.unwrap_or(0), patch: patch.unwrap_or(0), pre };

    match op {
        ">=" => ver.cmp_ver(&target) != std::cmp::Ordering::Less,
        ">" => match (minor, patch) {
            (None, None | Some(_)) => ver.major > major,
            (Some(m), None) => (ver.major, ver.minor) > (major, m),
            (Some(_), Some(_)) => ver.cmp_ver(&target) == std::cmp::Ordering::Greater,
        },
        "<=" => match (minor, patch) {
            (None, None | Some(_)) => ver.major <= major,
            (Some(m), None) => (ver.major, ver.minor) <= (major, m),
            (Some(_), Some(_)) => ver.cmp_ver(&target) != std::cmp::Ordering::Greater,
        },
        "<" => ver.cmp_ver(&target) == std::cmp::Ordering::Less,
        "=" => match (minor, patch) {
            (None, None | Some(_)) => ver.major == major,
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
    target: Option<String>,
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
    if !valid_crate_name(crate_name) {
        fail(SCRIPT, &format!("invalid sparse index crate name {crate_name:?}"));
    }
    let lower = crate_name.to_ascii_lowercase();
    match lower.as_bytes() {
        [] => fail(SCRIPT, "empty sparse index crate name"),
        [_] => format!("1/{lower}"),
        [_, _] => format!("2/{lower}"),
        [a, _, _] => format!("3/{}/{lower}", char::from(*a)),
        [a, b, c, d, ..] => format!(
            "{}{}/{}{}/{lower}", char::from(*a), char::from(*b), char::from(*c), char::from(*d)
        ),
    }
}

fn parse_sparse_index_ndjson(text: &str, expected: &str) -> Result<Vec<IndexVersion>, String> {
    let mut out = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let invalid = |field: &str| format!("sparse index {expected} line {}: invalid {field}", index + 1);
        let obj = json::parse(trimmed)
            .map_err(|e| invalid(&format!("JSON: {e}")))?
            .into_map().ok_or_else(|| invalid("record"))?;
        let name = obj.get("name").and_then(Value::as_str)
            .filter(|s| s.eq_ignore_ascii_case(expected)).ok_or_else(|| invalid("name"))?;
        let vers = obj.get("vers").and_then(Value::as_str)
            .filter(|s| valid_registry_token(s)).ok_or_else(|| invalid("vers"))?;
        let semver = SemVer::parse(vers).ok_or_else(|| invalid("semver"))?;
        let cksum = obj.get("cksum").and_then(Value::as_str).unwrap_or("").to_owned();
        let yanked = obj.get("yanked").and_then(Value::as_bool).unwrap_or(false);

        let mut deps = Vec::new();
        if let Some(dep_list) = obj.get("deps").and_then(Value::as_list) {
            for dep_val in dep_list {
                let dm = dep_val.as_map().ok_or_else(|| invalid("dependency"))?;
                let alias = dm.get("name").and_then(Value::as_str)
                    .ok_or_else(|| invalid("dependency name"))?;
                let package = dm
                    .get("package")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .unwrap_or(alias)
                    .to_owned();
                let req = dm.get("req").and_then(Value::as_str).unwrap_or("*").to_owned();
                let target = dm.get("target").and_then(Value::as_str).map(str::to_owned);
                let optional = dm.get("optional").and_then(Value::as_bool).unwrap_or(false);
                let default_features =
                    dm.get("default_features").and_then(Value::as_bool).unwrap_or(true);
                let kind = dm.get("kind").and_then(Value::as_str).unwrap_or("normal").to_owned();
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
                    target,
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
    Ok(out)
}

/// Thread-safe on-tmpfs cache for crates.io sparse-index metadata.
struct SparseIndexCache {
    dir: PathBuf,
    offline: bool,
    mem: Mutex<BTreeMap<String, Vec<IndexVersion>>>,
}

impl SparseIndexCache {
    fn new(dir: PathBuf, offline: bool) -> SparseIndexCache {
        SparseIndexCache { dir, offline, mem: Mutex::new(BTreeMap::new()) }
    }

    fn get(&self, crate_name: &str) -> Result<Vec<IndexVersion>, String> {
        if !valid_crate_name(crate_name) {
            return Err(format!("invalid sparse index crate name {crate_name:?}"));
        }
        let lower = crate_name.to_ascii_lowercase();
        {
            let guard = self.mem.lock()
                .map_err(|e| format!("read sparse index cache for {crate_name}: {e}"))?;
            if let Some(cached) = guard.get(&lower) {
                return Ok(cached.clone());
            }
        }

        let cache_file = self.dir.join(format!("{lower}.ndjson"));
        let cached = cache_file.try_exists()
            .map_err(|e| format!("inspect {}: {e}", cache_file.display()))?;
        let text = if cached {
            std::fs::read_to_string(&cache_file).map_err(|e| {
                format!("failed to read sparse index cache {}: {e}", cache_file.display())
            })?
        } else {
            if self.offline {
                return Err(format!("offline mode: sparse index entry missing for `{crate_name}`"));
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
            ran.out()
        };

        let parsed = parse_sparse_index_ndjson(&text, crate_name)?;
        if parsed.is_empty() {
            return Err(format!("sparse index returned no valid versions for `{crate_name}`"));
        }
        if !cached {
            publish_cache(&cache_file, &text)?;
        }
        {
            let mut guard = self.mem.lock()
                .map_err(|e| format!("update sparse index cache for {crate_name}: {e}"))?;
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
    let optional_aliases: BTreeSet<&str> =
        ver.deps.iter().filter(|d| d.optional).map(|d| d.alias.as_str()).collect();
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
            || ver.deps.iter().any(|d| !d.optional && d.alias == dep_name)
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
    let root_rec =
        root_versions.iter().find(|v| v.vers == spec.version).cloned().ok_or_else(|| {
            format!("sparse index: exact version {}@{} not found", spec.name, spec.version)
        })?;

    // Map `(name, vers)` -> (IndexVersion, resolved dep `(name, vers)` edges).
    let mut pkgs: BTreeMap<(String, String), (IndexVersion, BTreeSet<(String, String)>)> =
        BTreeMap::new();
    // Already-selected versions per crate name (prefer reusing matching version to minimize duplicates).
    let mut selected_by_name: BTreeMap<String, Vec<IndexVersion>> = BTreeMap::new();
    // Track `(name, vers, default_features, sorted_extra_features)` states already expanded.
    let mut expanded_states: BTreeSet<(String, String, bool, Vec<String>)> = BTreeSet::new();

    let root_key = (root_rec.name.clone(), root_rec.vers.clone());
    selected_by_name.entry(root_rec.name.clone()).or_default().push(root_rec.clone());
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
            let chosen = selected_by_name.get(&dep.package).and_then(|existing| {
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
                    selected_by_name.entry(picked.name.clone()).or_default().push(picked.clone());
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

    let mut lock =
        String::from("# Generated by blaze scripts/corpus (sparse-index resolver)\nversion = 3\n");
    if let Some(wrapper) = wrapper_root_name {
        push_line(&mut lock, format_args!(""));
        push_line(&mut lock, format_args!("[[package]]"));
        push_line(&mut lock, format_args!("name = \"{wrapper}\""));
        push_line(&mut lock, format_args!("version = \"0.0.0\""));
        push_line(&mut lock, format_args!("dependencies = ["));
        push_line(&mut lock, format_args!(" \"{}\",", format_dep_ref(&spec.name, &spec.version)));
        push_line(&mut lock, format_args!("]"));
    }

    for ((name, vers), (rec, edges)) in &pkgs {
        let is_unpacked_root =
            wrapper_root_name.is_none() && name == &spec.name && vers == &spec.version;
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
            let mut dep_lines: Vec<String> =
                edges.iter().map(|(dn, dv)| format_dep_ref(dn, dv)).collect();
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
    let (path, _) = rest.split_once('"')?;
    let value = path.trim();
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
    let mut out = String::with_capacity(toml_text.len());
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
            if skip_is_extra_target {
                extra_paths.extend(extract_toml_path_value(trimmed));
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
fn remove_extra_target_files_for_check(unpacked: &Path, extra_paths: &[String]) -> Result<(), String> {
    for dir_name in ["tests", "benches", "examples"] {
        let dir = unpacked.join(dir_name);
        remove_tree_writable(&dir).map_err(|e| format!("remove {}: {e}", dir.display()))?;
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
        // A lexically relative manifest path can still cross an archive symlink.
        let mut target = unpacked.to_path_buf();
        for component in p.components() {
            target.push(component);
            match std::fs::symlink_metadata(&target) {
                Ok(meta) if meta.is_symlink() => {
                    return Err(format!("refusing symlink in extra target {}", target.display()));
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
                Err(e) => return Err(format!("stat {}: {e}", target.display())),
            }
        }
        if target.is_file() {
            std::fs::remove_file(&target).map_err(|e| format!("remove {}: {e}", target.display()))?;
        }
    }
    Ok(())
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || !b.is_ascii()
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || !b.is_ascii()
}

fn skip_line_comment(bytes: &[u8], mut i: usize) -> usize {
    while bytes.get(i).is_some_and(|&b| b != b'\n') {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 2;
    let mut depth = 1usize;
    while depth > 0 {
        let Some(pair) = bytes.get(i..i + 2) else { return bytes.len() };
        if pair == b"/*" {
            depth += 1;
            i += 2;
        } else if pair == b"*/" {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_quoted_string(bytes: &[u8], quote_pos: usize) -> usize {
    let mut i = quote_pos + 1;
    while let Some(&byte) = bytes.get(i) {
        if byte == b'\\' {
            i = (i + 2).min(bytes.len());
            continue;
        }
        if byte == b'"' {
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
    while let Some(&byte) = bytes.get(j) {
        if byte == b'"' {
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
        while bytes.get(i).is_some_and(|&b| b != b'\'' && b != b'\n') {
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
    let ch = src.get(quote_pos + 1..)?.chars().next()?;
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
    let prev_ident = pos.checked_sub(1).and_then(|p| bytes.get(p)).copied().is_some_and(is_ident_continue);
    if !prev_ident {
        if let Some(end) = try_skip_raw_string(bytes, pos) {
            return Some(end);
        }
        if matches!(b, b'b' | b'c') && bytes.get(pos + 1) == Some(&b'"') {
            return Some(skip_quoted_string(bytes, pos + 1));
        }
        if b == b'b' && bytes.get(pos + 1) == Some(&b'\'') {
            return try_skip_char_literal(src, pos + 1);
        }
    }
    if b == b'\'' {
        return try_skip_char_literal(src, pos);
    }
    None
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while let Some(&byte) = bytes.get(i) {
        if byte.is_ascii_whitespace() {
            i += 1;
        } else if byte == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(bytes, i + 2);
        } else if byte == b'/' && bytes.get(i + 1) == Some(&b'*') {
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
    while let Some(&byte) = bytes.get(i) {
        if let Some(next) = try_skip_non_code(src, i) {
            i = next;
            continue;
        }
        if byte == open {
            depth += 1;
        } else if byte == close {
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
    while bytes.get(i).copied().is_some_and(is_ident_continue) {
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

/// The scanner uses byte offsets. Validate both ends before copying a token as UTF-8.
fn cfg_span(src: &str, span: std::ops::Range<usize>) -> &str {
    src.get(span.clone()).unwrap_or_else(|| {
        fail(SCRIPT, &format!("invalid cfg rewrite span {span:?} in {} bytes", src.len()))
    })
}

/// Rewrites bare `test` cfg predicate atoms to [`DISABLED_TEST_CFG_ATOM`] inside a `cfg(...)` /
/// `cfg!(...)` predicate, preserving comments, string literals, `feature = "test"`, `test_debug`,
/// `foo::test`, and `$test`.
fn rewrite_cfg_predicate(pred: &str) -> String {
    let bytes = pred.as_bytes();
    let mut out = String::with_capacity(pred.len());
    let mut i = 0usize;
    let mut prev_sig: Option<u8> = None;

    while let Some(&byte) = bytes.get(i) {
        if let Some(end) = try_skip_non_code(pred, i) {
            out.push_str(cfg_span(pred, i..end));
            if !byte.is_ascii_whitespace() && !(byte == b'/' && matches!(bytes.get(i + 1), Some(&b'/' | &b'*'))) {
                prev_sig = Some(b'"');
            }
            i = end;
            continue;
        }
        if byte.is_ascii_whitespace() {
            out.push(char::from(byte));
            i += 1;
            continue;
        }
        // Preserve raw identifiers like `r#test` verbatim.
        if byte == b'r'
            && bytes.get(i + 1) == Some(&b'#')
            && bytes.get(i + 2).is_some_and(|&b| is_ident_start(b))
        {
            let end = scan_ident_end(bytes, i + 2);
            out.push_str(cfg_span(pred, i..end));
            prev_sig = Some(b'a');
            i = end;
            continue;
        }
        if is_ident_start(byte) {
            let end = scan_ident_end(bytes, i);
            let ident = cfg_span(pred, i..end);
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
        if let Some(ch) = cfg_span(pred, i..pred.len()).chars().next() {
            out.push(ch);
            if ch.is_ascii() {
                prev_sig = Some(byte);
            }
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

/// Split only at top-level ASCII commas, preserving whitespace and empty arguments.
fn cfg_attr_parts(inner: &str) -> Vec<&str> {
    let bytes = inner.as_bytes();
    let mut parts = Vec::new();
    let mut seg_start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut i = 0usize;

    while let Some(&byte) = bytes.get(i) {
        if let Some(end) = try_skip_non_code(inner, i) {
            i = end;
            continue;
        }
        match byte {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b',' if paren == 0 && bracket == 0 && brace == 0 => {
                parts.push(cfg_span(inner, seg_start..i));
                seg_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(cfg_span(inner, seg_start..inner.len()));
    parts
}

/// Rewrite nested `cfg_attr` arguments without growing the call stack with source depth.
fn rewrite_cfg_attr_inner(inner: &str) -> String {
    enum Piece<'a> {
        Args(&'a str),
        Attribute(&'a str),
        Literal(&'a str),
    }
    let mut out = String::with_capacity(inner.len());
    let mut pending = vec![Piece::Args(inner)];
    while let Some(piece) = pending.pop() {
        let item = match piece {
            Piece::Literal(text) => {
                out.push_str(text);
                continue;
            }
            Piece::Args(args) => {
                let mut parts = cfg_attr_parts(args).into_iter();
                if let Some(predicate) = parts.next() {
                    out.push_str(&rewrite_cfg_predicate(predicate));
                }
                pending.extend(parts.rev().map(Piece::Attribute));
                continue;
            }
            Piece::Attribute(item) => item,
        };
        out.push(',');
        let bytes = item.as_bytes();
        let start = skip_ws_and_comments(bytes, 0);
        let ident_end = scan_ident_end(bytes, start);
        let ident = cfg_span(item, start..ident_end);
        let after_ident = skip_ws_and_comments(bytes, ident_end);
        if ident == "test" && after_ident == bytes.len() {
            out.push_str(cfg_span(item, 0..start));
            out.push_str("cfg(");
            out.push_str(DISABLED_TEST_CFG_ATOM);
            out.push(')');
            out.push_str(cfg_span(item, ident_end..item.len()));
            continue;
        }
        if matches!(ident, "cfg" | "cfg_attr") {
            let close = find_matching_delim(item, after_ident, b'(', b')');
            if let Some(end) = close.filter(|&pos| {
                skip_ws_and_comments(bytes, pos + 1) == bytes.len()
            }) {
                out.push_str(cfg_span(item, 0..after_ident + 1));
                pending.push(Piece::Literal(cfg_span(item, end..item.len())));
                let args = cfg_span(item, after_ident + 1..end);
                if ident == "cfg" {
                    out.push_str(&rewrite_cfg_predicate(args));
                } else {
                    pending.push(Piece::Args(args));
                }
                continue;
            }
        }
        out.push_str(item);
    }
    out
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
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;

    while let Some(&byte) = bytes.get(i) {
        if let Some(end) = try_skip_non_code(src, i) {
            out.push_str(cfg_span(src, i..end));
            i = end;
            continue;
        }

        // Preserve raw identifiers (`r#cfg`, `r#test`) verbatim.
        if byte == b'r'
            && bytes.get(i + 1) == Some(&b'#')
            && bytes.get(i + 2).is_some_and(|&b| is_ident_start(b))
        {
            let end = scan_ident_end(bytes, i + 2);
            out.push_str(cfg_span(src, i..end));
            i = end;
            continue;
        }

        // Handle attributes `#[...]` and `#![...]`.
        if byte == b'#' {
            let mut j = i + 1;
            let is_inner = bytes.get(j) == Some(&b'!');
            if is_inner {
                j += 1;
            }
            j = skip_ws_and_comments(bytes, j);
            if let Some(close_bracket) = find_matching_delim(src, j, b'[', b']') {
                let attr_inner = cfg_span(src, j + 1..close_bracket);
                let inner_bytes = attr_inner.as_bytes();
                let name_start = skip_ws_and_comments(inner_bytes, 0);
                if inner_bytes.get(name_start).copied().is_some_and(is_ident_start) {
                    let name_end = scan_ident_end(inner_bytes, name_start);
                    let name = cfg_span(attr_inner, name_start..name_end);
                    let after_name = skip_ws_and_comments(inner_bytes, name_end);

                    if !is_inner && name == "test" && after_name >= inner_bytes.len() {
                        out.push_str("#[cfg(");
                        out.push_str(DISABLED_TEST_CFG_ATOM);
                        out.push_str(")]");
                        i = close_bracket + 1;
                        continue;
                    }
                    let close = match name {
                        "cfg" | "cfg_attr" => find_matching_delim(attr_inner, after_name, b'(', b')'),
                        _ => None,
                    };
                    if let Some(close_paren) = close.filter(|&pos| {
                        skip_ws_and_comments(inner_bytes, pos + 1) >= inner_bytes.len()
                    }) {
                        let arg_inner = cfg_span(attr_inner, after_name + 1..close_paren);
                        let rewritten = if name == "cfg" {
                            rewrite_cfg_predicate(arg_inner)
                        } else {
                            rewrite_cfg_attr_inner(arg_inner)
                        };
                        out.push_str(cfg_span(src, i..j + 1 + after_name + 1));
                        out.push_str(&rewritten);
                        out.push_str(cfg_span(attr_inner, close_paren..attr_inner.len()));
                        out.push(']');
                        i = close_bracket + 1;
                        continue;
                    }
                }
                out.push_str(cfg_span(src, i..close_bracket + 1));
                i = close_bracket + 1;
                continue;
            }
        }

        // Handle `cfg!(...)` / `cfg![...]` / `cfg!{...}` macro expressions.
        if byte == b'c'
            && bytes.get(i..i + 3) == Some(b"cfg".as_slice())
            && !i.checked_sub(1).and_then(|p| bytes.get(p))
                .is_some_and(|&b| is_ident_continue(b) || b == b'.')
            && bytes.get(i + 3).map_or(true, |&b| !is_ident_continue(b))
        {
            let bang_pos = skip_ws_and_comments(bytes, i + 3);
            if bytes.get(bang_pos) == Some(&b'!') {
                let delim_pos = skip_ws_and_comments(bytes, bang_pos + 1);
                let delims = match bytes.get(delim_pos).copied() {
                    Some(b'(') => Some((b'(', b')')),
                    Some(b'[') => Some((b'[', b']')),
                    Some(b'{') => Some((b'{', b'}')),
                    Some(_) | None => None,
                };
                if let Some(close_pos) = delims.and_then(|(open, close)| {
                    find_matching_delim(src, delim_pos, open, close)
                }) {
                    let pred = cfg_span(src, delim_pos + 1..close_pos);
                    let rewritten = rewrite_cfg_predicate(pred);
                    out.push_str(cfg_span(src, i..delim_pos + 1));
                    out.push_str(&rewritten);
                    out.push_str(cfg_span(src, close_pos..close_pos + 1));
                    i = close_pos + 1;
                    continue;
                }
            }
        }

        if let Some(ch) = cfg_span(src, i..src.len()).chars().next() {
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
                let orig = std::fs::read_to_string(&path)
                    .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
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
    mirror_dir: Option<&Path>,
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
            let lib_rs = format!("extern crate {ident} as _;\npub fn _corpus_probe() {{}}\n");
            std::fs::write(src_dir.join("lib.rs"), lib_rs)
                .map_err(|e| format!("failed to write src/lib.rs: {e}"))?;
            let lock = resolve_cargo_lock(spec, false, Some("blaze-corpus-probe"), index)?;
            std::fs::write(work_dir.join("Cargo.lock"), lock)
                .map_err(|e| format!("failed to write Cargo.lock: {e}"))?;
            Ok(work_dir.to_path_buf())
        }
        Mode::Unpack | Mode::Auto => {
            let mirrored = match mirror_dir {
                Some(dir) => mirror::find_tarball(dir, &spec.name, &spec.version)?,
                None => None,
            };
            let tarball_path = match mirrored.as_ref().or(spec.tarball.as_ref()) {
                Some(cached) => std::path::absolute(cached)
                    .map_err(|e| format!("resolve cached tarball {}: {e}", cached.display()))?,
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
            let ran = run_within(&["tar", "-xzf", &tb_str, "-C", &wd_str], work_dir, TAR_TIMEOUT)?
                .ok_or_else(|| {
                    format!("tar extraction timed out for {}", tarball_path.display())
                })?;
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
            let lock_path = unpacked.join("Cargo.lock");
            for path in [&unpacked, &manifest_path, &lock_path] {
                match std::fs::symlink_metadata(path) {
                    Ok(meta) if path == &unpacked && meta.is_dir() => {}
                    Ok(meta) if path != &unpacked && meta.is_file() => {}
                    Ok(_) => {
                        return Err(format!("unexpected unpacked file type at {}", path.display()));
                    }
                    Err(e) if path == &lock_path && e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(format!("stat {}: {e}", path.display())),
                }
            }
            if !manifest_path.is_file() {
                return Err(format!(
                    "unpacked tarball missing Cargo.toml at {}",
                    unpacked.display()
                ));
            }
            if kind != Kind::Test {
                let raw_toml = std::fs::read_to_string(&manifest_path)
                    .map_err(|e| format!("failed to read {}: {e}", manifest_path.display()))?;
                let stripped = strip_dev_and_extra_targets_from_toml(&raw_toml);
                std::fs::write(&manifest_path, &stripped.manifest)
                    .map_err(|e| format!("failed to write {}: {e}", manifest_path.display()))?;
                remove_extra_target_files_for_check(&unpacked, &stripped.extra_paths)?;
                neutralize_cfg_test_in_tree(&unpacked)?;
            }
            let lock = resolve_cargo_lock(spec, kind == Kind::Test, None, index)?;
            std::fs::write(lock_path, lock)
                .map_err(|e| format!("failed to write Cargo.lock: {e}"))?;
            Ok(unpacked)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Project {
    Flagship(FlagshipRepo),
    Ui(PathBuf),
    Glacier(PathBuf),
    Perf(PathBuf),
}

const GIT_TIMEOUT: Duration = Duration::from_secs(180);

fn run_corpus_git(
    args: &[&str],
    cwd: &Path,
    env: &[(&str, OsString)],
    log: &Path,
) -> Result<String, String> {
    let argv: Vec<String> = ["git", "-c", "core.hooksPath=/dev/null", "-c", "gc.auto=0"]
        .into_iter()
        .chain(args.iter().copied())
        .map(str::to_owned)
        .collect();
    let mut env = env.to_vec();
    env.push(("GIT_TERMINAL_PROMPT", OsString::from("0")));
    let ended = child::run_logged(&argv, cwd, &env, log, GIT_TIMEOUT);
    let stdout = log.with_extension("out");
    let stderr = log.with_extension("err");
    let result = match ended {
        Ok(Ended::Exited(m)) if m.status == 0 => {
            read_text_lossy(&stdout).map_err(|e| format!("read {}: {e}", stdout.display()))
        }
        Ok(Ended::Exited(m)) => {
            let detail = read_text_lossy(&stderr)
                .unwrap_or_else(|e| format!("read {}: {e}", stderr.display()));
            Err(format!(
                "git {} in {} exited {}: {}",
                args.join(" "),
                cwd.display(),
                m.status,
                detail.trim()
            ))
        }
        Ok(Ended::TimedOut { .. }) => {
            Err(format!("git {} timed out in {}", args.join(" "), cwd.display()))
        }
        Err(e) => Err(e),
    };
    for path in [stdout, stderr] {
        if let Err(e) = std::fs::remove_file(&path) {
            if e.kind() != std::io::ErrorKind::NotFound {
                write_stderr(&format!("{SCRIPT}: warning: remove {}: {e}\n", path.display()));
            }
        }
    }
    result
}

struct RustcUpstream {
    directory: &'static str,
    url: &'static str,
    sparse: Option<&'static str>,
}

const RUST_UI: RustcUpstream = RustcUpstream {
    directory: "rust",
    url: "https://github.com/rust-lang/rust.git",
    sparse: Some("tests/ui"),
};
const GLACIER: RustcUpstream = RustcUpstream {
    directory: "glacier",
    url: "https://github.com/rust-lang/glacier.git",
    sparse: None,
};
const RUSTC_PERF: RustcUpstream = RustcUpstream {
    directory: "rustc-perf",
    url: "https://github.com/rust-lang/rustc-perf.git",
    sparse: Some("collector/compile-benchmarks"),
};

fn ensure_rustc_checkout(
    upstream: &RustcUpstream,
    parent: &Path,
    requested_rev: Option<&str>,
    offline: bool,
    env: &[(&str, OsString)],
    log: &Path,
) -> Result<(PathBuf, String), String> {
    let standard_dir = parent.join(upstream.directory);
    if let Some(rev) = requested_rev {
        let matches = if rev == "local" {
            standard_dir.is_dir() && !standard_dir.join(".git").exists()
        } else {
            standard_dir.join(".git").exists()
                && run_corpus_git(&["rev-parse", "HEAD"], &standard_dir, env, log)
                    .is_ok_and(|head| head.trim() == rev)
        };
        if matches {
            return Ok((standard_dir, rev.to_owned()));
        }
        if rev == "local" {
            return Err(format!("exact local reproduction needs {}", standard_dir.display()));
        }
    }
    let dir = requested_rev
        .map_or(standard_dir, |rev| parent.join(format!("{}-{rev}", upstream.directory)));
    if !dir.is_dir() {
        if offline {
            return Err(format!("offline mode needs the checkout at {}", dir.display()));
        }
        let staging_name = format!(".{}-{}", upstream.directory, std::process::id());
        let staging = parent.join(&staging_name);
        std::fs::create_dir(&staging).map_err(|e| format!("create {}: {e}", staging.display()))?;
        let clone = || -> Result<(), String> {
            let revision = if let Some(rev) = requested_rev {
                run_corpus_git(&["init"], &staging, env, log)?;
                run_corpus_git(
                    &["fetch", "--depth=1", "--no-tags", upstream.url, rev],
                    &staging,
                    env,
                    log,
                )?;
                rev
            } else {
                let mut clone_args = vec!["clone", "--depth=1"];
                if upstream.sparse.is_some() {
                    clone_args.extend(["--filter=blob:none", "--no-checkout"]);
                }
                clone_args.extend([upstream.url, &staging_name]);
                run_corpus_git(&clone_args, parent, env, log)?;
                "HEAD"
            };
            if let Some(sparse) = upstream.sparse {
                run_corpus_git(&["sparse-checkout", "set", sparse], &staging, env, log)?;
            }
            if requested_rev.is_some() || upstream.sparse.is_some() {
                run_corpus_git(&["checkout", "--detach", revision], &staging, env, log)?;
            }
            std::fs::rename(&staging, &dir)
                .map_err(|e| format!("install checkout {}: {e}", dir.display()))
        };
        if let Err(error) = clone() {
            if let Err(e) = remove_tree_writable(&staging) {
                write_stderr(&format!("{SCRIPT}: warning: remove {}: {e}\n", staging.display()));
            }
            return Err(error);
        }
    }
    let revision = if dir.join(".git").exists() {
        run_corpus_git(&["rev-parse", "HEAD"], &dir, env, log)?.trim().to_owned()
    } else {
        "local".to_owned()
    };
    if requested_rev.is_some_and(|expected| expected != revision) {
        return Err(format!("checkout {} has unexpected revision {revision}", dir.display()));
    }
    Ok((dir, revision))
}

fn discover_rustc_inputs(directory: &Path, benchmark: bool) -> Result<Vec<PathBuf>, String> {
    let mut pending = vec![directory.to_path_buf()];
    let mut found = Vec::new();
    while let Some(dir) = pending.pop() {
        if benchmark && dir != directory && dir.join("Cargo.toml").is_file() {
            found.push(dir);
            continue;
        }
        let entries =
            std::fs::read_dir(&dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("read entry in {}: {e}", dir.display()))?;
            let ty =
                entry.file_type().map_err(|e| format!("stat {}: {e}", entry.path().display()))?;
            let path = entry.path();
            if ty.is_dir() && entry.file_name() != "auxiliary" {
                pending.push(path);
            } else if !benchmark && ty.is_file() && path.extension().is_some_and(|ext| ext == "rs")
            {
                found.push(path);
            }
        }
    }
    found.sort_unstable();
    Ok(found)
}

fn load_rustc_suites(
    args: &Args,
    root: &Path,
    env: &[(&str, OsString)],
) -> Result<Vec<CrateSpec>, String> {
    let default_parent = root.join("rustc-suites");
    let parent = args.rustc_repos_dir.as_deref().unwrap_or(&default_parent);
    if !args.offline {
        std::fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    }
    let mut specs = Vec::new();
    for (upstream, prefix, project, default_limit, weight) in [
        (&RUST_UI, "rust-ui", Project::Ui as fn(PathBuf) -> Project, 200, 1),
        (&GLACIER, "glacier", Project::Glacier, 200, 1),
        (&RUSTC_PERF, "rustc-perf", Project::Perf, usize::MAX, 300),
    ] {
        if !args.only.is_empty()
            && !args.only.iter().any(|name| name.starts_with(&format!("{prefix}/")))
        {
            continue;
        }
        let log = root.join("logs").join(format!("git-{prefix}"));
        let revisions: BTreeSet<_> = args
            .only
            .iter()
            .filter(|name| name.strip_prefix(prefix).is_some_and(|rest| rest.starts_with('/')))
            .filter_map(|name| name.rsplit_once('@').map(|(_, rev)| rev))
            .collect();
        if revisions.len() > 1 {
            return Err(format!("select one revision of {prefix} per run"));
        }
        let revision = revisions.first().copied();
        if revision.is_some_and(|rev| {
            rev != "local" && (rev.len() != 40 || !rev.bytes().all(|b| b.is_ascii_hexdigit()))
        }) {
            return Err(format!("{prefix} selector needs a 40-digit commit or @local"));
        }
        let (checkout, revision) =
            ensure_rustc_checkout(upstream, parent, revision, args.offline, env, &log)?;
        let directory = if let Some(sparse) = upstream.sparse {
            checkout.join(sparse)
        } else if checkout.join("ices").is_dir() {
            checkout.join("ices")
        } else {
            checkout.join("fixed")
        };
        let paths = discover_rustc_inputs(&directory, prefix == "rustc-perf")?;
        let mut remaining = args.limit.unwrap_or(default_limit);
        for path in paths {
            if remaining == 0 {
                break;
            }
            let relative = path.strip_prefix(&directory)
                .map_err(|e| format!("strip {} from {}: {e}", directory.display(), path.display()))?
                .to_str().ok_or_else(|| format!("non-UTF-8 suite path: {path:?}"))?;
            let name = format!("{prefix}/{relative}");
            if !args.selects(&name, &revision) {
                continue;
            }
            specs.push(CrateSpec {
                name,
                version: revision.clone(),
                tarball: None,
                project: Some(project(path)),
                estimated_weight: weight,
            });
            remaining -= 1;
        }
    }
    Ok(specs)
}

#[derive(Debug)]
struct UiDirectives {
    expect_pass: bool,
    error_patterns: Vec<String>,
    skip: bool,
    edition: &'static str,
}

fn ui_host_matches(tag: &str) -> bool {
    tag == std::env::consts::OS
        || tag == std::env::consts::ARCH
        || match tag {
            "all" => true,
            "unix" => cfg!(unix),
            "windows" => cfg!(windows),
            "32bit" => cfg!(target_pointer_width = "32"),
            "64bit" => cfg!(target_pointer_width = "64"),
            "gnu" => cfg!(target_env = "gnu"),
            "musl" => cfg!(target_env = "musl"),
            "msvc" => cfg!(target_env = "msvc"),
            "apple" | "darwin" => cfg!(target_vendor = "apple"),
            _ => {
                tag.split_once('-').is_some_and(|(first, _)| first == std::env::consts::OS)
                    || tag.split('-').any(|part| part == std::env::consts::ARCH)
                        && tag.split('-').any(|part| part == std::env::consts::OS)
            }
        }
}

fn parse_ui_directives(src: &str) -> UiDirectives {
    let mut directives = UiDirectives {
        expect_pass: false,
        error_patterns: Vec::new(),
        skip: false,
        edition: "2015",
    };
    for directive in src.lines().filter_map(|line| line.trim_start().strip_prefix("//@")) {
        let directive = directive.trim();
        let (key, value) = directive.split_once(':').unwrap_or((directive, ""));
        let key = key.trim();
        let value = value.trim();
        match key {
            "check-pass" | "build-pass" | "run-pass" => directives.expect_pass = true,
            "check-fail" | "build-fail" => directives.expect_pass = false,
            "error-pattern" if !value.is_empty() => {
                directives.error_patterns.push(value.to_owned());
            }
            "aux-build" | "aux-crate" | "revisions" | "compile-flags" => directives.skip = true,
            "edition" => match value {
                "2015" => directives.edition = "2015",
                "2018" => directives.edition = "2018",
                "2021" => directives.edition = "2021",
                "2024" => directives.edition = "2024",
                _ => directives.skip = true,
            },
            _ => {
                let selector = key.split_whitespace().next().unwrap_or("");
                if let Some(tag) = selector.strip_prefix("ignore-") {
                    directives.skip |= ui_host_matches(tag);
                } else if let Some(tag) = selector.strip_prefix("only-") {
                    directives.skip |= !ui_host_matches(tag);
                }
            }
        }
    }
    directives
}

fn prepare_rustc_project(
    project: &Project,
    work: &Path,
) -> Result<(PathBuf, Option<UiDirectives>), String> {
    let (path, ui) = match project {
        Project::Ui(path) => (path, true),
        Project::Glacier(path) => (path, false),
        Project::Perf(dir) => {
            copy_tree_no_symlinks(dir, work, 0)?;
            return Ok((work.to_path_buf(), None));
        }
        Project::Flagship(_) => return Err("flagship checkout is not a rustc suite".to_owned()),
    };
    let src = std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let directives = ui.then(|| parse_ui_directives(&src));
    if directives.as_ref().is_some_and(|ui| ui.skip) {
        return Ok((work.to_path_buf(), directives));
    }
    let edition = directives.as_ref().map_or("2021", |ui| ui.edition);
    let mut tokens =
        src.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|s| !s.is_empty());
    let has_main =
        core::iter::from_fn(|| tokens.find(|token| *token == "fn").and_then(|_| tokens.next()))
            .any(|name| name == "main");
    let file = if has_main { "main.rs" } else { "lib.rs" };
    let source_dir = work.join("src");
    std::fs::create_dir_all(&source_dir)
        .map_err(|e| format!("create {}: {e}", source_dir.display()))?;
    for (path, contents) in [
        (
            work.join("Cargo.toml"),
            format!(
                "[package]\nname = \"corpus-standalone\"\nversion = \"0.0.0\"\nedition = \"{edition}\"\n"
            ),
        ),
        (source_dir.join(file), src),
    ] {
        std::fs::write(&path, contents).map_err(|e| format!("write {}: {e}", path.display()))?;
    }
    Ok((work.to_path_buf(), directives))
}

fn evaluate_ui_outcome(directives: &UiDirectives, ended: Ended, combined: &str) -> (Status, i32) {
    if directives.skip {
        return (Status::SkippedPlatform, 0);
    }
    let first_error = extract_first_error(combined);
    let (status, code) = classify_status(ended, combined, &first_error);
    if directives.expect_pass
        || (status == Status::CompileErr && fuel_failure(&strip_ansi(combined).to_ascii_lowercase(), code))
    {
        return (status, code);
    }
    match status {
        Status::Ok => (Status::CompileErr, code),
        Status::CompileErr => {
            let output = strip_ansi(combined);
            if directives.error_patterns.iter().all(|pattern| output.contains(pattern)) {
                (Status::Ok, code)
            } else {
                (status, code)
            }
        }
        Status::CrashSignal | Status::Timeout | Status::FetchErr | Status::SkippedPlatform => {
            (status, code)
        }
    }
}

fn evaluate_glacier_outcome(ended: Ended, combined: &str, first_error: &str) -> (Status, i32) {
    let (status, code) = classify_status(ended, combined, first_error);
    if matches!(status, Status::CompileErr | Status::SkippedPlatform)
        && !is_fuel_exhaustion(&first_error.to_ascii_lowercase())
    {
        (Status::Ok, code)
    } else {
        (status, code)
    }
}

fn rustc_suites_selftest() {
    let ended =
        |status| Ended::Exited(child::Measured { status, wall_ns: 0, rss_bytes: 0, cpu_ns: 0 });
    let pass = parse_ui_directives("//@ run-pass\n//@ edition: 2024");
    expect(
        SCRIPT,
        pass.expect_pass && pass.edition == "2024" && !pass.skip,
        "UI pass and edition directives",
    );
    expect(SCRIPT, evaluate_ui_outcome(&pass, ended(0), "") == (Status::Ok, 0), "UI expected pass");
    let fail = parse_ui_directives("//@ build-fail\n//@ error-pattern: unresolved");
    expect(
        SCRIPT,
        evaluate_ui_outcome(&fail, ended(1), "error: unresolved import") == (Status::Ok, 1),
        "UI expected error",
    );
    expect(
        SCRIPT,
        evaluate_ui_outcome(&fail, ended(1), "error: wrong error") == (Status::CompileErr, 1),
        "UI mismatched error pattern",
    );
    expect(
        SCRIPT,
        evaluate_ui_outcome(&fail, ended(0), "") == (Status::CompileErr, 0)
            && evaluate_ui_outcome(&fail, ended(0), "out of fuel") == (Status::CompileErr, 0),
        "UI unexpected pass",
    );
    let skipped = parse_ui_directives("//@ check-pass\n//@ aux-build: helper.rs");
    expect(
        SCRIPT,
        evaluate_ui_outcome(&skipped, ended(0), "") == (Status::SkippedPlatform, 0),
        "UI skips auxiliary builds",
    );
    let ignored =
        parse_ui_directives(&format!("//@ ignore-{}: host-only skip", std::env::consts::OS));
    expect(SCRIPT, ignored.skip, "UI respects host ignore directive");
    let ignored_other_host = parse_ui_directives("//@ ignore-corpus-fictitious-host");
    expect(
        SCRIPT,
        !ignored_other_host.skip,
        "UI only applies host-specific ignores on matching hosts",
    );
    expect(
        SCRIPT,
        evaluate_glacier_outcome(ended(1), "error: type mismatch", "error: type mismatch")
            == (Status::Ok, 1),
        "Glacier accepts a clean compile error",
    );
    expect(
        SCRIPT,
        evaluate_glacier_outcome(ended(101), "thread 'main' panicked at x", "")
            == (Status::CrashSignal, 101),
        "Glacier reports panics as failures",
    );
    expect(
        SCRIPT,
        evaluate_glacier_outcome(ended(0), "internal compiler error: broken", "")
            == (Status::CrashSignal, 0),
        "Glacier detects ICE output even after successful process exit",
    );
    expect(
        SCRIPT,
        evaluate_glacier_outcome(ended(-1), "", "") == (Status::CrashSignal, -1),
        "Glacier reports signaled processes as failures",
    );
    let fuel = "error: out of fuel";
    expect(
        SCRIPT,
        classify_status(ended(137), fuel, fuel) == (Status::CrashSignal, 137),
        "shell-encoded SIGKILL takes precedence over fuel diagnostics",
    );
    expect(
        SCRIPT,
        evaluate_glacier_outcome(Ended::TimedOut { after: Duration::from_secs(1) }, "", "")
            == (Status::Timeout, -124),
        "Glacier keeps timeout classification",
    );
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
    shared_store: bool,
    peak_tmpfs_bytes: u64,
    gc_runs: u32,
    completed_since_check: usize,
    counts: RunningCounts,
    halted_reason: Option<String>,
}

fn check_tmpfs_budget(
    state: &Mutex<RunnerState>,
    halted: &AtomicBool,
    blaze_bin: &str,
    env: &[(&str, OsString)],
    logs_dir: &Path,
    force: bool,
) {
    check_sharded_tmpfs_budget(state, halted, blaze_bin, &[env], logs_dir, force);
}

/// Checks tmpfs usage and runs GC across the isolated shards before halting an over-budget run.
fn check_sharded_tmpfs_budget(
    state: &Mutex<RunnerState>,
    halted: &AtomicBool,
    blaze_bin: &str,
    shard_envs: &[&[(&str, OsString)]],
    logs_dir: &Path,
    force: bool,
) {
    let mut guard = state.lock()
        .unwrap_or_else(|e| fail(SCRIPT, &format!("read tmpfs budget: {e}")));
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

    if guard.shared_store {
        let msg = format!(
            "tmpfs budget exceeded: {} >= {}",
            format_mib_gib(used),
            format_mib_gib(guard.max_tmpfs_bytes)
        );
        write_stderr(&format!("{SCRIPT}: halting run: {msg}\n"));
        guard.halted_reason.get_or_insert(msg);
        halted.store(true, Ordering::Relaxed);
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
        match child::run_logged(&argv, &guard.root, env, &gc_log, GC_TIMEOUT) {
            Ok(Ended::Exited(m)) if m.status == 0 => {}
            Ok(Ended::Exited(m)) => write_stderr(&format!(
                "{SCRIPT}: warning: blaze gc (shard {shard_idx}) exited {}\n", m.status
            )),
            Ok(Ended::TimedOut { .. }) => write_stderr(&format!(
                "{SCRIPT}: warning: blaze gc (shard {shard_idx}) timed out\n"
            )),
            Err(err) => write_stderr(&format!(
                "{SCRIPT}: warning: blaze gc (shard {shard_idx}) failed: {err}\n"
            )),
        }
        for ext in ["out", "err"] {
            let p = gc_log.with_extension(ext);
            cleanup_log_file(&p);
        }
    }
    guard.gc_runs = guard.gc_runs.saturating_add(1);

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
        guard.halted_reason.get_or_insert(msg);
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

fn pct_tenths(num: usize, den: usize) -> i32 {
    if den == 0 {
        return 0;
    }
    let scaled = (u128::try_from(num).unwrap_or(0) * 1000 + u128::try_from(den).unwrap_or(1) / 2)
        / u128::try_from(den).unwrap_or(1);
    i32::try_from(scaled).unwrap_or(i32::MAX)
}

fn format_pct1(num: usize, den: usize) -> String {
    let tenths = pct_tenths(num, den);
    format!("{}.{}%", tenths / 10, tenths % 10)
}

fn format_mib_per_crate(peak_bytes: u64, crates: usize) -> String {
    if crates == 0 {
        return "0.00 MiB/crate".to_owned();
    }
    let denom = u128::from(MIB_BYTES) * u128::try_from(crates).unwrap_or(1);
    let scaled = (u128::from(peak_bytes) * 100 + denom / 2) / denom;
    format!("{}.{:02} MiB/crate", scaled / 100, scaled % 100)
}

/// Runs one crate using scratch space under `<root>`, then removes its transient files.
fn run_one_crate(
    spec: &CrateSpec,
    args: &Args,
    work_root: &Path,
    logs_dir: &Path,
    child_env: &[(&str, OsString)],
    index: &SparseIndexCache,
    slot: usize,
    repos_dir: &Path,
    measure: bool,
) -> (CrateResult, driver::RunMetrics) {
    let safe_dir_name = format!("item-{slot}");
    let crate_work = work_root.join(&safe_dir_name);
    let log_stem = logs_dir.join(&safe_dir_name);
    let started = Instant::now();

    let prepared = match &spec.project {
        Some(Project::Flagship(repo)) => {
            prepare_flagship(repo, repos_dir, child_env, &log_stem, args.offline)
                .map(|dir| (dir, None))
        }
        Some(project) => prepare_rustc_project(project, &crate_work),
        None => {
            if let Some(reason) = ledger::check_host_env_prefilter(
                &spec.name, std::env::consts::OS, std::env::consts::ARCH,
            ) {
                return (CrateResult {
                    fail_kind: None,
                    stages: None,
                    checkpoint: None,
                    name: spec.name.clone(),
                    version: spec.version.clone(),
                    status: Status::SkippedPlatform,
                    exit_code: 0,
                    wall_ms: 0,
                    warm_ms: None,
                    rss_bytes: 0,
                    first_error: reason.to_owned(),
                    signature: format!("platform: {reason}"),
                }, driver::RunMetrics {
                    outcome: Some(ledger::PromotionOutcome::UpstreamEnvFail),
                    ..driver::RunMetrics::default()
                });
            }
            // Only a direct test invocation needs dev-dependencies up front.
            let kind = if args.harness.promote {
                Kind::Check
            } else {
                Kind::from_target(driver::effective_target_layer(args))
            };
            prepare_crate_workspace(
                spec, &crate_work.join("initial"), kind, args.mode, args.offline, index,
                args.harness.mirror_dir(),
            )
            .map(|dir| (dir, None))
        }
    };
    let (project_dir, directives) = match prepared {
        Ok(project) => project,
        Err(err) => {
            cleanup_crate_workspace(&crate_work);
            let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
            return promotion::preparation_failure(
                spec, args, err, wall_ms, driver::RunMetrics::default(),
            );
        }
    };

    if spec.project.is_none() {
        let result = promotion::run_prepared(
            spec, args, &project_dir, child_env, &log_stem, Some((&crate_work, index)),
        );
        cleanup_crate_workspace(&crate_work);
        return result;
    }

    if directives.as_ref().is_some_and(|ui| ui.skip) {
        cleanup_crate_workspace(&crate_work);
        return (CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: spec.name.clone(),
            version: spec.version.clone(),
            status: Status::SkippedPlatform,
            exit_code: 0,
            wall_ms: 0,
            warm_ms: None,
            rss_bytes: 0,
            first_error: String::new(),
            signature: String::new(),
        }, driver::RunMetrics::default());
    }

    let mut argv = vec![
        args.blaze.clone(),
        driver::blaze_subcommand(args).to_owned(),
        "--workers".to_owned(),
        args.blaze_workers.to_string(),
    ];
    if args.offline {
        argv.push("--offline".to_owned());
    }
    let mut env = child_env.to_vec();
    if let Some(Project::Flagship(repo)) = &spec.project {
        argv.extend(repo.check_args.iter().cloned());
        env.extend(
            repo.env
                .iter()
                .filter(|(key, _)| !child_env.iter().any(|(existing, _)| *existing == key.as_str()))
                .map(|(key, value)| (key.as_str(), value.clone())),
        );
    }
    let run_crate_check = || {
        use watchdog::WatchedEnded;

        let started = Instant::now();
        let (ended, diagnostics) = watchdog::run_crate_watched(
            &argv,
            &project_dir,
            &env,
            &log_stem,
            args.harness.budgets.timeout_ms,
            args.harness.stall_secs,
        );
        let mut metrics = driver::RunMetrics { diagnostics, ..driver::RunMetrics::default() };
        if measure {
            metrics.profile = driver::read_profile(&project_dir);
            metrics.loc = ledger::count_crate_rust_loc(&project_dir);
        }
        let (status, exit_code, wall_ms, rss_bytes, first_error) = match ended {
            Ok(WatchedEnded::Exited(m)) => {
                let outcome = Ended::Exited(m);
                let combined = &metrics.diagnostics;
                let mut error = extract_first_error(combined);
                let (status, code) = if let Some(ui) = &directives {
                    evaluate_ui_outcome(ui, outcome, combined)
                } else if matches!(&spec.project, Some(Project::Glacier(_))) {
                    evaluate_glacier_outcome(outcome, combined, &error)
                } else {
                    classify_status(outcome, combined, &error)
                };
                if status == Status::CompileErr && code == 0 && directives.is_some()
                    && !fuel_failure(&strip_ansi(combined).to_ascii_lowercase(), code)
                {
                    error = "expected a compilation error, but check succeeded".to_owned();
                } else if status == Status::Ok {
                    error.clear();
                }
                (status, code, m.wall_ns / 1_000_000, m.rss_bytes, error)
            }
            Ok(WatchedEnded::Stalled { stall_ms, wall_ms, rss_bytes, last_phase }) => {
                let error = format!("stalled for {stall_ms} ms in {last_phase}");
                metrics.profile.slowest_phase = Some(last_phase.clone());
                metrics.failure = Some(ledger::FailKind::StallHang { stall_ms, wall_ms, last_phase });
                (Status::Timeout, -124, wall_ms, rss_bytes, error)
            }
            Ok(WatchedEnded::CeilingTimedOut { wall_ms, rss_bytes, last_phase }) => {
                let error = format!("watchdog ceiling after {wall_ms} ms in {last_phase}");
                metrics.profile.slowest_phase = Some(last_phase);
                (Status::Timeout, -124, wall_ms, rss_bytes, error)
            }
            Err(error) => {
                let elapsed = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                let reason = truncate_chars(&collapse_whitespace(&error), MAX_FIRST_ERROR_CHARS);
                (Status::FetchErr, -1, elapsed, 0, reason)
            }
        };
        let signature = normalize_signature(status, exit_code, &first_error, args.timeout_secs);
        let result = CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: spec.name.clone(),
            version: spec.version.clone(),
            status,
            exit_code,
            wall_ms,
            warm_ms: None,
            rss_bytes,
            first_error,
            signature,
        };
        (result, metrics)
    };
    let (mut result, mut metrics) = run_crate_check();
    if matches!(&spec.project, Some(Project::Perf(_))) && result.status == Status::Ok {
        // A warm failure may exit before writing either measurement. Keep the
        // incremental cache, but clear the cold telemetry in this scratch copy.
        for file in [blaze_paths::checkout::PROFILE, blaze_paths::checkout::START] {
            let path = project_dir.join(file);
            if let Err(error) = std::fs::remove_file(&path)
                && error.kind() != std::io::ErrorKind::NotFound
            {
                cleanup_crate_workspace(&crate_work);
                return promotion::preparation_failure(
                    spec, args, format!("clear {}: {error}", path.display()),
                    result.wall_ms, driver::RunMetrics::default(),
                );
            }
        }
        let (warm, warm_metrics) = run_crate_check();
        // Keep both timing columns, but classify failures using only the failing invocation.
        let cold_ms = result.wall_ms;
        let warm_ms = warm.wall_ms;
        if warm.status != Status::Ok {
            result = warm;
            metrics = warm_metrics;
        }
        result.wall_ms = cold_ms;
        result.warm_ms = Some(warm_ms);
    }
    cleanup_crate_workspace(&crate_work);
    (result, metrics)
}

fn cleanup_crate_workspace(path: &Path) {
    if let Err(e) = remove_tree_writable(path) {
        write_stderr(&format!("{SCRIPT}: warning: failed to remove {}: {e}\n", path.display()));
    }
}

fn cleanup_log_file(path: &Path) {
    if let Err(e) = std::fs::remove_file(path) {
        if e.kind() != std::io::ErrorKind::NotFound {
            write_stderr(&format!("{SCRIPT}: warning: failed to remove {}: {e}\n", path.display()));
        }
    }
}

fn collect_diagnostics<T: std::fmt::Debug>(
    mut ended: Result<T, String>,
    log: &Path,
) -> (Result<T, String>, String) {
    let mut combined = String::new();
    for extension in ["err", "out"] {
        let path = log.with_extension(extension);
        match read_text_lossy(&path) {
            Ok(text) => {
                combined.push_str(&text);
                if !combined.ends_with('\n') {
                    combined.push('\n');
                }
            }
            Err(e) => {
                let reason = format!("read diagnostics {}: {e}", path.display());
                ended = Err(match ended {
                    Ok(outcome) => format!("{outcome:?}: {reason}"),
                    Err(prior) => format!("{prior}; {reason}"),
                });
            }
        }
        cleanup_log_file(&path);
    }
    (ended, combined)
}

fn prepare_flagship(
    repo: &FlagshipRepo,
    repos_dir: &Path,
    env: &[(&str, OsString)],
    log: &Path,
    offline: bool,
) -> Result<PathBuf, String> {
    let dir = repos_dir.join(&repo.name);
    if dir.join(".git").is_dir()
        && run_corpus_git(&["rev-parse", "HEAD"], &dir, env, log)
            .is_ok_and(|head| head.trim() == repo.rev)
    {
        return Ok(dir);
    }
    if offline {
        return Err(format!("offline mode: missing checkout of {} at {}", repo.repo, repo.rev));
    }
    std::fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    if !dir.join(".git").is_dir() {
        run_corpus_git(&["init"], &dir, env, log)?;
    }
    let url = format!("https://github.com/{}.git", repo.repo);
    run_corpus_git(&["fetch", "--depth=1", "--no-tags", &url, &repo.rev], &dir, env, log)?;
    run_corpus_git(&["checkout", "--detach", "--force", &repo.rev], &dir, env, log)?;
    Ok(dir)
}

/// One aggregated Pareto failure cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FailureCluster {
    rank: usize,
    signature: String,
    status: Status,
    impacted_crates: usize,
    examples: Vec<String>,
    repro_cmd: String,
    sample_error: String,
}

fn failure_groups(results: &[CrateResult]) -> Vec<(&str, Vec<&CrateResult>)> {
    let mut grouped: BTreeMap<&str, Vec<&CrateResult>> = BTreeMap::new();
    for row in results.iter().filter(|row| row.status.is_failure()) {
        grouped.entry(row.signature.as_str()).or_default().push(row);
    }
    let mut groups: Vec<_> = grouped.into_iter().collect();
    groups.sort_by(|(a, members_a), (b, members_b)| {
        members_b.len().cmp(&members_a.len()).then_with(|| a.cmp(b))
    });
    groups
}

fn build_pareto_clusters(results: &[CrateResult], args: &Args) -> Vec<FailureCluster> {
    failure_groups(results)
        .into_iter()
        .enumerate()
        .filter_map(|(idx, (signature, mut members))| {
            members.sort_by(|a, b| {
                (a.wall_ms, a.name.len(), &a.name, &a.version).cmp(&(
                    b.wall_ms,
                    b.name.len(),
                    &b.name,
                    &b.version,
                ))
            });
            let first = members.first()?;
            Some(FailureCluster {
                rank: idx + 1,
                signature: signature.to_owned(),
                status: first.status,
                impacted_crates: members.len(),
                examples: members
                    .iter()
                    .take(3)
                    .map(|row| format!("{}@{}", row.name, row.version))
                    .collect(),
                repro_cmd: repro_command(first, args),
                sample_error: first.first_error.clone(),
            })
        })
        .collect()
}

fn shell_arg(arg: &str) -> String {
    if !arg.is_empty() && arg.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.@/:".contains(&b)) {
        return arg.to_owned();
    }
    format!("'{}'", arg.replace('\'', "'\\''"))
}

fn repro_command(row: &CrateResult, args: &Args) -> String {
    let mut cmd = vec!["blaze run -q -p scripts --bin corpus --".to_owned()];
    if let Some(suite) = args.suite {
        cmd.extend(["--suite".to_owned(), suite.as_str().to_owned()]);
    }
    for (flag, value) in [
        ("--only", format!("{}@{}", row.name, row.version)),
        ("--source", args.source.as_str().to_owned()),
        ("--kind", driver::blaze_subcommand(args).to_owned()),
        ("--mode", args.mode.as_str().to_owned()),
        ("--blaze", args.blaze.clone()),
        ("--blaze-workers", args.blaze_workers.to_string()),
        ("--timeout-secs", args.timeout_secs.to_string()),
        ("--fuel", args.fuel_limit.to_string()),
        ("--max-tmpfs-gib", args.max_tmpfs_gib.to_string()),
    ] {
        cmd.extend([flag.to_owned(), shell_arg(&value)]);
    }
    for (flag, path) in [
        ("--root", Some(args.root.as_path())),
        ("--harness", (args.source == Source::Harness).then_some(args.harness_path.as_path())),
        (
            "--local-cache",
            matches!(args.source, Source::LocalCache | Source::Top)
                .then_some(args.local_cache.as_path()),
        ),
        ("--list", args.list.as_deref()),
        (
            "--flagship-manifest",
            (args.suite == Some(Suite::Flagship)).then_some(args.flagship_manifest.as_path()),
        ),
        ("--blaze-home", args.blaze_home.as_deref()),
        ("--rustc-repos-dir", args.rustc_repos_dir.as_deref()),
    ] {
        if let Some(path) = path {
            cmd.extend([flag.to_owned(), shell_arg(&path.to_string_lossy())]);
        }
    }
    cmd.push(if args.shared_store { "--shared-store" } else { "--isolated-store" }.to_owned());
    if args.offline {
        cmd.push("--offline".to_owned());
    }
    if !args.warm_toolchain {
        cmd.push("--no-warm".to_owned());
    }
    cmd.join(" ")
}

struct ClusterDelta {
    signature: String,
    impacted_crates: usize,
}

struct ReportDiff {
    ratchet: ratchet::RatchetReport,
    regressions: Vec<CrateResult>,
    fixes: Vec<CrateResult>,
    new_clusters: Vec<ClusterDelta>,
    resolved_clusters: Vec<ClusterDelta>,
    baseline_pass_rate_tenths: i32,
    current_pass_rate_tenths: i32,
    pass_rate_delta_tenths: i32,
}

fn diff_reports(
    baseline: &[CrateResult],
    baseline_kind: Kind,
    current: &[CrateResult],
    kind: Kind,
) -> ReportDiff {
    let ratchet = ratchet::RatchetReport::compare(
        &ratchet::flat_entries(baseline, baseline_kind),
        &ratchet::flat_entries(current, kind),
    );
    // Retain the full current diagnostics for consumers of the original flat JSON diff.
    let rows: BTreeMap<_, _> = current
        .iter()
        .map(|row| (ledger::crate_id(&row.name, &row.version), row))
        .collect();
    let regressions = ratchet
        .correctness_regressions
        .iter()
        .filter_map(|regression| rows.get(&regression.crate_id).copied().cloned())
        .collect();
    let fixes = ratchet.newly_fixed.iter().filter_map(|id| rows.get(id).copied().cloned()).collect();
    let baseline_groups = failure_groups(baseline);
    let current_groups = failure_groups(current);
    let cluster_changes = |groups: &[(&str, Vec<&CrateResult>)],
                           previous: &[(&str, Vec<&CrateResult>)]| {
        let signatures: BTreeSet<_> = previous.iter().map(|(signature, _)| *signature).collect();
        groups
            .iter()
            .filter(|(signature, _)| !signatures.contains(signature))
            .map(|(signature, members)| ClusterDelta {
                signature: (*signature).to_owned(),
                impacted_crates: members.len(),
            })
            .collect()
    };
    let pass_rate = |rows: &[CrateResult]| {
        pct_tenths(
            rows.iter().filter(|row| row.status == Status::Ok).count(),
            rows.iter().filter(|row| row.status != Status::SkippedPlatform).count(),
        )
    };
    let baseline_pass_rate_tenths = pass_rate(baseline);
    let current_pass_rate_tenths = pass_rate(current);
    ReportDiff {
        ratchet,
        regressions,
        fixes,
        new_clusters: cluster_changes(&current_groups, &baseline_groups),
        resolved_clusters: cluster_changes(&baseline_groups, &current_groups),
        baseline_pass_rate_tenths,
        current_pass_rate_tenths,
        pass_rate_delta_tenths: current_pass_rate_tenths - baseline_pass_rate_tenths,
    }
}

fn escape_md_cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ").replace('\r', "")
}

fn md_code(text: &str) -> String {
    let fence = "`".repeat(text.split(|c| c != '`').map(str::len).max().unwrap_or(0) + 1);
    if fence.len() == 1 {
        format!("{fence}{text}{fence}")
    } else {
        format!("{fence} {text} {fence}")
    }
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

const REPORT_STATUSES: [Status; 6] = [
    Status::Ok,
    Status::CompileErr,
    Status::CrashSignal,
    Status::Timeout,
    Status::FetchErr,
    Status::SkippedPlatform,
];

fn outcome_counts(results: &[CrateResult]) -> [usize; 6] {
    REPORT_STATUSES.map(|status| results.iter().filter(|r| r.status == status).count())
}

fn wall_quantiles(results: &[CrateResult]) -> (u64, u64, u64) {
    let mut walls: Vec<_> = results.iter().map(|r| r.wall_ms).collect();
    walls.sort_unstable();
    let median = walls.get(walls.len() / 2).copied().unwrap_or(0);
    // floor(95 * n / 100) without overflowing the intermediate product.
    let last = walls.len().saturating_sub(1);
    let p95_index = last - last / 20;
    let p95 = walls.get(p95_index).copied().unwrap_or(0);
    let max = walls.last().copied().unwrap_or(0);
    (median, p95, max)
}

fn render_pareto_report(
    results: &[CrateResult],
    meta: &ReportMeta,
    args: &Args,
    diff: Option<&ReportDiff>,
) -> String {
    let mut out = diff.map(|d| d.ratchet.markdown()).unwrap_or_default();
    let total = results.len();
    let counts = outcome_counts(results);
    let [ok, _, _, _, _, skipped_platform] = counts;
    let runnable = total - skipped_platform;
    let total_failures = runnable - ok;
    let (median_ms, p95_ms, max_ms) = wall_quantiles(results);
    let suite = args.suite.map_or("legacy", Suite::as_str);
    let store = if args.shared_store { "shared host store" } else { "isolated tmpfs store" };

    push_line(&mut out, format_args!("# Blaze Crates.io Corpus Report"));
    push_line(&mut out, format_args!(""));
    push_line(
        &mut out,
        format_args!("- **Pass Rate:** {} ({ok} / {runnable})", format_pct1(ok, runnable)),
    );
    push_line(
        &mut out,
        format_args!(
            "- **Suite:** `{suite}` · **Store:** {store} · **Requested Fuel Limit:** {}",
            args.fuel_limit
        ),
    );
    push_line(&mut out, format_args!("- **Timestamp (UTC):** {}", utc_now()));
    push_line(&mut out, format_args!("- **Blaze:** `{}`", meta.blaze_version.trim()));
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
            "- **Peak Scratch Footprint:** {} ({}) · **GC runs:** {}",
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
    for (status, count) in REPORT_STATUSES.into_iter().zip(counts) {
        let label = status.as_str();
        push_line(
            &mut out,
            format_args!("| `{label}` | {count} | {} |", format_pct1(count, total)),
        );
    }

    if let Some(diff) = diff {
        render_markdown_diff(&mut out, diff);
    }

    let clusters = build_pareto_clusters(results, args);
    push_line(&mut out, format_args!(""));
    push_line(&mut out, format_args!("## Top-10 Blast-Radius Failure Clusters"));
    push_line(&mut out, format_args!(""));
    if clusters.is_empty() {
        push_line(&mut out, format_args!("No failures recorded."));
    }
    for cluster in clusters.iter().take(10) {
        let examples: Vec<_> = cluster.examples.iter().map(|example| md_code(example)).collect();
        push_line(
            &mut out,
            format_args!(
                "- **Cluster #{} [{} crates]** (`{}`): {}",
                cluster.rank,
                cluster.impacted_crates,
                cluster.status.as_str(),
                md_code(&cluster.signature)
            ),
        );
        push_line(&mut out, format_args!("  - Examples: {}", examples.join(", ")));
        push_line(&mut out, format_args!("  - Repro: {}", md_code(&cluster.repro_cmd)));
    }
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
            format_args!(
                "| Rank | Crates | % Fails | Cum % | Status | Failure Signature | Example Crates | Sample Exact Error |"
            ),
        );
        push_line(&mut out, format_args!("|---:|---:|---:|---:|---|---|---|---|"));
        let mut cum = 0usize;
        for cl in clusters.iter().take(25) {
            cum += cl.impacted_crates;
            push_line(
                &mut out,
                format_args!(
                    "| {} | {} | {} | {} | `{}` | {} | {} | {} |",
                    cl.rank,
                    cl.impacted_crates,
                    format_pct1(cl.impacted_crates, total_failures),
                    format_pct1(cum, total_failures),
                    cl.status.as_str(),
                    md_code(&escape_md_cell(&cl.signature)),
                    escape_md_cell(&cl.examples.join(", ")),
                    md_code(&escape_md_cell(&truncate_chars(&cl.sample_error, 120)))
                ),
            );
        }
    }

    if results.iter().any(|r| r.warm_ms.is_some()) {
        push_line(&mut out, format_args!(""));
        push_line(&mut out, format_args!("## rustc-perf Cold vs Warm Incremental"));
        push_line(&mut out, format_args!(""));
        push_line(&mut out, format_args!("| Benchmark | Cold (ms) | Warm (ms) |"));
        push_line(&mut out, format_args!("|---|---:|---:|"));
        for row in results {
            if let Some(warm_ms) = row.warm_ms {
                push_line(
                    &mut out,
                    format_args!("| {} | {} | {warm_ms} |", escape_md_cell(&row.name), row.wall_ms),
                );
            }
        }
    }

    let passing: Vec<String> = results
        .iter()
        .filter(|r| r.status == Status::Ok)
        .map(|r| format!("{}@{}", r.name, r.version))
        .collect();
    if !passing.is_empty() {
        push_line(&mut out, format_args!(""));
        push_line(&mut out, format_args!("## Passing Crates ({})", passing.len()));
        push_line(&mut out, format_args!(""));
        push_line(&mut out, format_args!("{}", passing.join(", ")));
    }

    out
}

fn render_markdown_diff(out: &mut String, diff: &ReportDiff) {
    let delta = diff.pass_rate_delta_tenths;
    let delta_sign = if delta < 0 { "-" } else { "+" };
    let delta_magnitude = delta.abs();
    push_line(out, format_args!(""));
    push_line(out, format_args!("## Baseline Diff"));
    push_line(out, format_args!(""));
    push_line(
        out,
        format_args!(
            "- Pass rate changed by {delta_sign}{}.{} percentage points",
            delta_magnitude / 10,
            delta_magnitude % 10
        ),
    );
    push_line(out, format_args!("- **Fixes ({})**", diff.fixes.len()));
    for row in &diff.fixes {
        push_line(out, format_args!("  - {}", md_code(&ledger::crate_id(&row.name, &row.version))));
    }
    for (label, clusters) in
        [("New Clusters", &diff.new_clusters), ("Resolved Clusters", &diff.resolved_clusters)]
    {
        push_line(out, format_args!("- **{label} ({})**", clusters.len()));
        for cluster in clusters {
            push_line(
                out,
                format_args!(
                    "  - {} ({} crates)",
                    md_code(&cluster.signature),
                    cluster.impacted_crates
                ),
            );
        }
    }
}

fn render_json_report(
    results: &[CrateResult],
    meta: &ReportMeta,
    args: &Args,
    diff: Option<&ReportDiff>,
) -> String {
    let counts = outcome_counts(results);
    let [ok, _, _, _, _, skipped] = counts;
    let total = results.len();
    let runnable = total - skipped;
    let failures = runnable - ok;
    let mut counts_json = json::map();
    counts_json.put("total", json::of(&total));
    for (status, count) in REPORT_STATUSES.into_iter().zip(counts) {
        counts_json.put(status.as_str(), json::of(&count));
    }

    let mut cumulative = 0;
    let clusters = build_pareto_clusters(results, args);
    let clusters_json = json::list(clusters.iter().map(|cluster| {
        cumulative += cluster.impacted_crates;
        json::object([
            ("rank", json::of(&cluster.rank)),
            ("impacted_crates", json::of(&cluster.impacted_crates)),
            (
                "share_pct",
                json::of(&(f64::from(pct_tenths(cluster.impacted_crates, failures)) / 10.0)),
            ),
            ("cum_pct", json::of(&(f64::from(pct_tenths(cumulative, failures)) / 10.0))),
            ("status", json::text(cluster.status.as_str())),
            ("signature", json::text(&cluster.signature)),
            ("examples", json::list(cluster.examples.iter().map(|example| json::text(example)))),
            ("repro_cmd", json::text(&cluster.repro_cmd)),
            ("sample_error", json::text(&cluster.sample_error)),
        ])
    }));

    let tenths = pct_tenths(ok, runnable);
    let (median, p95, max) = wall_quantiles(results);
    let mut report = json::map();
    for (field, value) in [
        ("schema_version", json::of(&1u64)),
        ("timestamp_utc", json::text(&utc_now())),
        ("blaze_version", json::text(meta.blaze_version.trim())),
        ("suite", json::of(&args.suite.map(Suite::as_str))),
        ("source", json::text(meta.source.as_str())),
        ("kind", json::text(meta.kind.as_str())),
        ("mode", json::text(meta.mode.as_str())),
        ("shared_store", json::of(&args.shared_store)),
        ("fuel_limit", json::of(&args.fuel_limit)),
        ("jobs", json::of(&meta.jobs)),
        ("blaze_workers", json::of(&meta.blaze_workers)),
        ("timeout_secs", json::of(&meta.timeout_secs)),
        ("counts", Value::Map(counts_json)),
        ("pass_rate_pct", json::of(&(f64::from(tenths) / 10.0))),
        ("pass_rate_tenths", json::of(&tenths)),
        (
            "wall_ms",
            json::object([
                ("total", json::of(&meta.total_wall_ms)),
                ("median", json::of(&median)),
                ("p95", json::of(&p95)),
                ("max", json::of(&max)),
            ]),
        ),
        ("total_target", json::of(&meta.total_target)),
        ("resumed_count", json::of(&meta.resumed_count)),
        ("store_shards", json::of(&meta.store_shards)),
        ("peak_tmpfs_bytes", json::of(&meta.peak_tmpfs_bytes)),
        ("gc_runs", json::of(&meta.gc_runs)),
        ("halted_reason", json::of(&meta.halted_reason.as_deref())),
        ("clusters", clusters_json),
        ("results", json::list(results.iter().map(CrateResult::to_json_value))),
    ] {
        report.put(field, value);
    }
    if let Some(diff) = diff {
        report.put("regressions", diff.ratchet.regressions_json());
        report.put("diff", report_diff_json(diff));
    } else {
        report.put("regressions", ratchet::RatchetReport::default().regressions_json());
    }
    json::to_string_pretty(&Value::Map(report))
}

fn report_diff_json(diff: &ReportDiff) -> Value {
    let rows = |results: &[CrateResult]| {
        json::list(results.iter().map(|row| {
            json::object([
                ("name", json::text(&row.name)),
                ("version", json::text(&row.version)),
                ("current_status", json::text(row.status.as_str())),
                ("signature", json::text(&row.signature)),
                ("first_error", json::text(&row.first_error)),
            ])
        }))
    };
    let clusters = |clusters: &[ClusterDelta]| {
        json::list(clusters.iter().map(|cluster| {
            json::object([
                ("signature", json::text(&cluster.signature)),
                ("impacted_crates", json::of(&cluster.impacted_crates)),
            ])
        }))
    };
    json::object([
        ("regressions", rows(&diff.regressions)),
        ("fixes", rows(&diff.fixes)),
        ("new_clusters", clusters(&diff.new_clusters)),
        ("resolved_clusters", clusters(&diff.resolved_clusters)),
        ("baseline_pass_rate_tenths", json::of(&diff.baseline_pass_rate_tenths)),
        ("current_pass_rate_tenths", json::of(&diff.current_pass_rate_tenths)),
        ("pass_rate_delta_tenths", json::of(&diff.pass_rate_delta_tenths)),
    ])
}

fn parse_report_kind(report: &Value) -> Result<Kind, String> {
    let obj = report.as_map().ok_or_else(|| "JSON report must be an object".to_owned())?;
    let kind = match obj.get("kind") {
        None => Kind::Check,
        Some(value) => value.as_str().and_then(Kind::parse)
            .ok_or_else(|| "invalid baseline kind".to_owned())?,
    };
    // Older reports recorded the requested kind even for a synthetic probe.
    if kind == Kind::Test && obj.get("mode").and_then(Value::as_str) == Some("wrapper")
        && obj.get("suite").and_then(Value::as_str) != Some(Suite::Flagship.as_str())
    {
        return Ok(Kind::Build);
    }
    Ok(kind)
}

fn parse_json_report_results(text: &str) -> Result<(Kind, Vec<CrateResult>), String> {
    let report = json::parse(text).map_err(|e| format!("invalid JSON report: {e}"))?;
    Ok((parse_report_kind(&report)?, parse_report_rows(&report)?))
}

fn parse_report_rows(report: &Value) -> Result<Vec<CrateResult>, String> {
    let Value::Map(report) = report else {
        return Err("JSON report must be an object".to_owned());
    };
    if report.get("schema_version").and_then(Value::as_u64) != Some(1) {
        return Err("JSON report must have schema_version 1".to_owned());
    }
    let results = report
        .get("results")
        .and_then(Value::as_list)
        .ok_or_else(|| "JSON report must contain a results array".to_owned())?;
    let mut seen = BTreeSet::new();
    let mut rows = Vec::new();
    for (idx, value) in results.iter().enumerate() {
        let row =
            CrateResult::from_json_value(value).map_err(|e| format!("results[{idx}]: {e}"))?;
        if !seen.insert((row.name.clone(), row.version.clone())) {
            return Err(format!("results[{idx}]: duplicate {}@{}", row.name, row.version));
        }
        rows.push(row);
    }
    Ok(rows)
}

fn query_blaze_version(blaze_bin: &str) -> Result<String, String> {
    match run_within(&[blaze_bin, "--version"], Path::new("/"), VERSION_TIMEOUT) {
        Ok(Some(ran)) if ran.status == 0 => {
            let line = ran.out().lines().next().unwrap_or("").trim().to_owned();
            if line.is_empty() {
                Err(format!("{blaze_bin} --version returned no version"))
            } else {
                Ok(line)
            }
        }
        Ok(Some(ran)) => Err(format!("{blaze_bin} --version exited {}: {}", ran.status, ran.err())),
        Ok(None) => Err(format!("{blaze_bin} --version timed out")),
        Err(e) => Err(e),
    }
}

fn warm_one_shard(
    args: &Args,
    warm_workers: usize,
    work_root: &Path,
    logs_dir: &Path,
    shard_idx: usize,
    child_env: &[(&str, OsString)],
) -> Result<u64, String> {
    let warm_log = logs_dir.join(format!("warm-toolchain-shard-{shard_idx}"));
    let warm_dir = work_root.join(format!("_warmup-shard-{shard_idx}"));
    let warm_src = warm_dir.join("src");
    let setup = std::fs::create_dir_all(&warm_src)
        .and_then(|()| std::fs::write(
            warm_dir.join("Cargo.toml"),
            "[package]\nname = \"blaze-corpus-warmup\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
        ))
        .and_then(|()| std::fs::write(warm_dir.join("build.rs"), "fn main() {}\n"))
        .and_then(|()| std::fs::write(warm_src.join("lib.rs"), "pub fn _warm() -> usize { 0 }\n"));
    let result = if let Err(e) = setup {
        Err(format!("failed to prepare warmup dir {}: {e}", warm_dir.display()))
    } else {
        let mut warm_argv = vec![
            args.blaze.clone(),
            "check".to_owned(),
            "--workers".to_owned(),
            warm_workers.to_string(),
        ];
        if args.offline {
            warm_argv.push("--offline".to_owned());
        }
        match child::run_logged(&warm_argv, &warm_dir, child_env, &warm_log, WARM_TIMEOUT) {
            Ok(Ended::Exited(m)) if m.status == 0 => Ok(m.wall_ns),
            Ok(other) => {
                let path = warm_log.with_extension("err");
                let reason = match read_text_lossy(&path) {
                    Ok(text) => extract_first_error(&text),
                    Err(e) => format!("read {}: {e}", path.display()),
                };
                Err(format!("ended with {other:?} ({reason})"))
            }
            Err(e) => Err(format!("failed to run: {e}")),
        }
    };
    cleanup_crate_workspace(&warm_dir);
    for ext in ["out", "err"] {
        let p = warm_log.with_extension(ext);
        cleanup_log_file(&p);
    }
    result
}

fn run_corpus(mut args: Args) {
    let run_started = Instant::now();
    args.harness.apply_legacy_timeout(args.timeout_secs);
    if let Some(compiler) = &mut args.harness.ref_rustc {
        if compiler.components().count() > 1 {
            *compiler = std::path::absolute(&*compiler)
                .unwrap_or_else(|e| fail(SCRIPT, &format!("resolve {}: {e}", compiler.display())));
        }
    }
    if Path::new(&args.blaze).components().count() > 1 {
        args.blaze = std::path::absolute(&args.blaze)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("resolve {}: {e}", args.blaze)))
            .into_os_string()
            .into_string()
            .unwrap_or_else(|_| fail(SCRIPT, "resolved Blaze executable path is not UTF-8"));
    }
    let host = HostEnv::capture().unwrap_or_else(|e| fail(SCRIPT, &e));
    let offline_cargo_home = std::env::var_os("CARGO_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| host.user_home.join(".cargo"));
    let offline_cargo_home = std::path::absolute(&offline_cargo_home)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("resolve {}: {e}", offline_cargo_home.display())));
    if args.local_cache.as_os_str().is_empty() {
        args.local_cache = offline_cargo_home.join("registry/cache");
    }
    let args = &args;
    let blaze_version = query_blaze_version(&args.blaze).unwrap_or_else(|e| fail(SCRIPT, &e));
    let root = match validate_tmpfs_root(&args.root) {
        Ok(p) => p,
        Err(e) => fail(SCRIPT, &e),
    };
    if let Err(e) = check_linux_tmpfs_mount(&root, args.shared_store) {
        fail(SCRIPT, &e);
    }

    let cargo_home = root.join("cargo-home");
    let work_root = root.join("work");
    let logs_dir = root.join("logs");
    let sparse_index_dir = root.join("sparse-index");
    let repos_dir = root.join("repos");
    for dir in [&root, &cargo_home, &work_root, &logs_dir, &sparse_index_dir] {
        if let Err(e) = std::fs::create_dir_all(dir) {
            fail(SCRIPT, &format!("failed to create {}: {e}", dir.display()));
        }
    }
    let sparse_index = SparseIndexCache::new(sparse_index_dir, args.offline);

    let shared_blaze_home = args
        .shared_store
        .then(|| {
            args.blaze_home
                .clone()
                .or_else(|| host.blaze_home.clone())
                .unwrap_or_else(|| host.user_home.join(blaze_paths::ROOT))
        })
        .map(|path| {
            std::path::absolute(&path).unwrap_or_else(|e| {
                fail(SCRIPT, &format!("resolve BLAZE_HOME {}: {e}", path.display()))
            })
        });
    let isolated_home = shard_home_path(&root, 0, 1);
    let toolchain_source = shared_blaze_home.is_none().then(|| {
        prepare_shared_toolchain_source(&args.blaze, &host, &root)
            .unwrap_or_else(|e| fail(SCRIPT, &e))
    });
    let cargo_for_child =
        if args.shared_store && args.offline { &offline_cargo_home } else { &cargo_home };
    let child_env = host.child_env_for_store(
        shared_blaze_home.as_deref(),
        &isolated_home,
        cargo_for_child,
        args.fuel_limit,
    );
    if matches!(args.harness.iteration, Some(ledger::IterationMode::ReprosOnly)) {
        if let Some(source) = &toolchain_source {
            seed_tmpfs_blaze_home(source, &isolated_home).unwrap_or_else(|e| fail(SCRIPT, &e));
        }
        let repro_plan = ledger::CorpusLedger::new().plan_iteration(
            &[],
            &ledger::IterationMode::ReprosOnly,
            "",
            &BTreeMap::new(),
            driver::effective_target_layer(args),
            &scheduler::DepGraph::new(),
            Some(args.harness.repro_dir.as_path()),
        );
        let passed = driver::run_repro_files(&repro_plan.repro_files, args, &child_env, &logs_dir)
            .unwrap_or_else(|e| fail(SCRIPT, &e));
        if passed == 0 || passed != repro_plan.repro_files.len() {
            fail(SCRIPT, &format!("{passed}/{} repros passed", repro_plan.repro_files.len()));
        }
        return;
    }

    let specs = load_suite_specs(args, &root, &child_env);
    let specs = match specs {
        Ok(s) if !s.is_empty() => s,
        Ok(_) => fail(SCRIPT, "corpus selection is empty"),
        Err(e) => fail(SCRIPT, &e),
    };
    if let Some(dir) = &args.harness.sync_mirror {
        let stats = mirror::sync_mirror(dir, &specs, args.offline, &logs_dir)
            .unwrap_or_else(|e| fail(SCRIPT, &e));
        write_stderr(&format!("{SCRIPT}: mirror {} {stats:?}\n", dir.display()));
        if stats.failed != 0 {
            fail(SCRIPT, &format!("{} mirror downloads failed", stats.failed));
        }
    }
    if args.harness.uses_dag_pipeline(args.suite, &root) {
        if let Some(source) = &toolchain_source {
            seed_tmpfs_blaze_home(source, &isolated_home).unwrap_or_else(|e| fail(SCRIPT, &e));
        }
        let initial_bytes = dir_size_bytes(&root);
        let state = Mutex::new(RunnerState {
            checkpoint_path: args.checkpoint_path(&root),
            root: root.clone(),
            max_tmpfs_bytes: args.max_tmpfs_gib.saturating_mul(GIB_BYTES),
            shared_store: args.shared_store,
            peak_tmpfs_bytes: initial_bytes,
            gc_runs: 0,
            completed_since_check: 0,
            counts: RunningCounts::default(),
            halted_reason: None,
        });
        let halted = AtomicBool::new(false);
        driver::run_dag_iteration(
            &specs,
            args,
            &blaze_version,
            &root,
            &work_root,
            &logs_dir,
            &repos_dir,
            &child_env,
            &sparse_index,
            &state,
            &halted,
            run_started,
        );
        return;
    }

    let baseline = args.baseline.as_deref().map(|path| {
        let text = std::fs::read_to_string(path)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("read baseline {}: {e}", path.display())));
        parse_json_report_results(&text)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("parse baseline {}: {e}", path.display())))
    });
    let checkpoint_path = args.checkpoint_path(&root);
    let checkpoint_enabled = args.only.is_empty() || args.checkpoint.is_some();
    let existing = if checkpoint_enabled {
        load_checkpoint(&checkpoint_path).unwrap_or_else(|e| fail(SCRIPT, &e))
    } else {
        BTreeMap::new()
    };

    let mut pending = Vec::new();
    let digest = rerun::compute_blaze_binary_digest(&args.blaze).unwrap_or_else(|e| fail(SCRIPT, &e));
    let mut resumed_results = Vec::new();
    for spec in &specs {
        let key = (spec.name.clone(), spec.version.clone());
        let identity = Checkpoint::new(spec, args, &digest);
        if let Some(done) = existing.get(&key).filter(|row| row.reusable_for(&identity)) {
            resumed_results.push(done.clone());
        } else {
            pending.push(spec.clone());
        }
    }

    let prior: &[CrateResult] = baseline.as_ref().map_or(&[], |(_, rows)| rows.as_slice());
    let pending = schedule_flat(pending, args.harness.order, prior);

    let worker_count = args.jobs.clamp(1, pending.len().max(1));
    let shard_count = if args.shared_store {
        1
    } else {
        args.store_shards.min(worker_count)
    };
    if shard_count == 0 {
        fail(SCRIPT, "at least one store shard is required");
    }
    let shard_envs: Vec<_> = (0..shard_count)
        .map(|shard_idx| {
            let shard_home = shard_home_path(&root, shard_idx, shard_count);
            if let Some(source) = &toolchain_source {
                seed_tmpfs_blaze_home(source, &shard_home).unwrap_or_else(|e| fail(SCRIPT, &e));
            }
            host.child_env_for_store(
                shared_blaze_home.as_deref(),
                &shard_home,
                cargo_for_child,
                args.fuel_limit,
            )
        })
        .collect();
    let shard_env_refs: Vec<_> = shard_envs.iter().map(Vec::as_slice).collect();

    write_stderr(&format!(
        "{SCRIPT}: {blaze_version} · source={} kind={} mode={} · {} total ({} resumed, {} pending) · jobs={}×workers={} · shards={} · root={}\n",
        args.source.as_str(),
        driver::blaze_subcommand(args),
        args.mode.as_str(),
        specs.len(),
        resumed_results.len(),
        pending.len(),
        args.jobs,
        args.blaze_workers,
        shard_count,
        root.display()
    ));

    // Warm stdlib/toolchain records AND native build-script sysroot once per shard before
    // fanning out N workers by checking a tiny 3-line probe crate with a 1-line `build.rs`.
    // This populates both `core`/`alloc`/`std` Names+Heads and `native-sysroot-v1` so
    // concurrent crates (including those with `build.rs` like syn/getrandom/libc/serde) never
    // race cold-compiling stdlib or native sysroots under per-crate timeouts.
    if args.warm_toolchain && !pending.is_empty() {
        let total_warm_budget = args
            .jobs
            .saturating_mul(args.blaze_workers)
            .clamp(1, host_cores().min(32));
        let warm_workers = (total_warm_budget / shard_count).max(1);
        write_stderr(&format!(
            "{SCRIPT}: warming stdlib + build-script sysroot across {shard_count} store(s) (--workers {warm_workers} each)...\n"
        ));
        if shard_count == 1 {
            if let Some(env0) = shard_envs.first() {
                match warm_one_shard(args, warm_workers, &work_root, &logs_dir, 0, env0) {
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
            std::thread::scope(|scope| {
                let mut warmups = Vec::new();
                for (shard_idx, shard_env) in shard_envs.iter().enumerate() {
                    let work_root_ref = &work_root;
                    let logs_dir_ref = &logs_dir;
                    let spawn_res = std::thread::Builder::new()
                        .name(format!("corpus-warm-{shard_idx}"))
                        .spawn_scoped(scope, move || {
                            match warm_one_shard(
                                args,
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
                            }
                        });
                    warmups.push(spawn_res.unwrap_or_else(|e| {
                        fail(SCRIPT, &format!("failed to spawn warmup shard {shard_idx}: {e}"))
                    }));
                }
                for (shard_idx, worker) in warmups.into_iter().enumerate() {
                    let message = worker.join().unwrap_or_else(|_| {
                        fail(SCRIPT, &format!("warmup shard {shard_idx} panicked"))
                    });
                    write_stderr(&message);
                }
            });
        }
    }

    let initial_bytes = dir_size_bytes(&root);
    let initial_counts = RunningCounts::from_results(&resumed_results);
    let state = Mutex::new(RunnerState {
        checkpoint_path: checkpoint_path.clone(),
        root: root.clone(),
        max_tmpfs_bytes: args.max_tmpfs_gib.saturating_mul(GIB_BYTES),
        shared_store: args.shared_store,
        peak_tmpfs_bytes: initial_bytes,
        gc_runs: 0,
        completed_since_check: 0,
        counts: initial_counts,
        halted_reason: None,
    });
    let halted = AtomicBool::new(false);
    let total_target = specs.len();

    let next_idx = AtomicUsize::new(0);
    let results_buf: Mutex<Vec<CrateResult>> = Mutex::new(Vec::new());
    let progress_buf: Mutex<Vec<String>> = Mutex::new(Vec::new());
    if !pending.is_empty() {
        std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for (worker_id, worker_env_ref) in
                shard_env_refs.iter().copied().cycle().take(worker_count).enumerate()
            {
                let pending_ref = &pending;
                let work_root_ref = &work_root;
                let logs_dir_ref = &logs_dir;
                let repos_dir_ref = &repos_dir;
                let shard_envs_ref = shard_env_refs.as_slice();
                let sparse_index_ref = &sparse_index;
                let state_ref = &state;
                let halted_ref = &halted;
                let next_idx_ref = &next_idx;
                let results_buf_ref = &results_buf;
                let progress_buf_ref = &progress_buf;
                let digest = &digest;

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
                            let (mut res, metrics) = run_one_crate(
                                spec,
                                args,
                                work_root_ref,
                                logs_dir_ref,
                                worker_env_ref,
                                sparse_index_ref,
                                idx,
                                repos_dir_ref,
                                false,
                            );
                            res.checkpoint = Some(Checkpoint::new(spec, args, digest));
                            if metrics.stage.is_some() || res.status.is_failure() {
                                let entry = driver::build_ledger_entry(&res, &metrics, args, "");
                                res.stages = metrics.stage.map(|_| entry.stages());
                                res.fail_kind = Some(entry.fail_kind);
                            }
                            let (done_n, summary_line) = {
                                let mut guard = state_ref
                                    .lock()
                                    .unwrap_or_else(|e| fail(SCRIPT, &format!("update runner state: {e}")));
                                if checkpoint_enabled && guard.halted_reason.is_none() {
                                    if let Err(e) = append_checkpoint(&guard.checkpoint_path, &res) {
                                        guard.halted_reason = Some(e);
                                        halted_ref.store(true, Ordering::Relaxed);
                                    }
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
                            check_sharded_tmpfs_budget(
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
                                if res.status == Status::Ok { "" } else { res.signature.as_str() }
                            );
                            {
                                let mut pbuf = progress_buf_ref
                                    .lock()
                                    .unwrap_or_else(|e| fail(SCRIPT, &format!("queue progress: {e}")));
                                pbuf.push(line);
                                if let Some(sline) = summary_line {
                                    pbuf.push(sline);
                                }
                            }
                            {
                                let mut rbuf = results_buf_ref
                                    .lock()
                                    .unwrap_or_else(|e| fail(SCRIPT, &format!("queue results: {e}")));
                                rbuf.push(res);
                            }
                        }
                    });
                workers.push(spawn_res.unwrap_or_else(|e| {
                    fail(SCRIPT, &format!("failed to spawn worker {worker_id}: {e}"))
                }));
            }

            // Main thread drains progress lines to stderr so only the main thread locks stderr.
            loop {
                let drained = {
                    let mut pbuf = progress_buf.lock()
                        .unwrap_or_else(|e| fail(SCRIPT, &format!("drain progress: {e}")));
                    std::mem::take(&mut *pbuf)
                };
                for line in drained {
                    write_stderr(&line);
                }
                if workers.iter().all(std::thread::ScopedJoinHandle::is_finished) {
                    break;
                }
                #[expect(
                    clippy::disallowed_methods,
                    reason = "corpus main thread polls worker progress queue every 100ms to stream stderr cleanly"
                )]
                std::thread::sleep(Duration::from_millis(100));
            }
            for (worker_id, worker) in workers.into_iter().enumerate() {
                if worker.join().is_err() {
                    fail(SCRIPT, &format!("corpus worker {worker_id} panicked"));
                }
            }
        });
        let remaining = progress_buf.into_inner()
            .unwrap_or_else(|e| fail(SCRIPT, &format!("drain progress: {e}")));
        for line in remaining {
            write_stderr(&line);
        }
    }

    let fresh_results = results_buf.into_inner()
        .unwrap_or_else(|e| fail(SCRIPT, &format!("collect results: {e}")));

    // Final exact tmpfs peak measurement.
    check_sharded_tmpfs_budget(&state, &halted, &args.blaze, &shard_env_refs, &logs_dir, true);

    let (peak_tmpfs_bytes, gc_runs, halted_reason) = {
        let guard = state.lock()
            .unwrap_or_else(|e| fail(SCRIPT, &format!("read final runner state: {e}")));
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
        kind: Kind::from_target(driver::effective_target_layer(args)),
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

    let diff = baseline.as_ref().map(|(kind, previous)| {
        diff_reports(previous, *kind, &ordered, meta.kind)
    });
    let report_md = render_pareto_report(&ordered, &meta, args, diff.as_ref());
    if let Some(report_path) = &args.report {
        write_report(report_path, &report_md);
    }
    if let Some(report_path) = &args.json_report {
        write_report(report_path, &render_json_report(&ordered, &meta, args, diff.as_ref()));
    }
    write_stdout(&report_md);
    if let Some(reason) = meta.halted_reason {
        fail(SCRIPT, &reason);
    }
}

fn write_report(path: &Path, text: &str) {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        if let Err(e) = std::fs::create_dir_all(parent) {
            fail(SCRIPT, &format!("create report directory {}: {e}", parent.display()));
        }
    }
    if let Err(e) = atomic::write(path, text.as_bytes()) {
        fail(SCRIPT, &format!("write report {}: {e}", path.display()));
    }
}

fn load_suite_specs(
    args: &Args,
    root: &Path,
    env: &[(&str, OsString)],
) -> Result<Vec<CrateSpec>, String> {
    match args.suite {
        Some(Suite::Flagship) => {
            return Ok(load_flagship_manifest(&args.flagship_manifest)?
                .into_iter()
                .filter(|repo| args.selects(&repo.name, &repo.tag))
                .take(args.limit.unwrap_or(usize::MAX))
                .map(|repo| CrateSpec {
                    name: repo.name.clone(),
                    version: repo.tag.clone(),
                    estimated_weight: repo.weight,
                    project: Some(Project::Flagship(repo)),
                    tarball: None,
                })
                .collect());
        }
        Some(Suite::RustcSuites) => return load_rustc_suites(args, root, env),
        Some(Suite::Crater) | None => {}
    }

    let limit = args.effective_limit();
    let discovery_limit = if args.only.is_empty() { limit } else { None };
    if args.source == Source::Top && !args.only.is_empty() {
        let exact: Option<Vec<_>> = args
            .only
            .iter()
            .map(|selector| {
                let (name, version) = selector.rsplit_once('@')?;
                if !valid_crate_name(name)
                    || !valid_registry_token(version)
                    || SemVer::parse(version).is_none()
                {
                    return None;
                }
                Some(CrateSpec::registry(name.to_owned(), version.to_owned(), None))
            })
            .collect();
        if let Some(mut specs) = exact {
            let mut seen = BTreeSet::new();
            specs.retain(|spec| seen.insert((spec.name.clone(), spec.version.clone())));
            specs.truncate(limit.unwrap_or(usize::MAX));
            // Cargo nests archives under a registry identifier. Never substitute
            // an unrelated private registry's package for a crates.io selector.
            let mut caches = vec![args.local_cache.clone()];
            match std::fs::read_dir(&args.local_cache) {
                Ok(entries) => {
                    for entry in entries {
                        let entry = entry.map_err(|e| format!("read {}: {e}", args.local_cache.display()))?;
                        let name = entry.file_name();
                        let name = name.to_string_lossy();
                        if (name.starts_with("index.crates.io-") || name == "github.com-1ecc6299db9ec823")
                            && entry.file_type().map_err(|e| format!("stat {}: {e}", entry.path().display()))?.is_dir()
                        {
                            caches.push(entry.path());
                        }
                    }
                    caches.sort();
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("read {}: {e}", args.local_cache.display())),
            }
            for spec in &mut specs {
                for dir in &caches {
                    if let Some(path) = mirror::find_tarball(dir, &spec.name, &spec.version)? {
                        spec.tarball = Some(path);
                        break;
                    }
                }
            }
            return Ok(specs);
        }
    }
    let mut specs = match args.source {
        Source::Harness => load_harness_crates(&args.harness_path, discovery_limit),
        Source::Top if args.harness.mirror_dir().is_some() => {
            mirror::load_or_fetch_top_list(
                args.harness.mirror_dir().ok_or("mirror directory is required")?,
                limit.unwrap_or(DEFAULT_TOP_LIMIT),
                args.offline,
            )
        }
        Source::Top if args.offline => {
            let default_cache = default_top_cache_path(root, limit.unwrap_or(DEFAULT_TOP_LIMIT));
            let cache = args.list.as_deref().unwrap_or(&default_cache);
            load_list_file(cache, discovery_limit)
        }
        Source::Top => {
            let limit = limit.unwrap_or(DEFAULT_TOP_LIMIT);
            let default_cache = default_top_cache_path(root, limit);
            let cache = args.list.as_deref().unwrap_or(&default_cache);
            load_top_crates(limit, Some(cache))
        }
        Source::LocalCache => load_local_cache_crates(&args.local_cache, discovery_limit, args),
        Source::List => {
            let path = args.list.as_deref().ok_or("list path is required when source is list")?;
            load_list_file(path, discovery_limit)
        }
    }?;
    specs.retain(|spec| args.selects(&spec.name, &spec.version));
    specs.truncate(limit.unwrap_or(usize::MAX));
    Ok(specs)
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
        check(validate_tmpfs_root(Path::new("/tmp")).is_err(), "refuses bare /tmp");
        check(
            validate_tmpfs_root(Path::new("/home/ix/blaze-corpus")).is_err(),
            "refuses /home/ix path",
        );
        check(validate_tmpfs_root(Path::new("relative/corpus")).is_err(), "refuses relative path");
        check(
            validate_tmpfs_root(Path::new("/tmp/blaze-corpus/../../home/ix")).is_err(),
            "refuses parent traversal escaping /tmp",
        );
    }

    // 2. JSONL checkpoint write + resume + malformed-line refusal.
    let tmp = TempDir::new("blaze-corpus-selftest-")
        .unwrap_or_else(|e| fail(SCRIPT, &format!("TempDir failed: {e}")));
    let binary = tmp.path().join("digest-fixture");
    let bytes = vec![42_u8; 32_769];
    std::fs::write(&binary, &bytes)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("write digest fixture: {e}")));
    let path = binary.to_str().unwrap_or_else(|| fail(SCRIPT, "non-UTF8 fixture path"));
    let digest = rerun::compute_blaze_binary_digest(path).unwrap_or_else(|e| fail(SCRIPT, &e));
    check(
        digest == blaze_hex::Hex(&blaze_sha256::digest(&bytes)).to_string(),
        "compiler digest includes every chunk and the final partial read",
    );
    let small = tmp.path().join("tiny.crate");
    std::fs::write(&small, [0_u8; 80])
        .unwrap_or_else(|e| fail(SCRIPT, &format!("write size fixture: {e}")));
    let large = CrateSpec::registry("large".to_owned(), "1".to_owned(), Some(binary));
    let tiny = CrateSpec::registry("tiny".to_owned(), "1".to_owned(), Some(small));
    check(
        large.schedule_loc(37) == 37 && tiny.schedule_loc(0) == 2
            && schedule_flat(vec![large, tiny], scheduler::ScheduleOrder::Curriculum, &[])
                .first().is_some_and(|spec| spec.name == "tiny"),
        "prior LOC takes precedence and cold crates of equal weight sort by archive size",
    );
    let ckpt = tmp.path().join("checkpoint.jsonl");
    let mut check_args = Args::default();
    check_args.harness.promote = false;
    let spec = CrateSpec::registry("serde".to_owned(), "1.0.219".to_owned(), None);
    let identity = Checkpoint::new(&spec, &check_args, &digest);
    let row_ok = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: Some(identity.clone()),
        name: "serde".to_owned(),
        version: "1.0.219".to_owned(),
        status: Status::Ok,
        exit_code: 0,
        wall_ms: 412,
        warm_ms: None,
        rss_bytes: 24_000_000,
        first_error: String::new(),
        signature: "ok".to_owned(),
    };
    let row_err = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: "tokio".to_owned(),
        version: "1.44.0".to_owned(),
        status: Status::CompileErr,
        exit_code: 1,
        wall_ms: 1500,
        warm_ms: Some(200),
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
    let warm_entry = driver::build_ledger_entry(
        &row_err, &driver::RunMetrics::default(), &check_args, "fixture",
    );
    check(
        warm_entry.elapsed_ms == 200 && row_err.wall_ms == 1500 && row_err.warm_ms == Some(200),
        "a warm failure is charged only for its own invocation",
    );
    let fuel_row = CrateResult {
        fail_kind: Some(ledger::FailKind::PerfAnomaly {
            slowest_phase: "check".to_owned(), ms_per_kloc: 10, fuel_exhausted: true,
        }),
        ..row_err.clone()
    };
    check(
        CrateResult::from_json_line(&fuel_row.to_json_line()).is_ok_and(|row| {
            ratchet::flat_entries(&[row], Kind::Check).values().any(|entry| {
                entry.fuel_exhausted && Some(&entry.fail_kind) == fuel_row.fail_kind.as_ref()
            })
        }),
        "flat checkpoint preserves fuel exhaustion even when the first error is unrelated",
    );
    let local = CrateSpec { project: Some(Project::Perf(tmp.path().to_owned())), ..spec.clone() };
    let local_identity = Checkpoint::new(&local, &check_args, &digest);
    let local_row = CrateResult { checkpoint: Some(local_identity.clone()), ..row_ok.clone() };
    check(
        local_identity.execution_profile.is_empty() && !local_row.reusable_for(&local_identity),
        "an unhashed local path cannot establish a reusable pass",
    );
    let legacy = CrateResult { checkpoint: None, ..row_ok.clone() };
    check(
        row_ok.reusable_for(&identity) && !legacy.reusable_for(&identity)
            && !row_ok.reusable_for(&Checkpoint { kind: Kind::Test, ..identity.clone() })
            && !row_ok.reusable_for(&Checkpoint { rev: "changed".to_owned(), ..identity.clone() })
            && !row_ok.reusable_for(&Checkpoint::new(&spec, &check_args, "changed"))
            && ratchet::flat_entries(&[legacy], Kind::Check).get("serde@1.0.219")
                .is_some_and(|row| row.check_passed && !row.build_passed && !row.test_passed),
        "checkpoint reuse requires the same command, compiler and revision",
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
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: "a".to_owned(),
            version: "1.0.0".to_owned(),
            status: Status::CompileErr,
            exit_code: 1,
            wall_ms: 100,
            warm_ms: None,
            rss_bytes: 0,
            first_error: first_a,
            signature: sig_a.clone(),
        },
        CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: "b".to_owned(),
            version: "2.0.0".to_owned(),
            status: Status::CompileErr,
            exit_code: 1,
            wall_ms: 200,
            warm_ms: None,
            rss_bytes: 0,
            first_error: first_b,
            signature: sig_b,
        },
        CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: "c".to_owned(),
            version: "0.1.0".to_owned(),
            status: Status::Timeout,
            exit_code: -124,
            wall_ms: 60_000,
            warm_ms: None,
            rss_bytes: 0,
            first_error: "timed out after 60s".to_owned(),
            signature: "timeout: exceeded 60s".to_owned(),
        },
    ];
    let clusters = build_pareto_clusters(&cluster_rows, &Args::default());
    check(
        matches!(clusters.as_slice(), [first, second]
            if first.impacted_crates == 2 && first.signature == sig_a && second.impacted_crates == 1),
        "Pareto cluster leaderboard ranks largest failure cluster first",
    );

    // 4. Tarball filename parsing & CLI/JSON parsing parity.
    check(
        parse_crate_tarball_filename("proc-macro2-1.0.94.crate")
            == Some(("proc-macro2".to_owned(), "1.0.94".to_owned()))
            && parse_crate_tarball_filename("rand_chacha-0.10.0-alpha.1.crate")
                == Some(("rand_chacha".to_owned(), "0.10.0-alpha.1".to_owned()))
            && parse_crate_tarball_filename("foo-2-1.0.0.crate")
                == Some(("foo-2".to_owned(), "1.0.0".to_owned()))
            && parse_crate_tarball_filename("foo-1.2.crate").is_none(),
        "parse_crate_tarball_filename splits hyphenated crate names and versions accurately",
    );
    let precedence = [
        "1.0.0-rc", "1.0.0-rc.2", "1.0.0-rc.10", "1.0.0-rc.a", "1.0.0",
    ];
    check(
        precedence.iter().zip(precedence.iter().skip(1)).all(|(a, b)| {
            SemVer::parse(a).zip(SemVer::parse(b)).is_some_and(|(a, b)| a < b)
        }) && SemVer::parse("1.0.0-rc.2+build.1")
            .zip(SemVer::parse("1.0.0-rc.2+build.2"))
            .is_some_and(|(a, b)| a == b),
        "archive and dependency ordering share SemVer precedence and ignore build metadata",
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
        json_args
            .as_ref()
            .is_ok_and(|a| a.source == Source::Top && a.limit == Some(50) && a.max_tmpfs_gib == 16),
        "strict JSON Input parses into canonical Args",
    );
    let bad_json = json::parse(r#"{"unknown_field": 1}"#)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("selftest bad json parse failed: {e}")));
    check(input::of::<Args>(&bad_json, "").is_err(), "strict JSON Input refuses unknown fields");

    ladder_cases::run().unwrap_or_else(|e| fail(SCRIPT, &e));
    run_report_selftest_cases();
    run_suite_selftest_cases();
    rustc_suites_selftest();
    drop(tmp);
}

fn run_suite_selftest_cases() {
    let check = |holds: bool, what: &str| expect(SCRIPT, holds, what);
    let schedule = ["tokio", "serde", "bevy", "reth", "regex"]
        .map(|name| CrateSpec::registry(name.to_owned(), "1".to_owned(), None));
    let ordered = schedule_flat(schedule.to_vec(), scheduler::ScheduleOrder::Curriculum, &[]);
    check(
        ordered.iter().map(|spec| spec.name.as_str()).eq(["serde", "regex", "tokio", "bevy", "reth"]),
        "flat curriculum starts small and breaks weight ties by input order",
    );
    check(
        schedule_flat(schedule.to_vec(), scheduler::ScheduleOrder::Downloads, &[]) == schedule,
        "flat downloads order preserves the source ranking",
    );

    let names =
        ["reth", "bevy", "helix", "freya", "tokio", "clap", "ripgrep", "just", "syn", "serde"];
    let mut manifest = String::from("# fixture\n\n");
    for (index, name) in names.iter().enumerate() {
        let extra = if *name == "tokio" { "--offline | BUILD=1,MODE=fast" } else { "- | -" };
        push_line(
            &mut manifest,
            format_args!("{name} | example/{name} | v1 | {index:040x} | {} | {extra}", index + 1),
        );
    }
    let repos = parse_flagship_manifest(&manifest).unwrap_or_else(|e| fail(SCRIPT, &e));
    check(
        repos.iter().map(|repo| repo.name.as_str()).eq(names)
            && repos.get(4).is_some_and(|repo| {
                repo.weight == 5 && repo.check_args == ["--offline"] && repo.env.len() == 2
            }),
        "flagship parses ten records, argument words and environment pairs",
    );
    check(
        parse_flagship_manifest("a | e/a | v1 | abcd | 1 | - | -").is_err(),
        "flagship rejects abbreviated pins",
    );
    let Some(repo) = repos.get(4) else { fail(SCRIPT, "missing flagship fixture") };
    let profile = |repo: FlagshipRepo| {
        let spec = CrateSpec {
            name: repo.name.clone(), version: repo.tag.clone(), estimated_weight: repo.weight,
            tarball: None, project: Some(Project::Flagship(repo)),
        };
        Checkpoint::new(&spec, &Args::default(), "fixture").execution_profile
    };
    let original = profile(repo.clone());
    check(
        !original.is_empty()
            && original != profile(FlagshipRepo { rev: "f".repeat(40), ..repo.clone() })
            && original != profile(FlagshipRepo { check_args: Vec::new(), ..repo.clone() })
            && original != profile(FlagshipRepo { env: Vec::new(), ..repo.clone() }),
        "flagship passes depend on the pin, command arguments and environment",
    );
    let on_disk = Path::new(DEFAULT_FLAGSHIP_MANIFEST);
    if on_disk.is_file() {
        check(
            load_flagship_manifest(on_disk).is_ok_and(|repos| {
                repos.iter().map(|repo| repo.name.as_str()).eq(names)
                    && repos.get(4).is_some_and(|repo| repo.check_args.is_empty())
            }),
            "checked-in flagship pins match the expected repositories and Tokio uses default flags",
        );
    }

    let payload = json::parse(
        r#"{
        "suite":"crater","shared_store":false,"fuel_limit":17,"json_report":"current.json",
        "baseline":"old.json","only":["serde@1.2.3"],"flagship_manifest":"pins.txt",
        "blaze_home":"host-store","rustc_repos_dir":"checkouts"
    }"#,
    )
    .unwrap_or_else(|e| fail(SCRIPT, &format!("parse suite fixture: {e}")));
    check(
        input::of::<Args>(&payload, "").is_ok_and(|args| {
            args.suite == Some(Suite::Crater)
                && args.source == Source::Top
                && !args.shared_store
                && args.fuel_limit == 17
                && args.json_report.as_deref() == Some(Path::new("current.json"))
                && args.baseline.as_deref() == Some(Path::new("old.json"))
                && args.selects("serde", "1.2.3")
                && !args.selects("serde", "1.2.4")
                && args.flagship_manifest == Path::new("pins.txt")
                && args.blaze_home.as_deref() == Some(Path::new("host-store"))
                && args.rustc_repos_dir.as_deref() == Some(Path::new("checkouts"))
        }),
        "strict JSON accepts every new typed field",
    );
    for invalid in [
        r#"{"suite":"other"}"#,
        r#"{"fuel_limit":0}"#,
        r#"{"only":"serde"}"#,
        r#"{"shared_store":"yes"}"#,
    ] {
        let value = json::parse(invalid)
            .unwrap_or_else(|e| fail(SCRIPT, &format!("parse invalid suite fixture: {e}")));
        check(
            input::of::<Args>(&value, "").is_err(),
            "strict JSON rejects invalid suite configuration",
        );
    }

    let cli = ["--suite", "flagship", "--only", "syn", "--fuel", "10"];
    check(
        parse_cli_flags(&cli.map(str::to_owned)).is_ok_and(|args| {
            args.shared_store
                && args.jobs == host_cores().clamp(1, 10)
                && args.fuel_limit == 10
                && args.selects("syn", "v1")
        }),
        "suite CLI selects shared store and bounded host parallelism by default",
    );
    let host = HostEnv {
        user_home: PathBuf::from("/home/corpus"),
        blaze_home: None,
        path: OsString::from("/bin"),
        sdkroot: None,
    };
    let env = host.child_env_for_store(
        Some(Path::new("/home/shared-store")),
        Path::new("scratch/home"),
        Path::new("scratch/cargo-home"),
        10,
    );
    check(
        env.iter().any(|(key, value)| {
            *key == blaze_paths::env_vars::BLAZE_HOME && value == "/home/shared-store"
        }) && env.iter().any(|(key, value)| *key == "HOME" && value == "/home/corpus"),
        "shared runs pass through the host home and selected Blaze store",
    );
}

fn run_report_selftest_cases() {
    let check = |holds: bool, what: &str| expect(SCRIPT, holds, what);
    for (a, b) in [
        (
            "error: crate `serde` has no names record this command (its `CrateScope` task failed: /tmp/run-a/anything)",
            "note: check scope holds `tokio`, which has no names record this command (its `CrateScope` task failed: /Users/run-b/anything)",
        ),
        (
            "error: crate `serde` has no names record this command (it has no `Names` task: engine_names.rs `plan`)",
            "note: check scope holds `tokio`, which has no names record this command (it has no `Names` task: engine_names.rs `plan`)",
        ),
        (
            "error: the names record of crate `serde` could not be read: bad key aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa at /Users/a/src/lib.rs:18:6",
            "the names record of crate `tokio` could not be read: bad key bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb at /tmp/b/src/lib.rs:1234:56",
        ),
        (
            "error: its check scope could not be made: bad `serde` key aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa at src/serde.rs:89:1",
            "its check scope could not be made: bad `tokio` key bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb at src/tokio.rs:10:2",
        ),
    ] {
        let a = normalize_signature(Status::CompileErr, 1, &extract_first_error(a), 60);
        let b = normalize_signature(Status::CompileErr, 1, &extract_first_error(b), 60);
        check(
            a == b && a.starts_with("ScopeRefusal:"),
            &format!("ScopeRefusals cluster: {a} vs {b}"),
        );
    }
    let diagnostic = "error: rejected serde@1.0.219 ItemKey(42) DefId(99) PTy(5) PExpr(99) 0x7fffe7 C:\\Users\\a\\data";
    check(
        normalize_error_text(diagnostic)
            == "error: rejected <crate>@<version> ItemKey(<n>) DefId(<n>) PTy(<n>) PExpr(<n>) 0x<hex> <path>",
        "normalization removes crate versions, node indexes, pointers and drive paths",
    );
    let ice_a = "thread 'worker' panicked at /private/a/crates/blaze-cli/src/engine.rs:42:1";
    let ice_b = "thread 'worker' panicked at /Volumes/b/crates/blaze-cli/src/check.rs:42:1";
    check(
        normalize_error_text(ice_a) != normalize_error_text(ice_b),
        "different Blaze compiler files retain distinct ICE signatures",
    );
    #[expect(blaze::tmp_path, reason = "normalization fixture includes an absolute scratch path")]
    let noisy = format!(
        "error: /dev/shm/work /tmp/work /home/worker /Users/worker /Volumes/data src/main.rs:12:3 {} {} {}",
        "a".repeat(32),
        "b".repeat(40),
        "c".repeat(64),
    );
    check(
        normalize_error_text(&noisy)
            == "error: <path> <path> <path> <path> <path> <src>.rs:<line> <hash> <hash> <hash>",
        "normalization removes scratch and host paths, source positions and supported hashes",
    );
    let fuel = "error: fuel exhausted after 1_000_000 operations (BLAZE_FUEL_LIMIT)";
    let ended = Ended::Exited(child::Measured { wall_ns: 10, rss_bytes: 0, cpu_ns: 0, status: 1 });
    let (status, exit_code) = classify_status(ended, fuel, &extract_first_error(fuel));
    for mixed in [
        "error[E0308]: mismatched types\nnote: could not resolve unsupported target windows",
        "error: unknown failure\nnote: compile_error!(\"requires Windows\")",
        "error: could not compile crate\nnote: failed to fetch dependency",
    ] {
        check(
            classify_status(ended, mixed, &extract_first_error(mixed)).0 == Status::CompileErr,
            "compiler diagnostics take precedence over incidental environment keywords",
        );
    }
    check(
        status == Status::CompileErr
            && normalize_signature(status, exit_code, fuel, 60) == "fuel exhausted"
            && evaluate_glacier_outcome(ended, fuel, fuel).0 == Status::CompileErr
            && evaluate_ui_outcome(&parse_ui_directives("//@ check-fail"), ended, fuel).0 == Status::CompileErr,
        "fuel exhaustion becomes a bounded failure with a stable signature",
    );

    let row = |name: &str, wall_ms, status: Status, signature: &str| CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: name.to_owned(),
        version: "1.0.0".to_owned(),
        status,
        exit_code: i32::from(status.is_failure()),
        wall_ms,
        warm_ms: None,
        rss_bytes: 0,
        first_error: if status.is_failure() { signature.to_owned() } else { String::new() },
        signature: signature.to_owned(),
    };
    let args = Args {
        source: Source::Top,
        suite: Some(Suite::Crater),
        shared_store: true,
        ..Args::default()
    };
    let examples = [
        row("slow", 100, Status::CompileErr, "same error"),
        row("aa", 20, Status::CompileErr, "same error"),
        row("c", 25, Status::CompileErr, "same error"),
        row("b", 20, Status::CompileErr, "same error"),
        row("other", 5, Status::CompileErr, "other error"),
    ];
    let clusters = build_pareto_clusters(&examples, &args);
    check(
        matches!(clusters.as_slice(), [first, _]
            if first.rank == 1
                && first.impacted_crates == 4
                && first.examples == ["b@1.0.0", "aa@1.0.0", "c@1.0.0"]
                && first.repro_cmd.contains("--suite crater --only b@1.0.0")),
        "blast-radius ranking chooses the three smallest repros and pins the quickest example",
    );

    let serde_ok = row("serde", 20, Status::Ok, "ok");
    let wrapper = Args { kind: Kind::Test, mode: Mode::Wrapper, ..Args::default() };
    let legacy = json::object([("kind", json::text("test")), ("mode", json::text("wrapper"))]);
    let flagship = json::object([
        ("kind", json::text("test")),
        ("mode", json::text("wrapper")),
        ("suite", json::text("flagship")),
    ]);
    check(parse_report_kind(&flagship) == Ok(Kind::Test), "flagship checkouts run real tests");
    let probe_kind = Kind::from_target(driver::effective_target_layer(&wrapper));
    check(
        probe_kind == Kind::Build && parse_report_kind(&legacy) == Ok(probe_kind)
            && ratchet::flat_entries(std::slice::from_ref(&serde_ok), probe_kind)
                .get("serde@1.0.0").is_some_and(|entry| entry.build_passed && !entry.test_passed),
        "synthetic probes report a library build even when the requested stage was test",
    );
    let log_err = row("log", 20, Status::CompileErr, "old error");
    let mut bench = row("bench", 40, Status::Ok, "ok");
    bench.warm_ms = Some(8);
    let skipped = row("target", 10, Status::SkippedPlatform, "skipped");
    let baseline = [serde_ok, log_err, bench.clone(), skipped.clone()];
    let current = [
        row("serde", 20, Status::CompileErr, "new error"),
        row("log", 20, Status::Ok, "ok"),
        bench,
        skipped,
        row("other", 30, Status::CompileErr, "new error"),
    ];
    let diff = diff_reports(&baseline, args.kind, &current, args.kind);
    check(
        current.get(..1) == Some(diff.regressions.as_slice())
            && current.get(1..2) == Some(diff.fixes.as_slice())
            && matches!(diff.new_clusters.as_slice(), [new]
                if new.signature == "new error" && new.impacted_crates == 2)
            && matches!(diff.resolved_clusters.as_slice(), [old] if old.signature == "old error")
            && diff.baseline_pass_rate_tenths == 667
            && diff.current_pass_rate_tenths == 500
            && diff.pass_rate_delta_tenths == -167,
        "planted regression and fix affect exactly their items, clusters, and runnable pass rates",
    );
    let meta = ReportMeta {
        blaze_version: "blaze selftest".to_owned(),
        source: Source::Top,
        kind: Kind::Check,
        mode: Mode::Auto,
        jobs: 1,
        blaze_workers: 1,
        store_shards: 1,
        timeout_secs: 60,
        total_target: current.len(),
        resumed_count: 0,
        total_wall_ms: 100,
        peak_tmpfs_bytes: 0,
        gc_runs: 0,
        halted_reason: None,
    };
    let markdown = render_pareto_report(&current, &meta, &args, Some(&diff));
    check(
        markdown.starts_with("## Regressions")
            && markdown.contains("**Cluster #1 [2 crates]** (`compile_err`): `new error`")
            && markdown.contains("**Pass Rate:** 50.0% (2 / 4)")
            && markdown.contains("| bench | 40 | 8 |"),
        "Markdown renders blast radius, runnable pass rate, and both benchmark timings",
    );
    let specs = ["slow", "unknown", "quick"]
        .map(|name| CrateSpec::registry(name.to_owned(), "1.0.0".to_owned(), None));
    let mut old = [row("slow", 200, Status::Ok, "ok"), row("quick", 40, Status::Ok, "ok")];
    let ordered = schedule_flat(specs.to_vec(), scheduler::ScheduleOrder::Fastest, &old);
    check(
        ordered.iter().map(|spec| spec.name.as_str()).eq(["quick", "slow", "unknown"]),
        "flat fastest prefers prior latency and leaves unknown costs until last",
    );
    let [_, quick] = &mut old;
    quick.rss_bytes = 16 * MIB_BYTES;
    let mut changed = old.clone();
    let [slow, quick] = &mut changed;
    slow.wall_ms = 250;
    quick.rss_bytes = 20 * MIB_BYTES;
    let at_limit = diff_reports(&old, args.kind, &changed, args.kind);
    check(
        !render_pareto_report(&changed, &meta, &args, Some(&at_limit)).starts_with("## Regressions"),
        "exactly 25% growth does not trip the flat ratchet",
    );
    let [slow, quick] = &mut changed;
    slow.wall_ms = 251;
    quick.rss_bytes = 21 * MIB_BYTES;
    let over_limit = diff_reports(&old, args.kind, &changed, args.kind);
    let markdown = render_pareto_report(&changed, &meta, &args, Some(&over_limit));
    check(
        markdown.split_once("# Blaze").is_some_and(|(header, _)| {
            header.starts_with("## Regressions")
                && header.contains("slow@1.0.0")
                && header.contains("quick@1.0.0")
        }),
        "wall time and RSS regressions lead the flat report without a correctness failure",
    );
    let rendered = render_json_report(&current, &meta, &args, Some(&diff));
    let report = json::parse(&rendered)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("report JSON did not parse: {e}")));
    let Value::Map(ref report) = report else {
        fail(SCRIPT, "report JSON was not an object");
    };
    check(
        report
            .get("counts")
            .and_then(Value::as_map)
            .and_then(|counts| counts.get("ok"))
            .and_then(Value::as_u64)
            == Some(2)
            && report
                .get("clusters")
                .and_then(Value::as_list)
                .is_some_and(|clusters| clusters.len() == 1)
            && report.get("regressions") == Some(&diff.ratchet.regressions_json())
            && report.get("diff") == Some(&report_diff_json(&diff))
            && parse_json_report_results(&rendered)
                .is_ok_and(|(kind, rows)| kind == meta.kind && rows.as_slice() == current),
        "JSON report round-trips counts, clusters, baseline diff, and exact rows with warm timings",
    );
}

fn selftest() {
    run_selftest_cases();
    write_stdout(&format!("{SCRIPT} selftest: ok\n"));
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| {
            fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))
        }))
        .collect();
    match args.as_slice() {
        [one] if one == "selftest" => selftest(),
        [one] if one == "-h" || one == "--help" => {
            write_stdout(DOC);
            exit(0)
        }
        [one] if !one.starts_with('-') => {
            let parsed = input::parse::<Args>(one, SCRIPT);
            run_corpus(parsed);
        }
        [first, ..] if first.starts_with('-') => match parse_cli_flags(&args) {
            Ok(parsed) => run_corpus(parsed),
            Err(msg) => fail(SCRIPT, &msg),
        },
        _ => {
            write_stderr(&format!("usage: {SCRIPT} '<json>' | --source ... | selftest\n\n{DOC}"));
            exit(1)
        }
    }
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Args, CrateResult, CrateSpec, DISABLED_TEST_CFG_ATOM, Duration, GIB_BYTES, HttpOutcome,
        Kind, MIB_BYTES, Mode, Path, ReportMeta, RunningCounts, SemVer, Source, SparseIndexCache,
        Status, TempDir, append_checkpoint, classify_http_status, default_top_cache_path,
        extract_first_error, format_progress_summary, input, json, load_checkpoint, load_top_crates,
        must_ok, neutralize_cfg_test_in_rust_source, normalize_signature, parse_cli_flags,
        parse_curl_http_response, remove_extra_target_files_for_check, render_pareto_report,
        resolve_cargo_lock, retry_backoff_for_attempt, run_selftest_cases, semver_matches,
        shard_home_path, sparse_index_relpath, strip_dev_and_extra_targets_from_toml,
        validate_tmpfs_root, write_top_cache,
    };
    #[cfg(unix)]
    use super::{copy_tree_safe_symlinks, create_symlink, seed_tmpfs_blaze_home};

    #[track_caller]
    fn must_some<T>(value: Option<T>, context: &str) -> T {
        let Some(value) = value else { panic!("{context}") };
        value
    }

    #[cfg(unix)]
    #[track_caller]
    fn must_err<T: std::fmt::Debug, E>(result: Result<T, E>, context: &str) -> E {
        match result {
            Err(error) => error,
            Ok(value) => panic!("{context}: got {value:?}"),
        }
    }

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
        #[expect(blaze::tmp_path, reason = "unit test verifies valid /tmp subdirectory acceptance")]
        let ok = validate_tmpfs_root(Path::new("/tmp/blaze-corpus-unit"));
        assert!(ok.is_ok());
    }

    #[test]
    fn checkpoint_resume_skips_completed_and_preserves_order() {
        let tmp = must_ok(TempDir::new("blaze-corpus-unit-ckpt-"), "tempdir");
        let ckpt = tmp.path().join("state.jsonl");
        let first = CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: "alpha".to_owned(),
            version: "1.0.0".to_owned(),
            status: Status::Ok,
            exit_code: 0,
            wall_ms: 120,
            warm_ms: None,
            rss_bytes: 10_000_000,
            first_error: String::new(),
            signature: "ok".to_owned(),
        };
        let second = CrateResult {
            fail_kind: None,
            stages: None,
            checkpoint: None,
            name: "beta".to_owned(),
            version: "2.1.0".to_owned(),
            status: Status::Timeout,
            exit_code: -124,
            wall_ms: 60_000,
            warm_ms: None,
            rss_bytes: 0,
            first_error: "timed out after 60s".to_owned(),
            signature: "timeout: exceeded 60s".to_owned(),
        };
        must_ok(append_checkpoint(&ckpt, &first), "append first");
        must_ok(append_checkpoint(&ckpt, &second), "append second");
        let loaded = must_ok(load_checkpoint(&ckpt), "reload");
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
        assert!(s1.contains("<src>.rs:<line>"));
    }

    #[test]
    fn pareto_report_contains_metrics_and_clusters() {
        let rows = vec![
            CrateResult {
                fail_kind: None,
                stages: None,
                checkpoint: None,
                name: "itoa".to_owned(),
                version: "1.0.18".to_owned(),
                status: Status::Ok,
                exit_code: 0,
                wall_ms: 300,
                warm_ms: None,
                rss_bytes: 20_000_000,
                first_error: String::new(),
                signature: "ok".to_owned(),
            },
            CrateResult {
                fail_kind: None,
                stages: None,
                checkpoint: None,
                name: "foo".to_owned(),
                version: "0.1.0".to_owned(),
                status: Status::CompileErr,
                exit_code: 1,
                wall_ms: 500,
                warm_ms: None,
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
        let md = render_pareto_report(&rows, &meta, &Args::default(), None);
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

        let v105 = must_some(SemVer::parse("1.0.5"), "semver");
        let v120 = must_some(SemVer::parse("1.2.0"), "semver");
        let v200 = must_some(SemVer::parse("2.0.0"), "semver");
        let v023 = must_some(SemVer::parse("0.2.3"), "semver");
        let v030 = must_some(SemVer::parse("0.3.0"), "semver");
        assert!(semver_matches("^1.0", &v120));
        assert!(semver_matches("^1.0.*", &v120));
        assert!(!semver_matches("1.0.*", &v120));
        assert!(!semver_matches("1.*.3", &v120));
        assert!(!semver_matches(">1", &v120));
        assert!(SemVer::parse("1.2.3.4").is_none());
        assert!(!semver_matches("^1.0", &v200));
        assert!(semver_matches("~1.0.1", &v105));
        assert!(!semver_matches("~1.0.1", &v120));
        assert!(semver_matches("^0.2.1", &v023));
        assert!(!semver_matches("^0.2.1", &v030));
        assert!(semver_matches(">=1.0.0, <2.0.0", &v120));

        let tmp = must_ok(TempDir::new("blaze-corpus-unit-idx-"), "tempdir");
        let idx_dir = tmp.path().join("sparse");
        must_ok(std::fs::create_dir_all(&idx_dir), "mkdir");
        must_ok(
            std::fs::write(
                idx_dir.join("alpha.ndjson"),
                r#"{"name":"alpha","vers":"1.0.0","deps":[{"name":"beta_alias","package":"beta","req":"^0.2","features":[],"optional":false,"default_features":true,"kind":"normal"},{"name":"crit","req":"^0.8","features":[],"optional":false,"default_features":true,"kind":"dev"}],"cksum":"aaaa","features":{},"yanked":false}"#,
            ),
            "write alpha",
        );
        must_ok(
            std::fs::write(
                idx_dir.join("beta.ndjson"),
                concat!(
                    r#"{"name":"beta","vers":"0.2.1","deps":[],"cksum":"bbbb1","features":{},"yanked":false}"#,
                    "\n",
                    r#"{"name":"beta","vers":"0.2.9","deps":[],"cksum":"bbbb9","features":{},"yanked":false}"#,
                    "\n",
                    r#"{"name":"beta","vers":"0.3.0","deps":[],"cksum":"bbbb3","features":{},"yanked":false}"#
                ),
            ),
            "write beta",
        );
        let cache = SparseIndexCache::new(idx_dir, true);
        let spec = CrateSpec::registry("alpha".to_owned(), "1.0.0".to_owned(), None);
        let lock = must_ok(resolve_cargo_lock(&spec, false, None, &cache), "resolve");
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
        let tmp = must_ok(TempDir::new("blaze-corpus-unit-extra-"), "tempdir");
        let root = tmp.path();
        must_ok(std::fs::create_dir_all(root.join("src")), "src dir");
        must_ok(std::fs::create_dir_all(root.join("tests")), "tests dir");
        must_ok(std::fs::create_dir_all(root.join("benches")), "benches dir");
        must_ok(std::fs::create_dir_all(root.join("examples")), "examples dir");
        must_ok(std::fs::create_dir_all(root.join("extra")), "extra dir");
        must_ok(std::fs::write(root.join("src/lib.rs"), "pub fn ok() {}\n"), "write lib");
        must_ok(std::fs::write(root.join("tests/it.rs"), "#[test] fn a() {}\n"), "write test");
        must_ok(std::fs::write(root.join("benches/b.rs"), "fn main() {}\n"), "write bench");
        must_ok(std::fs::write(root.join("examples/e.rs"), "fn main() {}\n"), "write example");
        must_ok(std::fs::write(root.join("extra/bench.rs"), "fn main() {}\n"), "write extra");

        must_ok(
            remove_extra_target_files_for_check(
                root,
                &[
                    "extra/bench.rs".to_owned(),
                    "src/lib.rs".to_owned(),
                    "../escape.rs".to_owned(),
                ],
            ),
            "remove extra targets",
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
    use proptest::prelude::Strategy;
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
        let tmp = must_ok(TempDir::new("blaze-corpus-unit-topcache-"), "tempdir");
        let cache = default_top_cache_path(tmp.path(), 1000);
        assert_eq!(cache, tmp.path().join("top-1000.txt"));

        let specs = vec![
            CrateSpec::registry("serde".to_owned(), "1.0.228".to_owned(), None),
            CrateSpec::registry("indexmap".to_owned(), "2.14.2".to_owned(), None),
            CrateSpec::registry("base64".to_owned(), "0.23.1".to_owned(), None),
        ];
        must_ok(write_top_cache(&cache, &specs), "write top-1000.txt");
        let raw = must_ok(std::fs::read_to_string(&cache), "read top-1000.txt");
        assert_eq!(raw, "serde 1.0.228\nindexmap 2.14.2\nbase64 0.23.1\n");

        // Resume via load_top_crates reads the cached file directly and honours `limit`.
        let reloaded = must_ok(load_top_crates(2, Some(&cache)), "load cached top");
        assert_eq!(reloaded.len(), 2);
        assert!(reloaded.iter().eq(specs.iter().take(2)));
    }

    #[test]
    fn crates_io_http_retry_and_backoff_handle_429_and_5xx() {
        let (body, code) = must_ok(parse_curl_http_response("{\"crates\":[]}\n200\n"), "parse 200");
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
        let tmp = must_ok(TempDir::new("blaze-corpus-unit-clang-sym-"), "tempdir");
        let src_tc = tmp.path().join("src-toolchain");
        let clang_bin = src_tc.join("clang/abc123/bin");
        let clang_lib = src_tc.join("clang/abc123/lib");
        must_ok(std::fs::create_dir_all(&clang_bin), "mkdir clang bin");
        must_ok(std::fs::create_dir_all(&clang_lib), "mkdir clang lib");
        must_ok(std::fs::write(clang_bin.join("clang-23"), b"fake-clang-23"), "write clang-23");
        must_ok(std::fs::write(clang_bin.join("lld"), b"fake-lld"), "write lld");
        must_ok(std::fs::write(clang_lib.join("libclang.so.23.1.4"), b"fake-libclang"), "write libclang");

        must_ok(create_symlink(Path::new("clang-23"), &clang_bin.join("clang")), "link clang");
        must_ok(create_symlink(Path::new("clang"), &clang_bin.join("clang++")), "link clang++");
        must_ok(create_symlink(Path::new("lld"), &clang_bin.join("ld.lld")), "link ld.lld");
        must_ok(
            create_symlink(
                Path::new("libclang.so.23.1.4"),
                &clang_lib.join("libclang.so.23.1"),
            ),
            "link libclang.so.23.1",
        );
        must_ok(
            create_symlink(
                Path::new("libclang.so.23.1"),
                &clang_lib.join("libclang.so"),
            ),
            "link libclang.so",
        );
        must_ok(
            create_symlink(Path::new("../bin/clang-23"), &clang_lib.join("parent-ok")),
            "link parent-ok",
        );

        let dst_tc = tmp.path().join("dst-toolchain");
        must_ok(copy_tree_safe_symlinks(&src_tc, &dst_tc), "copy safe symlinks");

        let dst_clang = dst_tc.join("clang/abc123/bin/clang");
        let dst_clangxx = dst_tc.join("clang/abc123/bin/clang++");
        let dst_lld = dst_tc.join("clang/abc123/bin/ld.lld");
        let dst_lib = dst_tc.join("clang/abc123/lib/libclang.so");
        let dst_parent_ok = dst_tc.join("clang/abc123/lib/parent-ok");
        assert!(must_ok(std::fs::symlink_metadata(&dst_clang), "stat clang").file_type().is_symlink());
        assert_eq!(must_ok(std::fs::read_link(&dst_clang), "read_link clang"), Path::new("clang-23"));
        assert_eq!(must_ok(std::fs::read_link(&dst_clangxx), "read_link clang++"), Path::new("clang"));
        assert_eq!(must_ok(std::fs::read_link(&dst_lld), "read_link ld.lld"), Path::new("lld"));
        assert_eq!(
            must_ok(std::fs::read_link(&dst_lib), "read_link libclang.so"),
            Path::new("libclang.so.23.1")
        );
        assert_eq!(must_ok(std::fs::read(&dst_clangxx), "follow clang++"), b"fake-clang-23");
        assert_eq!(must_ok(std::fs::read(&dst_lld), "follow ld.lld"), b"fake-lld");
        assert_eq!(must_ok(std::fs::read(&dst_lib), "follow libclang.so"), b"fake-libclang");
        assert_eq!(must_ok(std::fs::read(&dst_parent_ok), "follow parent-ok"), b"fake-clang-23");

        // Seeding a shard home symlinks `toolchain/` directly with zero copy overhead.
        let shard0 = shard_home_path(tmp.path(), 0, 2);
        let shard1 = shard_home_path(tmp.path(), 1, 2);
        must_ok(seed_tmpfs_blaze_home(&dst_tc, &shard0), "seed shard 0");
        must_ok(seed_tmpfs_blaze_home(&dst_tc, &shard1), "seed shard 1");
        let s0_tc = shard0.join(blaze_paths::home::TOOLCHAIN);
        let s1_tc = shard1.join(blaze_paths::home::TOOLCHAIN);
        assert!(must_ok(std::fs::symlink_metadata(&s0_tc), "stat s0 tc").file_type().is_symlink());
        assert!(must_ok(std::fs::symlink_metadata(&s1_tc), "stat s1 tc").file_type().is_symlink());
        assert_eq!(
            must_ok(std::fs::read(s0_tc.join("clang/abc123/bin/clang")), "read via shard0"),
            b"fake-clang-23"
        );
        assert_eq!(
            must_ok(std::fs::read(s1_tc.join("clang/abc123/bin/ld.lld")), "read via shard1"),
            b"fake-lld"
        );

        // Escaping relative symlink MUST be refused.
        let esc_src = tmp.path().join("esc-src");
        must_ok(std::fs::create_dir_all(esc_src.join("clang/bin")), "mkdir esc");
        must_ok(
            create_symlink(
                Path::new("../../../etc/passwd"),
                &esc_src.join("clang/bin/escape"),
            ),
            "create escaping link",
        );
        let esc_err = must_err(
            copy_tree_safe_symlinks(&esc_src, &tmp.path().join("esc-dst")),
            "escaping symlink must be refused",
        );
        assert!(esc_err.contains("escaping symlink"), "unexpected err: {esc_err}");

        // Absolute symlink MUST be refused.
        let abs_src = tmp.path().join("abs-src");
        must_ok(std::fs::create_dir_all(abs_src.join("clang/bin")), "mkdir abs");
        must_ok(
            create_symlink(Path::new("/etc/passwd"), &abs_src.join("clang/bin/abs")),
            "create absolute link",
        );
        let abs_err = must_err(
            copy_tree_safe_symlinks(&abs_src, &tmp.path().join("abs-dst")),
            "absolute symlink must be refused",
        );
        assert!(abs_err.contains("absolute symlink"), "unexpected err: {abs_err}");
    }

    #[test]
    fn store_shards_cli_json_and_home_paths() {
        let cli = must_ok(
            parse_cli_flags(&[
                "--jobs".to_owned(),
                "8".to_owned(),
                "--store-shards".to_owned(),
                "4".to_owned(),
            ]),
            "parse --store-shards 4",
        );
        assert_eq!(cli.store_shards, 4);
        assert!(parse_cli_flags(&["--store-shards".to_owned(), "0".to_owned()]).is_err());
        assert!(parse_cli_flags(&["--store-shards".to_owned(), "65".to_owned()]).is_err());

        let jval = must_ok(json::parse(r#"{"store_shards": 4, "jobs": 8}"#), "json");
        let parsed = must_ok(input::of::<Args>(&jval, ""), "parse json store_shards");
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
