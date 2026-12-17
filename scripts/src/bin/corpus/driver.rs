//! Live production driver wiring the 5-layer persistent ledger, leaf-first topological DAG
//! scheduler, linear-envelope anomaly evaluator, shared-CAS mirror, and `ZIR`-aware Perses
//! shrinker into `corpus.rs`.

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fmt::Write as _,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use blaze_script::{
    input::{Fields, InputError},
    json, run_within,
};

use super::{
    Args, CrateResult, CrateSpec, Mode, SCRIPT, SparseIndexCache, Status, Suite, TempDir,
    check_tmpfs_budget, classify_status, cleanup_crate_workspace, escape_md_cell,
    extract_first_error, input_path,
    ledger::{
        self, AnomalyBudgets, CorpusLedger, FailKind, IterationMode, LedgerEntry, PassLayer,
        ProfileMetrics, crate_id,
    },
    normalize_error_text, optional_input_path,
    perses::{self, OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkTarget},
    prepare_crate_workspace, push_line,
    ratchet::{self, RatchetReport},
    rerun, run_one_crate, shell_arg,
    scheduler::{
        self, BlastRadiusCluster, CascadeAttribution, CrateScheduleMeta, DepGraph, DirectFailure,
        ShippedSchedulerPolicy, TopoScheduler,
    },
    watchdog::{WatchedEnded, run_crate_watched},
    write_report, write_stderr, write_stdout,
};

pub(crate) const DEFAULT_REPRO_DIR: &str = "tests/corpus_regressions";
pub(crate) const MAX_TOP_CRATES: usize = 5_000;
// Some ps implementations report only completed CPU seconds. Allow a tick plus jitter.
const MIN_STALL_SECS: u64 = 2;
const MAX_STALL_SECS: u64 = 3600;

/// Typed options for the 5-layer ledger, DAG scheduler, anomaly envelopes, local mirror,
/// and automated `ZIR`-aware Perses shrinker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HarnessOptions {
    explicit_dag: bool,
    promote_specified: bool,
    shrink_specified: bool,
    pub(crate) order: scheduler::ScheduleOrder,
    pub(crate) promote: bool,
    pub(crate) hermetic_tests: bool,
    pub(crate) rerun: bool,
    pub(crate) ratchet: Option<PathBuf>,
    pub(crate) fix_queue: Option<PathBuf>,
    pub(crate) clusters_tab: Option<PathBuf>,
    pub(crate) stall_secs: u64,
    pub(crate) iteration: Option<IterationMode>,
    pub(crate) top: Option<usize>,
    pub(crate) sync_mirror: Option<PathBuf>,
    pub(crate) mirror: Option<PathBuf>,
    pub(crate) ledger: Option<PathBuf>,
    pub(crate) target_layer: Option<PassLayer>,
    pub(crate) budgets: AnomalyBudgets,
    pub(crate) shrink: bool,
    pub(crate) shrink_top: usize,
    pub(crate) repro_dir: PathBuf,
    pub(crate) require_valid_rust: bool,
    pub(crate) ref_rustc: Option<PathBuf>,
    timeout_ms: Option<u64>,
}

impl Default for HarnessOptions {
    fn default() -> HarnessOptions {
        HarnessOptions {
            explicit_dag: false,
            promote_specified: false,
            shrink_specified: false,
            order: scheduler::ScheduleOrder::Curriculum,
            promote: true,
            hermetic_tests: true,
            rerun: false,
            ratchet: None,
            fix_queue: None,
            clusters_tab: None,
            stall_secs: 15,
            iteration: None,
            top: None,
            sync_mirror: None,
            mirror: None,
            ledger: None,
            target_layer: None,
            budgets: AnomalyBudgets::default(),
            shrink: true,
            shrink_top: 5,
            repro_dir: PathBuf::from(DEFAULT_REPRO_DIR),
            require_valid_rust: true,
            ref_rustc: None,
            timeout_ms: None,
        }
    }
}

impl HarnessOptions {
    pub(crate) fn from_fields(f: &Fields<'_>) -> Result<HarnessOptions, InputError> {
        let defaults = HarnessOptions::default();
        let number = |name: &str| match f.get(name) {
            None | Some(blaze_script::Value::Null) => Ok(None),
            Some(value) => value
                .as_u64()
                .map(Some)
                .ok_or_else(|| InputError(format!("{} must be an unsigned integer", f.at(name)))),
        };
        let count = |name: &str| {
            number(name)?.map(|n| bounded_top_count(n, name).map_err(InputError)).transpose()
        };
        let cluster = f.str_or_null("cluster")?;
        let iteration = match (f.str_or_null("iteration")?.as_deref(), cluster) {
            (None | Some("cluster"), Some(id)) => Some(parse_cluster_mode(id).map_err(InputError)?),
            (None, None) => None,
            (Some("frontier" | "failed-only"), None) => Some(IterationMode::Frontier),
            (Some("full-sweep"), None) => Some(IterationMode::FullSweep),
            (Some("repros-only"), None) => Some(IterationMode::ReprosOnly),
            (Some(_), None) | (Some(_), Some(_)) => {
                return Err(InputError("invalid iteration or cluster selection".to_owned()));
            }
        };
        let timeout_ms = number("timeout_ms")?;
        if timeout_ms == Some(0) {
            return Err(InputError("timeout_ms must be positive".to_owned()));
        }
        let promote = f.bool("promote", Some(defaults.promote))?;
        let shrink = f.bool("shrink", Some(defaults.shrink))?;
        Ok(HarnessOptions {
            explicit_dag: f.bool("dag", Some(false))?,
            promote_specified: f.get("promote").is_some(),
            shrink_specified: f.get("shrink").is_some(),
            order: parse_order(&f.str("order", Some(defaults.order.as_str()))?)
                .map_err(InputError)?,
            promote,
            hermetic_tests: f.bool("hermetic_tests", Some(defaults.hermetic_tests))?,
            rerun: f.bool("rerun", Some(defaults.rerun))?,
            ratchet: optional_input_path(f, "ratchet")?,
            fix_queue: optional_input_path(f, "fix_queue")?,
            clusters_tab: optional_input_path(f, "clusters_tab")?,
            stall_secs: super::parse_bounded_u64(
                f,
                "stall_secs",
                defaults.stall_secs,
                MIN_STALL_SECS,
                MAX_STALL_SECS,
            )?,
            iteration,
            top: count("top")?,
            sync_mirror: optional_input_path(f, "sync_mirror")?,
            mirror: optional_input_path(f, "mirror")?,
            ledger: optional_input_path(f, "ledger")?,
            target_layer: f
                .str_or_null("target_layer")?
                .as_deref()
                .map(parse_target_layer)
                .transpose()
                .map_err(InputError)?,
            budgets: AnomalyBudgets {
                max_ms_per_kloc: number("max_ms_per_kloc")?
                    .unwrap_or(defaults.budgets.max_ms_per_kloc),
                min_anomaly_ms: number("min_anomaly_ms")?
                    .unwrap_or(defaults.budgets.min_anomaly_ms),
                max_rss_mb_per_kloc: number("max_rss_mb_per_kloc")?
                    .unwrap_or(defaults.budgets.max_rss_mb_per_kloc),
                min_anomaly_rss_mb: number("min_anomaly_rss_mb")?
                    .unwrap_or(defaults.budgets.min_anomaly_rss_mb),
                timeout_ms: timeout_ms.unwrap_or(defaults.budgets.timeout_ms),
            },
            shrink,
            shrink_top: count("shrink_top")?.unwrap_or(defaults.shrink_top),
            repro_dir: optional_input_path(f, "repro_dir")?.unwrap_or(defaults.repro_dir),
            require_valid_rust: f.bool("require_valid_rust", Some(defaults.require_valid_rust))?,
            ref_rustc: optional_input_path(f, "ref_rustc")?,
            timeout_ms,
        })
    }

    pub(crate) fn read_flag(
        &mut self,
        flag: &str,
        i: &mut usize,
        next: &impl Fn(&mut usize, &str) -> Result<String, String>,
    ) -> Result<bool, String> {
        let mut next_val = || next(i, flag);
        let parse_u64 = |value: String| {
            value
                .parse::<u64>()
                .map_err(|e| format!("{flag} must be an unsigned integer, got {value:?}: {e}"))
        };
        let iteration = match flag {
            "--frontier" | "--failed-only" => Some(IterationMode::Frontier),
            "--cluster" => Some(parse_cluster_mode(next_val()?)?),
            "--repros-only" => Some(IterationMode::ReprosOnly),
            "--full-sweep" => Some(IterationMode::FullSweep),
            _ => None,
        };
        if let Some(mode) = iteration {
            if self.iteration.is_some() {
                return Err("select only one iteration mode".to_owned());
            }
            self.iteration = Some(mode);
            return Ok(true);
        }
        match flag {
            "--dag" => self.explicit_dag = true,
            "--order" => self.order = parse_order(&next_val()?)?,
            "--promote" | "--no-promote" => {
                self.promote = flag == "--promote";
                self.promote_specified = true;
            }
            "--hermetic-tests" | "--no-hermetic-tests" => {
                self.hermetic_tests = flag == "--hermetic-tests";
            }
            "--rerun" => self.rerun = true,
            "--ratchet" => self.ratchet = Some(input_path(next_val()?, flag)?),
            "--fix-queue" => self.fix_queue = Some(input_path(next_val()?, flag)?),
            "--clusters-tab" => self.clusters_tab = Some(input_path(next_val()?, flag)?),
            "--stall-secs" => {
                let seconds = parse_u64(next_val()?)?;
                if !(MIN_STALL_SECS..=MAX_STALL_SECS).contains(&seconds) {
                    return Err(format!(
                        "{flag} must be in {MIN_STALL_SECS}..={MAX_STALL_SECS}, got {seconds}"
                    ));
                }
                self.stall_secs = seconds;
            }
            "--top" => self.top = Some(bounded_top_count(parse_u64(next_val()?)?, flag)?),
            "--sync-mirror" => self.sync_mirror = Some(input_path(next_val()?, flag)?),
            "--mirror" => self.mirror = Some(input_path(next_val()?, flag)?),
            "--ledger" => self.ledger = Some(input_path(next_val()?, flag)?),
            "--target-layer" => self.target_layer = Some(parse_target_layer(&next_val()?)?),
            "--max-ms-per-kloc" => self.budgets.max_ms_per_kloc = parse_u64(next_val()?)?,
            "--min-anomaly-ms" => self.budgets.min_anomaly_ms = parse_u64(next_val()?)?,
            "--max-rss-mb-per-kloc" => {
                self.budgets.max_rss_mb_per_kloc = parse_u64(next_val()?)?;
            }
            "--min-anomaly-rss-mb" => {
                self.budgets.min_anomaly_rss_mb = parse_u64(next_val()?)?;
            }
            "--timeout-ms" => {
                let timeout = parse_u64(next_val()?)?;
                if timeout == 0 {
                    return Err("--timeout-ms must be positive".to_owned());
                }
                self.timeout_ms = Some(timeout);
                self.budgets.timeout_ms = timeout;
            }
            "--shrink" | "--no-shrink" => {
                self.shrink = flag == "--shrink";
                self.shrink_specified = true;
            }
            "--shrink-top" => {
                self.shrink_top = bounded_top_count(parse_u64(next_val()?)?, flag)?;
            }
            "--repro-dir" => self.repro_dir = input_path(next_val()?, flag)?,
            "--require-valid-rust" => self.require_valid_rust = true,
            "--no-require-valid-rust" => self.require_valid_rust = false,
            "--ref-rustc" => self.ref_rustc = Some(input_path(next_val()?, flag)?),
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(crate) fn mirror_dir(&self) -> Option<&Path> {
        self.mirror.as_deref().or(self.sync_mirror.as_deref())
    }

    pub(crate) fn ledger_path(&self, root: &Path) -> PathBuf {
        self.ledger.clone().unwrap_or_else(|| root.join("ledger.jsonl"))
    }

    pub(crate) fn fix_queue_path(&self, root: &Path) -> PathBuf {
        self.fix_queue.clone().unwrap_or_else(|| root.join("fix-queue.json"))
    }

    pub(crate) fn clusters_tab_path(&self, root: &Path) -> PathBuf {
        self.clusters_tab.clone().unwrap_or_else(|| root.join("clusters.tab"))
    }

    pub(crate) fn uses_dag_pipeline(&self, suite: Option<Suite>, _root: &Path) -> bool {
        // A registry ledger left in the scratch root must never change how a named suite runs.
        matches!(suite, None | Some(Suite::Crater))
            || self.explicit_dag
            || (self.promote_specified && self.promote)
            || (self.shrink_specified && self.shrink)
            || self.rerun
            || self.ratchet.is_some()
            || self.fix_queue.is_some()
            || self.clusters_tab.is_some()
            || self.iteration.is_some()
            || self.top.is_some()
            || self.ledger.is_some()
            || self.target_layer.is_some()
            || self.sync_mirror.is_some()
            || self.mirror.is_some()
    }

    pub(crate) fn effective_iteration(&self, ledger_has_entries: bool) -> IterationMode {
        if let Some(mode) = &self.iteration {
            return mode.clone();
        }
        if ledger_has_entries { IterationMode::Frontier } else { IterationMode::FullSweep }
    }

    pub(crate) fn apply_legacy_timeout(&mut self, timeout_secs: u64) {
        if self.timeout_ms.is_none() {
            self.budgets.timeout_ms = timeout_secs.saturating_mul(1000);
        }
    }
}

fn parse_order(value: &str) -> Result<scheduler::ScheduleOrder, String> {
    scheduler::ScheduleOrder::parse(value)
        .ok_or_else(|| format!("order must be curriculum, downloads, or fastest, got {value:?}"))
}

fn parse_target_layer(value: &str) -> Result<PassLayer, String> {
    PassLayer::parse(value)
        .filter(|layer| *layer != PassLayer::None)
        .ok_or_else(|| format!("target layer must be l0, l1, l2, l3, or l4, got {value:?}"))
}

fn parse_cluster_mode(id: String) -> Result<IterationMode, String> {
    if id.is_empty() || !id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')) {
        return Err(format!("invalid cluster ID {id:?}"));
    }
    Ok(IterationMode::Cluster(id))
}

fn bounded_top_count(value: u64, field: &str) -> Result<usize, String> {
    let max_u64 = u64::try_from(MAX_TOP_CRATES).unwrap_or(5_000);
    if !(1..=max_u64).contains(&value) {
        return Err(format!("{field} must be in 1..={MAX_TOP_CRATES}, got {value}"));
    }
    usize::try_from(value).map_err(|e| format!("{field}: {e}"))
}

/// Additional per-crate metrics captured during execution for ledger + anomaly analysis.
#[derive(Debug, Clone, Default)]
pub(crate) struct RunMetrics {
    pub(crate) profile: ProfileMetrics,
    pub(crate) loc: u64,
    pub(crate) diagnostics: String,
    pub(crate) stage_diagnostics: Option<String>,
    pub(crate) fuel_used: u64,
    pub(crate) fuel_exhausted: bool,
    pub(crate) stage: Option<ledger::PromotionStage>,
    pub(crate) completed: Option<PassLayer>,
    pub(crate) outcome: Option<ledger::PromotionOutcome>,
    pub(crate) failure: Option<FailKind>,
}

impl RunMetrics {
    fn diagnostic_context(&self) -> &str {
        self.stage_diagnostics.as_deref().unwrap_or(&self.diagnostics)
    }
}

pub(crate) fn read_profile(project: &Path) -> ProfileMetrics {
    try_read_profile(project).unwrap_or_else(|error| super::fail(SCRIPT, &error))
}

pub(super) fn try_read_profile(project: &Path) -> Result<ProfileMetrics, String> {
    let optional = |path: PathBuf| match std::fs::read_to_string(&path) {
        Ok(text) => Ok(text),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(String::new()),
        Err(e) => Err(format!("read {}: {e}", path.display())),
    };
    let profile = optional(project.join(blaze_paths::checkout::PROFILE))?;
    let start = optional(project.join(blaze_paths::checkout::START))?;
    Ok(ledger::parse_profile_metrics(&format!("{profile}\n{start}")))
}

pub(crate) fn effective_target_layer(args: &Args) -> PassLayer {
    if args.suite == Some(Suite::RustcSuites) {
        return PassLayer::L2CheckTypeckBorrow;
    }
    let requested = args.harness.target_layer.unwrap_or_else(|| {
        if args.harness.promote && matches!(args.suite, None | Some(Suite::Crater)) {
            PassLayer::L4TestParity
        } else {
            PassLayer::target_for_kind(args.kind)
        }
    });
    // A synthetic dependency probe has no upstream unit tests.
    if args.mode == Mode::Wrapper && matches!(args.suite, None | Some(Suite::Crater)) {
        requested.min(PassLayer::L3Codegen)
    } else {
        requested
    }
}

pub(crate) fn blaze_subcommand(args: &Args) -> &'static str {
    effective_target_layer(args).subcommand()
}

fn append_verify_selection(cmd: &mut String, args: &Args) {
    cmd.push_str(" --source ");
    cmd.push_str(&shell_arg(args.source.as_str()));
    if let Some(suite) = args.suite {
        cmd.push_str(" --suite ");
        cmd.push_str(&shell_arg(suite.as_str()));
    }
    for (flag, path) in [
        (" --list ", args.list.as_deref()),
        (
            " --local-cache ",
            (!args.local_cache.as_os_str().is_empty()).then_some(args.local_cache.as_path()),
        ),
        (" --mirror ", args.harness.mirror_dir()),
        (
            " --flagship-manifest ",
            (args.flagship_manifest != Path::new(super::DEFAULT_FLAGSHIP_MANIFEST))
                .then_some(args.flagship_manifest.as_path()),
        ),
        (
            " --harness ",
            (args.harness_path != Path::new(super::DEFAULT_HARNESS_PATH))
                .then_some(args.harness_path.as_path()),
        ),
    ] {
        if let Some(path) = path {
            cmd.push_str(flag);
            cmd.push_str(&shell_arg(&path.to_string_lossy()));
        }
    }
    if args.offline {
        cmd.push_str(" --offline");
    }
}

#[cfg(test)]
#[test]
fn verify_selection_quotes_custom_inputs() {
    let args = Args {
        source: super::Source::List,
        suite: Some(Suite::Flagship),
        list: Some(PathBuf::from("my list")),
        local_cache: PathBuf::from("my cache"),
        harness: HarnessOptions {
            mirror: Some(PathBuf::from("my mirror")),
            ..HarnessOptions::default()
        },
        offline: true,
        flagship_manifest: PathBuf::from("pins'file"),
        harness_path: PathBuf::from("$harness"),
        ..Args::default()
    };
    let mut cmd = String::new();
    append_verify_selection(&mut cmd, &args);
    assert_eq!(
        cmd,
        r" --source list --suite flagship --list 'my list' --local-cache 'my cache' --mirror 'my mirror' --flagship-manifest 'pins'\''file' --harness '$harness' --offline",
    );
}

/// A pass also depends on how the sources were prepared and which limits applied.
pub(super) fn execution_profile(args: &Args) -> String {
    let harness = &args.harness;
    let budgets = harness.budgets;
    format!(
        "v2 suite={} mode={} hermetic_tests={} promote={} target_layer={} offline={} \
         shared_store={} blaze_workers={} \
         fuel={} stall={} timeout={} ms_per_kloc={} min_ms={} rss_per_kloc={} min_rss={}",
        args.suite.map_or("none", Suite::as_str),
        args.mode.as_str(),
        harness.hermetic_tests,
        harness.promote,
        effective_target_layer(args).as_str(),
        args.offline,
        args.shared_store,
        args.blaze_workers,
        args.fuel_limit,
        harness.stall_secs,
        budgets.timeout_ms,
        budgets.max_ms_per_kloc,
        budgets.min_anomaly_ms,
        budgets.max_rss_mb_per_kloc,
        budgets.min_anomaly_rss_mb,
    )
}

#[cfg(test)]
#[test]
fn store_and_worker_changes_invalidate_passes() {
    let mut args = Args::default();
    let original = execution_profile(&args);
    args.shared_store = !args.shared_store;
    assert_ne!(execution_profile(&args), original);
    args.shared_store = !args.shared_store;
    args.blaze_workers += 1;
    assert_ne!(execution_profile(&args), original);
}

/// Converts a raw [`CrateResult`] + [`RunMetrics`] into a classified [`LedgerEntry`], turning
/// linear-envelope perf/fuel/RSS violations into first-class failures.
pub(crate) fn build_ledger_entry(
    result: &CrateResult,
    metrics: &RunMetrics,
    args: &Args,
    build_id: &str,
) -> LedgerEntry {
    let diagnostics = metrics.diagnostic_context();
    let elapsed_ms = if result.status == Status::Ok {
        result.wall_ms
    } else {
        result.warm_ms.unwrap_or(result.wall_ms)
    };
    let (fuel_used, fuel_exhausted) = if metrics.stage_diagnostics.is_some() {
        (metrics.fuel_used, metrics.fuel_exhausted)
    } else {
        ledger::parse_fuel_metrics(diagnostics, result.exit_code)
    };
    let peak_rss_kb = metrics.profile.peak_rss_kb.max(result.rss_bytes / 1024);
    let slowest_phase = metrics.profile.slowest_phase.as_deref().unwrap_or("unknown");
    let normalized = normalize_error_text(&result.first_error);
    let classify_raw = || match result.status {
        Status::Ok => FailKind::None,
        Status::SkippedPlatform => FailKind::SkippedPlatform,
        Status::FetchErr => FailKind::FetchError { reason: result.first_error.clone() },
        Status::CrashSignal => FailKind::IcePanic {
            panic_site: normalized
                .split_once("panicked at ")
                .map_or("", |(_, site)| site)
                .to_owned(),
            message_template: normalized.clone(),
        },
        Status::CompileErr if result.signature.starts_with("ScopeRefusal:") => {
            FailKind::ScopeRefusal { refusal_tag: result.signature.clone() }
        }
        Status::CompileErr => FailKind::CompileError {
            code: normalized
                .split_once("error[")
                .and_then(|(_, rest)| rest.split_once(']'))
                .map(|(code, _)| code.to_owned()),
            message_template: normalized.clone(),
        },
        Status::Timeout => FailKind::Timeout {
            slowest_phase: slowest_phase.to_owned(),
            elapsed_ms,
        },
    };
    let mut fail_kind = if let Some(failure) = result.fail_kind.as_ref().or(metrics.failure.as_ref()) {
        failure.clone()
    } else if matches!(result.status, Status::Ok | Status::Timeout)
        || (fuel_exhausted && result.status != Status::FetchErr)
    {
        ledger::evaluate_envelope(
            metrics.loc,
            elapsed_ms,
            peak_rss_kb,
            fuel_exhausted,
            result.status == Status::Timeout,
            slowest_phase,
            args.harness.budgets,
        )
        .unwrap_or_else(classify_raw)
    } else {
        classify_raw()
    };

    let target_layer = effective_target_layer(args);
    let kind = match metrics.stage {
        Some(ledger::PromotionStage::L1Check) => super::Kind::Check,
        Some(ledger::PromotionStage::L2Build) => super::Kind::Build,
        Some(ledger::PromotionStage::L3Test) => super::Kind::Test,
        None => super::Kind::from_target(target_layer),
    };
    let compiler_layer = ledger::classify_compiler_layer(
        metrics.stage,
        kind,
        result.status,
        &fail_kind,
        diagnostics,
        &result.first_error,
    );
    if result.fail_kind.is_none()
        && compiler_layer == ledger::CompilerLayer::L6TestFail
        && matches!(fail_kind, FailKind::CompileError { .. } | FailKind::IcePanic { .. })
        && kind == super::Kind::Test
        && ledger::has_test_failure_evidence(diagnostics, &result.first_error)
    {
        fail_kind = FailKind::TestFail { message_template: normalized };
    }
    let first_fail_layer = (fail_kind.is_direct_failure() && result.status != Status::Ok).then(|| {
        // Preserve the exact failed command even if a test-only source file failed in
        // the parser. The compiler layer separately records the diagnostic's location.
        if metrics.completed.is_some() {
            match metrics.stage {
                Some(ledger::PromotionStage::L3Test) => return PassLayer::L4TestParity,
                Some(ledger::PromotionStage::L2Build) => return PassLayer::L3Codegen,
                Some(ledger::PromotionStage::L1Check) | None => {}
            }
        }
        let inferred = ledger::infer_fail_layer(
            kind,
            result.status,
            &fail_kind,
            diagnostics,
            &result.first_error,
        );
        if metrics.stage == Some(ledger::PromotionStage::L1Check) {
            inferred.min(PassLayer::L2CheckTypeckBorrow)
        } else {
            inferred.min(target_layer)
        }
    });
    let pass_layer = if result.status == Status::Ok {
        metrics.completed.unwrap_or(target_layer)
    } else if kind == super::Kind::Test && metrics.completed.is_none() {
        if matches!(fail_kind, FailKind::TestFail { .. }) {
            PassLayer::L3Codegen
        } else {
            PassLayer::None
        }
    } else {
        metrics
            .completed
            .unwrap_or_else(|| first_fail_layer.map_or(PassLayer::None, PassLayer::prior_layer))
    };
    let signature = if fail_kind.is_anomaly() {
        format!("{}:{}", fail_kind.tag(), fail_kind.slowest_phase().unwrap_or("unknown"))
    } else {
        result.signature.clone()
    };
    let cluster_id = fail_kind.is_direct_failure().then(|| {
        scheduler::root_cluster_id(compiler_layer, &fail_kind, &signature, diagnostics, None)
    });

    LedgerEntry {
        crate_name: result.name.clone(),
        crate_version: result.version.clone(),
        pass_layer,
        first_fail_layer,
        fail_kind,
        cluster_id,
        blocked_by: None,
        repro_path: None,
        compiler_build_id: build_id.to_owned(),
        blaze_binary_digest: String::new(),
        source_rev: result.checkpoint.as_ref().map(|c| c.rev.clone()).filter(|rev| !rev.is_empty()),
        execution_profile: result.checkpoint.as_ref()
            .map_or_else(|| execution_profile(args), |c| c.execution_profile.clone()),
        compiler_layer,
        suspected_compiler_crate: ledger::suspected_compiler_crate(
            compiler_layer,
            diagnostics,
            &result.first_error,
        ),
        promotion_outcome: metrics.outcome,
        root_failing_crate: None,
        check_passed: pass_layer >= PassLayer::L2CheckTypeckBorrow,
        build_passed: pass_layer >= PassLayer::L3Codegen,
        test_passed: pass_layer >= PassLayer::L4TestParity,
        loc: metrics.loc,
        elapsed_ms,
        peak_rss_kb,
        fuel_used,
        fuel_exhausted: fuel_exhausted
            || matches!(result.fail_kind, Some(FailKind::PerfAnomaly { fuel_exhausted: true, .. })),
        slowest_phase: metrics.profile.slowest_phase.clone(),
        first_error: result.first_error.clone(),
        signature,
    }
}

#[cfg(test)]
#[test]
fn explicit_target_classifies_unmarked_failures_without_promotion() {
    let mut args = Args::default();
    args.harness.promote = false;
    let result = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: "explicit-target".to_owned(),
        version: "1.0.0".to_owned(),
        status: Status::CompileErr,
        exit_code: 1,
        wall_ms: 1,
        warm_ms: None,
        rss_bytes: 0,
        first_error: "command failed".to_owned(),
        signature: "command failed".to_owned(),
    };
    for (layer, stage, compiler) in [
        (PassLayer::L3Codegen, ledger::PromotionStage::L2Build, ledger::CompilerLayer::L3LirOpt),
        (PassLayer::L4TestParity, ledger::PromotionStage::L3Test, ledger::CompilerLayer::L6TestFail),
    ] {
        args.harness.target_layer = Some(layer);
        for stage in [None, Some(stage)] {
            let metrics = RunMetrics { stage, ..RunMetrics::default() };
            let entry = build_ledger_entry(&result, &metrics, &args, "fixture");
            assert_eq!(entry.compiler_layer, compiler);
            assert_eq!(entry.first_fail_layer, Some(layer));
            let exhausted = RunMetrics { diagnostics: "fuel exhausted".to_owned(), ..metrics };
            let entry = build_ledger_entry(&result, &exhausted, &args, "fixture");
            assert!(matches!(entry.fail_kind, FailKind::PerfAnomaly { fuel_exhausted: true, .. }));
        }
    }
}

#[cfg(test)]
#[test]
fn successful_promotion_keeps_stage_proofs_when_over_rss_budget() {
    let mut args = Args::default();
    args.harness.budgets.max_rss_mb_per_kloc = 1;
    args.harness.budgets.min_anomaly_rss_mb = 1;
    let result = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: "high-rss".to_owned(),
        version: "1.0.0".to_owned(),
        status: Status::Ok,
        exit_code: 0,
        wall_ms: 51,
        warm_ms: None,
        rss_bytes: 2 * 1024 * 1024,
        first_error: String::new(),
        signature: String::new(),
    };
    let metrics = RunMetrics {
        loc: 1000,
        stage: Some(ledger::PromotionStage::L3Test),
        completed: Some(PassLayer::L4TestParity),
        outcome: Some(ledger::PromotionOutcome::PassedAll),
        ..RunMetrics::default()
    };
    let entry = build_ledger_entry(&result, &metrics, &args, "fixture");
    assert!(matches!(entry.fail_kind, FailKind::RssAnomaly { .. }));
    assert!(entry.cluster_id.is_some() && entry.first_fail_layer.is_none());
    assert!(entry.check_passed && entry.build_passed && entry.test_passed);
    assert!(entry.dep_build_ok(PassLayer::L4TestParity));
}

impl<'a> perses::ReproReplay<'a> {
    /// Only the leading comments are metadata. In particular, the minimized
    /// source body must never supply an arbitrary subcommand or manifest text.
    fn parse(text: &'a str) -> Result<Self, String> {
        let (mut stage, mut edition, mut target) = (None, None, None);
        for line in text.lines() {
            let line = line.trim();
            let Some(comment) = line.strip_prefix("//").or_else(|| line.strip_prefix("# ")) else {
                break;
            };
            let Some((name, value)) = comment.trim().split_once(':') else { continue };
            let value = value.trim();
            match name {
                "stage" if stage.is_some() => continue,
                "edition" if edition.is_some() => continue,
                "target" if target.is_some() => continue,
                "stage" if matches!(value, "check" | "build" | "test") => stage = Some(value),
                "edition" if matches!(value, "2015" | "2018" | "2021" | "2024" | "blaze-2026.11") => {
                    edition = Some(value);
                }
                "target" if matches!(value, "lib" | "bin") => target = Some(value),
                "stage" | "edition" | "target" => {
                    return Err(format!("invalid repro {name}: {value:?}"));
                }
                _ => {}
            }
            if stage.is_some() && edition.is_some() && target.is_some() {
                break;
            }
        }
        Ok(Self {
            stage: stage.unwrap_or("check"),
            edition: edition.unwrap_or("2021"),
            target: target.unwrap_or("lib"),
        })
    }
}

#[cfg(test)]
#[test]
fn replay_headers_round_trip_and_restrict_replay_inputs() -> Result<(), String> {
    let replay = perses::ReproReplay { stage: "test", edition: "2018", target: "bin" };
    for prefix in ["//", "#"] {
        let text = format!("{prefix} minimized repro\n{}\n// stage: check\n", replay.header(prefix));
        assert_eq!(perses::ReproReplay::parse(&text)?, replay);
        let legacy = format!("{}\n{prefix} stage: invalid", replay.header(prefix).trim_end());
        assert_eq!(perses::ReproReplay::parse(&legacy)?, replay);
    }
    assert_eq!(
        perses::ReproReplay::parse("# stage: test\n# stage: build\n \n# target: bin")?,
        perses::ReproReplay { stage: "test", edition: "2021", target: "lib" },
    );
    assert_eq!(
        perses::ReproReplay::parse("fn main() {}\n// stage: build")?,
        perses::ReproReplay { stage: "check", edition: "2021", target: "lib" },
    );
    assert!(perses::ReproReplay::parse("// stage: --version").is_err());
    assert!(perses::ReproReplay::parse("# edition: 2024\"").is_err());
    assert!(perses::ReproReplay::parse("// target: ../lib").is_err());
    Ok(())
}

fn read_repro_source(path: &Path) -> Result<(String, bool), String> {
    let repro = std::fs::symlink_metadata(path)
        .map_err(|e| format!("stat repro {}: {e}", path.display()))?;
    let header_path = if repro.is_dir() {
        let manifest = path.join("Cargo.toml");
        let meta = std::fs::symlink_metadata(&manifest)
            .map_err(|e| format!("stat {}: {e}", manifest.display()))?;
        if !meta.is_file() {
            return Err(format!("expected a regular repro manifest at {}", manifest.display()));
        }
        manifest
    } else if repro.is_file() {
        path.to_owned()
    } else {
        return Err(format!("expected a regular repro file or directory at {}", path.display()));
    };
    let source = std::fs::read_to_string(&header_path)
        .map_err(|e| format!("read {}: {e}", header_path.display()))?;
    Ok((source, repro.is_file()))
}

/// Runs minimized repros at their recorded stage
/// (`--repros-only`, or pre-flight check during `--cluster <id>`).
pub(crate) fn run_repro_files(
    repro_files: &[PathBuf],
    args: &Args,
    env: &[(&str, OsString)],
    logs: &Path,
) -> Result<usize, String> {
    let mut rows = Vec::with_capacity(repro_files.len().min(MAX_TOP_CRATES));
    let mut report = String::from(
        "# Corpus Repros\n\n| File | Outcome | Milliseconds | Error |\n|---|---|---:|---|\n",
    );
    let mut passed = 0usize;
    for (slot, path) in repro_files.iter().enumerate() {
        // Ledger paths can be stale or edited. Only run direct children of the configured root.
        let root = args.harness.repro_dir.canonicalize().map_err(|e| {
            format!("resolve repro directory {}: {e}", args.harness.repro_dir.display())
        })?;
        let abs =
            path.canonicalize().map_err(|e| format!("resolve repro {}: {e}", path.display()))?;
        if abs.parent() != Some(root.as_path()) {
            return Err(format!("repro {} is outside {}", path.display(), root.display()));
        }
        let (source, standalone) = read_repro_source(&abs)?;
        let replay = perses::ReproReplay::parse(&source)
            .map_err(|e| format!("read replay header {}: {e}", abs.display()))?;
        let mut temp_holder = None;
        let run_dir = if standalone {
            let work = TempDir::new("blaze-corpus-repro-")
                .map_err(|e| format!("create repro temp dir: {e}"))?;
            let src_dir = work.path().join("src");
            std::fs::create_dir_all(&src_dir)
                .map_err(|e| format!("create {}: {e}", src_dir.display()))?;
            std::fs::write(
                work.path().join("Cargo.toml"),
                format!(
                    "[package]\nname = \"blaze_repro\"\nversion = \"0.0.0\"\nedition = \"{}\"\n",
                    replay.edition
                ),
            )
            .map_err(|e| format!("write repro Cargo.toml: {e}"))?;
            let entry = if replay.target == "bin" { "main.rs" } else { "lib.rs" };
            std::fs::write(src_dir.join(entry), &source)
                .map_err(|e| format!("write repro src/{entry}: {e}"))?;
            let dir = work.path().to_path_buf();
            temp_holder = Some(work);
            dir
        } else {
            abs
        };
        let argv = if replay.stage == "test" {
            super::promotion::build_hermetic_test_args(
                &args.blaze,
                args.blaze_workers,
                args.offline,
                replay.target == "lib",
                args.harness.hermetic_tests,
            )
        } else {
            let mut argv = vec![
                args.blaze.clone(),
                replay.stage.to_owned(),
                "--workers".to_owned(),
                args.blaze_workers.to_string(),
            ];
            if args.offline {
                argv.push("--offline".to_owned());
            }
            argv
        };
        let (ended, diagnostics) = run_crate_watched(
            &argv,
            &run_dir,
            env,
            &logs.join(format!("repro-{slot}")),
            args.harness.budgets.timeout_ms,
            args.harness.stall_secs,
        );
        drop(temp_holder);
        let ended = ended.map_err(|e| format!("{SCRIPT}: {}: {e}", path.display()))?;
        let (status, elapsed_ms, first_error) = match ended {
            WatchedEnded::Exited(m) => {
                let error = extract_first_error(&diagnostics);
                let (status, _) = classify_status(super::Ended::Exited(m), &diagnostics, &error);
                (status, m.wall_ns / 1_000_000, error)
            }
            WatchedEnded::Stalled { stall_ms, wall_ms, last_phase, .. } => {
                (Status::Timeout, wall_ms, format!("stalled for {stall_ms} ms in {last_phase}"))
            }
            WatchedEnded::CeilingTimedOut { wall_ms, last_phase, .. } => {
                (Status::Timeout, wall_ms, format!("watchdog ceiling in {last_phase}"))
            }
        };
        if status == Status::Ok {
            passed = passed.saturating_add(1);
        }
        push_line(
            &mut report,
            format_args!(
                "| {} | {} | {} | {} |",
                escape_md_cell(&path.display().to_string()),
                status.as_str(),
                elapsed_ms,
                escape_md_cell(&first_error),
            ),
        );
        rows.push(json::object([
            ("path", json::text(&path.display().to_string())),
            ("outcome", json::text(status.as_str())),
            ("elapsed_ms", json::of(&elapsed_ms)),
            ("first_error", json::text(&first_error)),
        ]));
    }
    if matches!(args.harness.iteration, Some(IterationMode::ReprosOnly)) {
        if let Some(path) = &args.report {
            write_report(path, &report);
        }
        if let Some(path) = &args.json_report {
            write_report(
                path,
                &json::to_string_pretty(&json::object([("repros", json::list(rows))])),
            );
        }
    }
    write_stdout(&report);
    Ok(passed)
}

fn require_unpoisoned<T>(name: &str, result: std::sync::LockResult<T>) -> T {
    result.unwrap_or_else(|e| super::fail(SCRIPT, &format!("poisoned DAG {name}: {e}")))
}

/// Executes a corpus iteration using the 5-layer persistent ledger, leaf-first topological DAG
/// scheduler (`blocked_by` short-circuiting), linear-envelope anomaly detection, True Blast-Radius
/// cluster ranking, and optional automated `ZIR`-aware Perses shrinking.
#[expect(
    clippy::too_many_arguments,
    reason = "top-level orchestration seam handing explicit directories, environment, and index cache to worker threads"
)]
pub(crate) fn run_dag_iteration(
    specs: &[CrateSpec],
    args: &Args,
    blaze_version: &str,
    root: &Path,
    work_root: &Path,
    logs_dir: &Path,
    repos_dir: &Path,
    child_env: &[(&str, OsString)],
    sparse_index: &SparseIndexCache,
    state: &Mutex<super::RunnerState>,
    halted: &AtomicBool,
    run_started: Instant,
) {
    let ledger_path = args.harness.ledger_path(root);
    let ledger = match CorpusLedger::load_jsonl(&ledger_path) {
        Ok(l) => l,
        Err(e) => super::fail(SCRIPT, &e),
    };
    let target_layer = effective_target_layer(args);
    let profiles: BTreeMap<_, _> = specs.iter()
        .map(|spec| (spec.id(), super::Checkpoint::profile(spec, args)))
        .collect();
    let digest =
        rerun::compute_blaze_binary_digest(&args.blaze).unwrap_or_else(|e| super::fail(SCRIPT, &e));
    // Older flat checkpoints have no digest. Use them for comparison, never
    // as proof that a crate passed on the current compiler.
    let mut history = BTreeMap::new();
    if args.checkpoint.is_some() || args.harness.rerun || args.harness.ratchet.is_some() {
        let checkpoint = args.checkpoint_path(root);
        if checkpoint != ledger_path {
            let rows: Vec<_> = super::load_checkpoint(&checkpoint)
                .unwrap_or_else(|e| super::fail(SCRIPT, &e))
                .into_values()
                .collect();
            history = ratchet::flat_entries(&rows, super::Kind::Check);
        }
    }
    history.extend(ledger.entries().clone());
    let explicit_baseline = args
        .baseline
        .as_deref()
        .map(ratchet::load_baseline)
        .transpose()
        .unwrap_or_else(|e| super::fail(SCRIPT, &e));
    let comparison_baseline = explicit_baseline.as_ref().unwrap_or(&history);
    let iteration_mode = if args.harness.iteration.is_none()
        && !args.harness.rerun
        && (args.harness.ratchet.is_some() || args.baseline.is_some() || !args.only.is_empty())
    {
        IterationMode::FullSweep
    } else {
        args.harness.effective_iteration(!ledger.is_empty())
    };

    let mut saved_sizes = BTreeMap::new();
    let rerun_all = args.harness.rerun && !matches!(&iteration_mode, IterationMode::Cluster(_));
    if args.harness.rerun {
        saved_sizes =
            rerun::repro_sizes(&args.harness.repro_dir).unwrap_or_else(|e| super::fail(SCRIPT, &e));
    }
    let spec_map: BTreeMap<String, &CrateSpec> =
        specs.iter().map(|s| (crate_id(&s.name, &s.version), s)).collect();
    let crate_ids: Vec<String> = specs.iter().map(|s| crate_id(&s.name, &s.version)).collect();

    // Run saved repros before even consulting the sparse index. A cold graph can
    // require one network request per crate.
    let smart = rerun_all.then(|| {
        rerun::plan_smart_rerun(
            &crate_ids, ledger.entries(), &digest, &profiles, target_layer, &saved_sizes,
        )
    });
    if let Some(inner) = &smart
        && !inner.repro_files.is_empty()
    {
        run_repro_files(&inner.repro_files, args, child_env, logs_dir)
            .unwrap_or_else(|e| super::fail(SCRIPT, &e));
    }
    let dep_graph = if smart.as_ref().is_some_and(|s| s.to_run.is_empty())
        && iteration_mode != IterationMode::FullSweep
    {
        DepGraph::new()
    } else {
        DepGraph::from_sparse_index(specs, sparse_index)
    };
    let mut plan = ledger.plan_iteration(
        &crate_ids,
        &iteration_mode,
        &digest,
        &profiles,
        target_layer,
        &dep_graph,
        Some(args.harness.repro_dir.as_path()),
    );

    // Cluster prerequisites can satisfy DAG edges but are outside this run. Keep
    // selected passers skipped by smart rerun in the report.
    let mut prior_passed = BTreeSet::new();
    if matches!(&iteration_mode, IterationMode::Cluster(_)) {
        prior_passed.extend(plan.skipped_passing.drain(..));
    }
    let mut priority = Vec::new();
    if args.harness.rerun {
        let smart = smart.unwrap_or_else(|| {
            rerun::plan_smart_rerun(
                &plan.to_run,
                ledger.entries(),
                &digest,
                &profiles,
                target_layer,
                &saved_sizes,
            )
        });
        priority = smart.priority_inner_loop_crates;
        plan.repro_files.sort_by_key(|path| saved_sizes.get(path).copied().unwrap_or(u64::MAX));
        if iteration_mode != IterationMode::FullSweep {
            plan.to_run = smart.to_run;
            if rerun_all {
                plan.skipped_passing.clear();
            }
            plan.skipped_passing.extend(smart.skipped_passing);
        }
    }
    if !plan.repro_files.is_empty() {
        write_stderr(&format!(
            "{SCRIPT}: running {} saved repro(s) first...\n",
            plan.repro_files.len()
        ));
        if let Err(e) = run_repro_files(&plan.repro_files, args, child_env, logs_dir) {
            write_stderr(&format!("{SCRIPT}: warning: repro run failed: {e}\n"));
        }
    }

    write_stderr(&format!(
        "{SCRIPT}: {blaze_version} · mode={iteration_mode:?} · target={} · {} total ({} to_run, {} skipped_passing, {} out_of_cluster) · jobs={}×workers={} · ledger={}\n",
        target_layer.as_str(),
        specs.len(),
        plan.to_run.len(),
        plan.skipped_passing.len(),
        plan.skipped_out_of_cluster.len(),
        args.jobs,
        args.blaze_workers,
        ledger_path.display()
    ));

    prior_passed.extend(plan.skipped_passing.iter().cloned());
    let hints = crate_ids
        .iter()
        .zip(specs)
        .enumerate()
        .map(|(download_rank, (id, spec))| {
            let prior = history.get(id);
            (
                id.clone(),
                CrateScheduleMeta {
                    loc: spec.schedule_loc(prior.map_or(0, |row| row.loc)),
                    prior_elapsed_ms: prior.map(|row| row.elapsed_ms).filter(|ms| *ms > 0),
                    download_rank,
                    weight: dep_graph.node(id).map_or(1, |node| node.weight),
                },
            )
        })
        .collect();
    let mut scheduled = TopoScheduler::<ShippedSchedulerPolicy>::new_with_order(
        dep_graph,
        &plan.to_run,
        &prior_passed,
        args.harness.order,
        hints,
    );
    scheduled.prioritize(&priority);
    let scheduler = Mutex::new(scheduled);
    let ledger_lock = Mutex::new(ledger);
    let progress_buf: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let slot_counter = AtomicUsize::new(0);
    let done_counter = AtomicUsize::new(plan.skipped_passing.len());
    let total_target = plan.to_run.len().saturating_add(plan.skipped_passing.len());

    let worker_count = args.jobs.clamp(1, plan.to_run.len().max(1));
    if !plan.to_run.is_empty() {
        std::thread::scope(|scope| {
            let mut workers = Vec::with_capacity(worker_count);
            for worker_id in 0..worker_count {
                let scheduler_ref = &scheduler;
                let ledger_ref = &ledger_lock;
                let spec_map_ref = &spec_map;
                let progress_buf_ref = &progress_buf;
                let slot_counter_ref = &slot_counter;
                let done_counter_ref = &done_counter;
                let ledger_path_ref = &ledger_path;
                let digest_ref = &digest;

                let handle = std::thread::Builder::new()
                    .name(format!("corpus-dag-w{worker_id}"))
                    .spawn_scoped(scope, move || {
                        loop {
                            if halted.load(Ordering::Relaxed) {
                                break;
                            }
                            let claimed = {
                                let mut sched = require_unpoisoned("scheduler", scheduler_ref.lock());
                                if let Some(id) = sched.next_ready() {
                                    Ok(Some(id))
                                } else if sched.is_done() {
                                    Ok(None)
                                } else {
                                    Err(sched.has_in_flight())
                                }
                            };
                            let crate_key = match claimed {
                                Ok(Some(id)) => id,
                                Ok(None) => break,
                                Err(true) => {
                                    #[expect(
                                        clippy::disallowed_methods,
                                        reason = "DAG worker waits briefly for upstream leaf crate to finish before claiming next frontier"
                                    )]
                                    std::thread::sleep(Duration::from_millis(15));
                                    continue;
                                }
                                Err(false) => break,
                            };

                            let Some(&spec) = spec_map_ref.get(&crate_key) else {
                                super::fail(SCRIPT, &format!("scheduled unknown crate {crate_key}"));
                            };
                            let slot = slot_counter_ref.fetch_add(1, Ordering::Relaxed);
                            let (mut res, metrics) = run_one_crate(
                                spec,
                                args,
                                work_root,
                                logs_dir,
                                child_env,
                                sparse_index,
                                slot,
                                repos_dir,
                                true,
                            );
                            res.checkpoint = Some(super::Checkpoint::new(spec, args, digest_ref));
                            let mut entry = build_ledger_entry(&res, &metrics, args, blaze_version);
                            res.stages = Some(entry.stages());
                            res.fail_kind = Some(entry.fail_kind.clone());
                            entry.blaze_binary_digest.clone_from(digest_ref);

                            let newly_blocked = {
                                let mut sched = require_unpoisoned("scheduler", scheduler_ref.lock());
                                if !entry.fail_kind.is_failure() {
                                    sched.mark_passed(&crate_key);
                                    Vec::new()
                                } else {
                                    let diagnostics = metrics.diagnostic_context();
                                    // Resolve links against the complete sweep, never a timing-dependent prefix.
                                    if matches!(entry.fail_kind, FailKind::CompileError { .. }
                                        | FailKind::IcePanic { .. } | FailKind::ScopeRefusal { .. })
                                        && let CascadeAttribution::CascadeVictim { root_dep, .. } =
                                        scheduler::attribute_failure_root_dep(
                                            &crate_key, diagnostics, &entry.first_error,
                                            sched.graph(), &BTreeMap::new(),
                                        )
                                    {
                                        if let Some(cid) = entry.cluster_id.as_deref() {
                                            sched.record_self_cluster(&crate_key, cid);
                                        }
                                        entry.cluster_id = Some(scheduler::root_cluster_id(
                                            entry.compiler_layer, &entry.fail_kind, &entry.signature,
                                            diagnostics, Some(&root_dep),
                                        ));
                                        entry.blocked_by = Some(root_dep.clone());
                                        entry.root_failing_crate = Some(root_dep);
                                    }
                                    // Preparation failures block dependents but have no compiler cluster.
                                    let cluster = if matches!(entry.fail_kind, FailKind::FetchError { .. }) {
                                        crate_key.clone()
                                    } else {
                                        entry.cluster_id.clone().unwrap_or_else(|| {
                                            super::fail(SCRIPT, &format!("missing failure cluster for {crate_key}"))
                                        })
                                    };
                                    let fail_layer = match metrics.stage {
                                        Some(ledger::PromotionStage::L3Test) => PassLayer::L4TestParity,
                                        Some(ledger::PromotionStage::L2Build) => PassLayer::L3Codegen,
                                        Some(ledger::PromotionStage::L1Check) => {
                                            entry.first_fail_layer.unwrap_or(entry.pass_layer)
                                        }
                                        None => target_layer,
                                    };
                                    let failure = DirectFailure {
                                        blocked_dependents: !entry.dep_build_ok(target_layer),
                                        compiler_layer: entry.compiler_layer,
                                        suspected_compiler_crate: entry.suspected_compiler_crate.clone(),
                                        root_failing_crate: entry.root_failing_crate.clone(),
                                        loc: entry.loc,
                                        crate_id: crate_key.clone(),
                                        fail_layer,
                                        fail_kind: entry.fail_kind.clone(),
                                        cluster_id: cluster,
                                        signature: entry.signature.clone(),
                                        elapsed_ms: entry.elapsed_ms,
                                    };
                                    if !failure.blocked_dependents {
                                        sched.mark_failed_nonblocking(failure);
                                        Vec::new()
                                    } else {
                                        sched.mark_failed(failure)
                                    }
                                }
                            };

                            {
                                let mut guard = require_unpoisoned("ledger", ledger_ref.lock());
                                if let Some(path) = args.checkpoint.as_deref()
                                    && path != ledger_path_ref.as_path()
                                {
                                    super::append_checkpoint(path, &res)
                                        .unwrap_or_else(|e| super::fail(SCRIPT, &e));
                                }
                                if let Err(e) = CorpusLedger::append_jsonl(ledger_path_ref, &entry)
                                {
                                    let mut pbuf =
                                        require_unpoisoned("progress buffer", progress_buf_ref.lock());
                                    pbuf.push(format!("{SCRIPT}: warning: {e}\n"));
                                }
                                guard.upsert(entry.clone());
                                for blk in &newly_blocked {
                                    let (bname, bver) = blk
                                        .crate_id
                                        .rsplit_once('@')
                                        .unwrap_or((blk.crate_id.as_str(), ""));
                                    let blocked_entry = LedgerEntry {
                                        blaze_binary_digest: digest_ref.clone(),
                                        source_rev: None,
                                        execution_profile: String::new(),
                                        compiler_layer: entry.compiler_layer,
                                        suspected_compiler_crate: entry.suspected_compiler_crate.clone(),
                                        promotion_outcome: None,
                                        root_failing_crate: Some(blk.blocked_by.clone()),
                                        check_passed: false,
                                        build_passed: false,
                                        test_passed: false,
                                        crate_name: bname.to_owned(),
                                        crate_version: bver.to_owned(),
                                        pass_layer: PassLayer::None,
                                        first_fail_layer: entry.cluster_id.as_ref().map(|_| blk.root_fail_layer),
                                        fail_kind: FailKind::BlockedBy {
                                            root_crate: blk.blocked_by.clone(),
                                        },
                                        cluster_id: entry.cluster_id.clone(),
                                        blocked_by: Some(blk.blocked_by.clone()),
                                        repro_path: None,
                                        compiler_build_id: blaze_version.to_owned(),
                                        loc: 0,
                                        elapsed_ms: 0,
                                        peak_rss_kb: 0,
                                        fuel_used: 0,
                                        fuel_exhausted: false,
                                        slowest_phase: None,
                                        first_error: format!("blocked_by {}", blk.blocked_by),
                                        signature: format!("blocked_by: {}", blk.blocked_by),
                                    };
                                    if let Err(e) = CorpusLedger::append_jsonl(ledger_path_ref, &blocked_entry) {
                                        let mut pbuf =
                                            require_unpoisoned("progress buffer", progress_buf_ref.lock());
                                        pbuf.push(format!("{SCRIPT}: warning: {e}\n"));
                                    }
                                    guard.upsert(blocked_entry);
                                }
                            }

                            check_tmpfs_budget(
                                state,
                                halted,
                                &args.blaze,
                                child_env,
                                logs_dir,
                                false,
                            );
                            // Each selected crate is either executed or blocked exactly once.
                            let completed = newly_blocked.len().saturating_add(1);
                            let done_n = done_counter_ref
                                .fetch_add(completed, Ordering::Relaxed)
                                .saturating_add(completed);
                            let blk_note = if newly_blocked.is_empty() {
                                String::new()
                            } else {
                                format!(" [short-circuited {} downstream]", newly_blocked.len())
                            };
                            {
                                let mut pbuf =
                                    require_unpoisoned("progress buffer", progress_buf_ref.lock());
                                pbuf.push(format!(
                                    "{SCRIPT}: [{done_n}/{total_target}] {} -> {} ({} ms, {} LOC){} {}\n",
                                    crate_key,
                                    entry.fail_kind.tag(),
                                    entry.elapsed_ms,
                                    entry.loc,
                                    blk_note,
                                    entry.cluster_id.as_deref().unwrap_or("-"),
                                ));
                            }
                        }
                    });
                workers.push(handle.unwrap_or_else(|e| {
                    super::fail(SCRIPT, &format!("failed to spawn DAG worker {worker_id}: {e}"))
                }));
            }

            loop {
                let drained = {
                    let mut pbuf = require_unpoisoned("progress buffer", progress_buf.lock());
                    std::mem::take(&mut *pbuf)
                };
                for line in drained {
                    write_stderr(&line);
                }
                // Join finished workers promptly. A failed worker can leave a crate in flight
                // forever, so waiting for every peer to finish first can deadlock the driver.
                // Traverse backwards so each swap moves an already visited handle.
                for slot in (0..workers.len()).rev() {
                    if workers.get(slot).is_some_and(|worker| worker.is_finished())
                        && workers.swap_remove(slot).join().is_err()
                    {
                        super::fail(SCRIPT, "DAG worker panicked during corpus iteration");
                    }
                }
                if workers.is_empty() {
                    break;
                }
                #[expect(
                    clippy::disallowed_methods,
                    reason = "main thread drains DAG progress lines every 100ms"
                )]
                std::thread::sleep(Duration::from_millis(100));
            }
            for line in require_unpoisoned("progress buffer", progress_buf.lock()).drain(..) {
                write_stderr(&line);
            }
        });
    }

    let mut sched = require_unpoisoned("scheduler", scheduler.into_inner());
    sched.reconcile_blockers();
    let mut final_ledger = require_unpoisoned("ledger", ledger_lock.into_inner());
    let mut stats = sched.stats();
    stats.prior_passed_skipped = plan.skipped_passing.len();
    if !sched.is_done() || halted.load(Ordering::Relaxed) {
        let guard = require_unpoisoned("runner state", state.lock());
        super::fail(
            SCRIPT,
            guard.halted_reason.as_deref().unwrap_or("incomplete corpus iteration"),
        );
    }

    let mut repro_paths: BTreeMap<String, String> = BTreeMap::new();
    for entry in history.values() {
        if let (Some(cid), Some(rp)) = (&entry.cluster_id, &entry.repro_path)
            && Path::new(rp).parent() == Some(args.harness.repro_dir.as_path())
            && !Path::new(rp).is_symlink()
            && (Path::new(rp).is_file() || Path::new(rp).join("Cargo.toml").is_file())
        {
            repro_paths.entry(cid.clone()).or_insert_with(|| rp.clone());
        }
    }

    let mut clusters =
        scheduler::rank_clusters(sched.direct_failures(), sched.blocked_entries(), &repro_paths);

    // Optional automated `ZIR`-aware Perses shrinking on the top `shrink_top` blast-radius clusters.
    if args.harness.shrink && !clusters.is_empty() {
        let heap = blaze_own::Heap::process();
        let alloc = heap.alloc();
        let count = args.harness.shrink_top.min(clusters.len());
        for cluster in clusters.iter_mut().take(count) {
            let Some(&spec) = spec_map.get(&cluster.smallest_crate) else {
                continue;
            };
            if spec.project.is_some() {
                continue;
            }
            write_stderr(&format!(
                "{SCRIPT}: shrinking cluster #{} ({}, blast_radius={}) from {}...\n",
                cluster.rank, cluster.cluster_id, cluster.blast_radius, cluster.smallest_crate
            ));
            match shrink_cluster_example(
                spec,
                cluster,
                &sched,
                args,
                work_root,
                logs_dir,
                child_env,
                sparse_index,
                alloc,
            ) {
                Ok(saved_path) => {
                    let rp = saved_path.display().to_string();
                    cluster.repro_path = Some(rp.clone());
                    write_stderr(&format!("{SCRIPT}: saved minimized repro -> {rp}\n"));
                }
                Err(e) => {
                    write_stderr(&format!(
                        "{SCRIPT}: warning: shrink failed for {}: {e}\n",
                        cluster.cluster_id
                    ));
                }
            }
        }
    }

    for cluster in &mut clusters {
        let has_lib = if args.harness.hermetic_tests
            && cluster.fail_layer == PassLayer::L4TestParity
            && let Some(path) = &cluster.repro_path
        {
            let (source, _) = read_repro_source(Path::new(path))
                .unwrap_or_else(|e| super::fail(SCRIPT, &e));
            perses::ReproReplay::parse(&source)
                .unwrap_or_else(|e| super::fail(SCRIPT, &format!("read replay header {path}: {e}")))
                .target == "lib"
        } else {
            false
        };
        cluster.refresh_verify_cmd(&args.blaze, args.offline, has_lib, args.harness.hermetic_tests);
        if cluster.repro_path.is_none() {
            append_verify_selection(&mut cluster.verify_cmd, args);
            if !args.harness.hermetic_tests {
                cluster.verify_cmd.push_str(" --no-hermetic-tests");
            }
            if !args.harness.promote {
                cluster.verify_cmd.push_str(" --no-promote");
            }
            if args.mode == Mode::Wrapper {
                cluster.verify_cmd.push_str(" --mode wrapper");
            }
        }
        // An optional dependency can fail after its victim. Persist the final
        // cluster membership so --cluster and --rerun see the same groups.
        for id in cluster
            .direct_failures
            .iter()
            .chain(&cluster.cascade_crates)
        {
            let Some(mut updated) = final_ledger.get(id).cloned() else {
                super::fail(SCRIPT, &format!("missing cluster member {id}"));
            };
            updated.cluster_id = Some(cluster.cluster_id.clone());
            let root = scheduler::resolve_root(id, sched.direct_failures());
            if root == id.as_str() {
                updated.blocked_by = None;
                updated.root_failing_crate = None;
            } else {
                updated.blocked_by = Some(root.to_owned());
                updated.root_failing_crate = Some(root.to_owned());
            }
            if updated.fail_kind.is_direct_failure() {
                updated.repro_path.clone_from(&cluster.repro_path);
            }
            final_ledger.upsert(updated);
        }
    }
    // Fetch failures have no ranked cluster. Resolve all provisional rows from
    // the final scheduler snapshot, including their diagnostic metadata.
    for (id, blocked) in sched.blocked_entries() {
        let Some(mut row) = final_ledger.get(id).cloned() else {
            super::fail(SCRIPT, &format!("missing blocked entry {id}"));
        };
        let Some(cause) = sched.blocking_failure(id) else {
            super::fail(SCRIPT, &format!("missing blocker for {id}"));
        };
        let root = &blocked.blocked_by;
        row.blocked_by = Some(root.clone());
        row.root_failing_crate = Some(root.clone());
        row.fail_kind = FailKind::BlockedBy { root_crate: root.clone() };
        row.first_error = format!("blocked_by {root}");
        row.signature = format!("blocked_by: {root}");
        row.compiler_layer = cause.compiler_layer;
        row.suspected_compiler_crate.clone_from(&cause.suspected_compiler_crate);
        let clustered = cause.can_block_build();
        row.cluster_id = clustered.then(|| blocked.root_cluster_id.clone());
        row.first_fail_layer = clustered.then_some(blocked.root_fail_layer);
        final_ledger.upsert(row);
    }
    if let Err(e) = final_ledger.save_atomic(&ledger_path) {
        super::fail(SCRIPT, &e);
    }

    // A shared ledger can contain other suites, versions and out-of-scope clusters.
    let current = plan
        .to_run
        .iter()
        .chain(&plan.skipped_passing)
        .map(|id| {
            let row = final_ledger.get(id).unwrap_or_else(|| {
                super::fail(SCRIPT, &format!("missing completed ledger entry for {id}"))
            });
            (id.clone(), row.clone())
        })
        .collect();
    let report = RatchetReport::compare(comparison_baseline, &current);
    // Env skips satisfy dependency edges, but are not successful executions.
    stats.passed = stats.passed.saturating_sub(report.env_skip);
    let summary = report.write_outputs(args, root, &digest, blaze_version, &clusters);
    let total_wall_ms = u64::try_from(run_started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let md = render_blast_radius_markdown(
        blaze_version,
        target_layer,
        &iteration_mode,
        stats,
        &clusters,
        total_wall_ms,
        &report,
    )
    .unwrap_or_else(|e| super::fail(SCRIPT, &format!("format blast-radius report: {e}")));
    if let Some(path) = &args.report {
        write_report(path, &md);
    }
    if let Some(path) = &args.json_report {
        let json_out = render_blast_radius_json(
            blaze_version,
            target_layer,
            stats,
            &clusters,
            &current,
            &report,
            summary,
        );
        write_report(path, &json_out);
    }
    write_stdout(&md);
    if (args.harness.rerun || args.harness.ratchet.is_some())
        && !report.correctness_regressions.is_empty()
    {
        super::fail(
            SCRIPT,
            &format!("{} correctness regressions", report.correctness_regressions.len()),
        );
    }
}

/// Real production [`ShrinkOracle`] executing `blaze` (plus optional reference `rustc` validity
/// check when `require_valid_rust` is enabled and `ref_rustc` is configured).
struct BlazeShrinkOracle<'a> {
    args: &'a Args,
    spec: &'a CrateSpec,
    root_dep: Option<&'a str>,
    scheduler: &'a TopoScheduler,
    env: &'a [(&'a str, OsString)],
    logs_dir: &'a Path,
    manifest_template: String,
    replay: perses::ReproReplay<'a>,
    entry_file: String,
    error: Option<String>,
    call_idx: usize,
}

impl<'a> ShrinkOracle for BlazeShrinkOracle<'a> {
    type FailKind = FailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        active_deps: &[String],
    ) -> OracleVerdict<FailKind> {
        if self.error.is_none() {
            match self.run_candidate(files, active_deps) {
                Ok(verdict) => return verdict,
                Err(error) => self.error = Some(error),
            }
        }
        OracleVerdict {
            reproduced: false,
            cluster_id: None,
            fail_kind: FailKind::None,
            valid_rust: None,
            elapsed_ms: 0,
            fuel_used: 0,
            peak_rss_kb: 0,
        }
    }
}

impl BlazeShrinkOracle<'_> {
    fn run_candidate(
        &mut self,
        files: &BTreeMap<String, String>,
        active_deps: &[String],
    ) -> Result<OracleVerdict<FailKind>, String> {
        self.call_idx = self
            .call_idx
            .checked_add(1)
            .ok_or_else(|| "shrink candidate counter overflow".to_owned())?;
        let tmp = TempDir::new("blaze-perses-cand-")
            .map_err(|e| format!("create shrink workspace: {e}"))?;
        let manifest = filter_manifest_deps(&self.manifest_template, active_deps);
        std::fs::write(tmp.path().join("Cargo.toml"), manifest)
            .map_err(|e| format!("write shrink manifest: {e}"))?;
        for (rel, content) in files {
            let full = tmp.path().join(rel);
            if let Some(parent) = full.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("create {}: {e}", parent.display()))?;
            }
            std::fs::write(&full, content).map_err(|e| format!("write {}: {e}", full.display()))?;
        }

        let valid_rust = match &self.args.harness.ref_rustc {
            Some(compiler) if self.args.harness.require_valid_rust && active_deps.is_empty() => {
                let compiler = compiler
                    .to_str()
                    .ok_or_else(|| format!("non-UTF8 reference compiler: {compiler:?}"))?;
                let mut argv = vec![
                    compiler,
                    "--edition",
                    self.replay.edition,
                    "--crate-type",
                    self.replay.target,
                ];
                if self.replay.stage == "test" {
                    argv.push("--test");
                }
                argv.extend(["--emit=metadata", "-o", "ref.rmeta", "--", self.entry_file.as_str()]);
                let out = run_within(&argv, tmp.path(), Duration::from_secs(15))
                    .map_err(|e| format!("run reference compiler {compiler}: {e}"))?
                    .ok_or_else(|| format!("reference compiler {compiler} timed out"))?;
                Some(out.status == 0)
            }
            Some(_) | None => None,
        };

        let log_stem = self.logs_dir.join(format!("perses-{}", self.call_idx));
        let (result, metrics) =
            super::promotion::run_prepared(self.spec, self.args, tmp.path(), self.env, &log_stem, None);
        if result.status == Status::FetchErr {
            return Err(format!("shrink candidate {}: {}", self.call_idx, result.first_error));
        }
        let mut entry = build_ledger_entry(&result, &metrics, self.args, "perses");
        if let Some(expected) = self.root_dep {
            // Shrinking can remove the failing dependency. Require fresh evidence
            // in the candidate before treating it as the original cascade.
            entry.cluster_id = match scheduler::attribute_failure_root_dep(
                &entry.id(),
                metrics.diagnostic_context(),
                &entry.first_error,
                self.scheduler.graph(),
                self.scheduler.direct_failures(),
            ) {
                CascadeAttribution::CascadeVictim { root_dep, .. } if root_dep == expected => {
                    Some(scheduler::root_cluster_id(
                        entry.compiler_layer,
                        &entry.fail_kind,
                        &entry.signature,
                        metrics.diagnostic_context(),
                        Some(expected),
                    ))
                }
                CascadeAttribution::DirectRoot | CascadeAttribution::CascadeVictim { .. } => None,
            };
        }
        Ok(OracleVerdict {
            reproduced: entry.fail_kind.is_direct_failure(),
            cluster_id: entry.cluster_id,
            fail_kind: entry.fail_kind,
            valid_rust,
            elapsed_ms: entry.elapsed_ms,
            fuel_used: entry.fuel_used,
            peak_rss_kb: entry.peak_rss_kb,
        })
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shrinks one cluster example using the caller's workspace, index cache, and ZIR allocator"
)]
fn shrink_cluster_example(
    spec: &CrateSpec,
    cluster: &BlastRadiusCluster,
    scheduler: &TopoScheduler,
    args: &Args,
    work_root: &Path,
    logs_dir: &Path,
    child_env: &[(&str, OsString)],
    sparse_index: &SparseIndexCache,
    alloc: blaze_own::Alloc<'_>,
) -> Result<PathBuf, String> {
    let shrink_dir = work_root.join(format!("shrink-{}", cluster.cluster_id));
    let mut candidate_args = args.clone();
    candidate_args.harness.promote = false;
    candidate_args.harness.target_layer = Some(cluster.fail_layer);
    candidate_args.mode = Mode::Unpack;
    candidate_args.kind = super::Kind::from_target(cluster.fail_layer);
    let args = &candidate_args;
    let inputs = prepare_crate_workspace(
        spec,
        &shrink_dir,
        args.kind,
        args.mode,
        args.offline,
        sparse_index,
        args.harness.mirror_dir(),
    )
    .and_then(|project_dir| {
        let manifest = project_dir.join("Cargo.toml");
        let template = std::fs::read_to_string(&manifest)
            .map_err(|e| format!("read {}: {e}", manifest.display()))?;
        Ok((template, super::sources::read(&project_dir, usize::MAX)?))
    });
    cleanup_crate_workspace(&shrink_dir);
    let (manifest_template, files) = inputs?;
    let (entry_file, target) = shrink_entry(&manifest_template, &files)?;
    let active_deps = extract_manifest_dep_names(&manifest_template);
    let edition =
        super::promotion::manifest_edition(&manifest_template).unwrap_or("2015").to_owned();
    let replay = perses::ReproReplay {
        stage: cluster.fail_layer.subcommand(),
        edition: &edition,
        target,
    };
    let mut oracle = BlazeShrinkOracle {
        args,
        spec,
        scheduler,
        replay,
        root_dep: scheduler
            .direct_failures()
            .get(&cluster.smallest_crate)
            .and_then(|failure| failure.root_failing_crate.as_deref()),
        env: child_env,
        logs_dir,
        manifest_template,
        call_idx: 0,
        entry_file: entry_file.clone(),
        error: None,
    };
    let target = ShrinkTarget::new(
        cluster.cluster_id.clone(),
        args.harness.require_valid_rust && args.harness.ref_rustc.is_some(),
    );
    let report =
        perses::shrink_crate(&files, &entry_file, &active_deps, &target, &mut oracle, alloc);
    if let Some(error) = oracle.error {
        return Err(error);
    }
    if !report.reproduced_originally {
        return Err(format!(
            "could not reproduce cluster {} during shrink setup",
            cluster.cluster_id
        ));
    }
    let meta = ReproHeaderMeta {
        original_crate: cluster.smallest_crate.clone(),
        cluster_id: cluster.cluster_id.clone(),
        fail_layer: cluster.fail_layer.as_str().to_owned(),
        fail_kind_tag: report.final_fail_kind.tag().to_owned(),
        blast_radius: cluster.blast_radius,
        direct_failures: cluster.direct_failures.len(),
        transitive_blocked: cluster.transitive_blocked.len(),
    };
    let manifest_for_repro = filter_manifest_deps(&oracle.manifest_template, &report.active_deps);
    perses::write_minimized_repro(
        &args.harness.repro_dir,
        &report,
        &meta,
        Some((&manifest_for_repro, oracle.replay)),
    )
}

fn shrink_entry(
    manifest: &str,
    files: &BTreeMap<String, String>,
) -> Result<(String, &'static str), String> {
    use blaze_script::toml;

    let doc = toml::parse(manifest)
        .map_err(|e| format!("parse shrink Cargo.toml: {}", e.display(manifest)))?;
    let autolib = doc.get("package").and_then(|p| p.get("autolib")).and_then(toml::Value::as_bool);
    let present = |path: &str| {
        files.get_key_value(path.trim_start_matches("./")).map(|(key, _)| key.clone())
    };
    let lib = doc.get("lib");
    let path = lib.and_then(|t| t.get("path")).and_then(toml::Value::as_str).unwrap_or("src/lib.rs");
    if (lib.is_some() || autolib != Some(false)) && let Some(entry) = present(path)
    {
        return Ok((entry, "lib"));
    }
    for bin in doc.get("bin").and_then(toml::Value::as_list).into_iter().flatten() {
        if let Some(entry) = bin.get("path").and_then(toml::Value::as_str).and_then(present) {
            return Ok((entry, "bin"));
        }
    }
    let bin_root = |p: &&String| {
        p.strip_prefix("src/bin/").is_some_and(|rel| {
            rel.split_once('/').is_none_or(|(_, file)| file == "main.rs")
        })
    };
    let entry = present("src/main.rs").or_else(|| files.keys().find(bin_root).cloned());
    if let Some(entry) = entry {
        return Ok((entry, "bin"));
    }
    files.keys().next().map(|path| (path.clone(), "lib"))
        .ok_or_else(|| "no .rs files found in crate".to_owned())
}

#[cfg(test)]
#[test]
fn shrink_selects_binary_roots_before_support_files() -> Result<(), String> {
    for (manifest, path) in [
        ("", "src/bin/tool.rs"),
        ("", "src/bin/tool/main.rs"),
        ("[[bin]]\nname = 'tool'\npath = './cli/tool.rs'", "cli/tool.rs"),
    ] {
        let files = BTreeMap::from([
            ("build.rs".to_owned(), String::new()),
            (path.to_owned(), String::new()),
        ]);
        assert_eq!(shrink_entry(manifest, &files)?, (path.to_owned(), "bin"));
    }
    Ok(())
}

// Published manifests commonly use [dependencies.name] instead of inline
// assignments. Discover and remove both forms with the same section state.
fn manifest_lines(manifest: &str) -> impl Iterator<Item = (&str, Option<&str>)> {
    let mut inline = false;
    let mut section = None;
    let mut depth = 0usize;
    let mut assignment = None;
    manifest.lines().map(move |raw| {
        let line = raw.split_once('#').map_or(raw, |(before, _)| before).trim();
        if depth == 0 && let Some(table) = line.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
            let mut parts = table.rsplit('.').map(str::trim);
            let last = parts.next().unwrap_or_default();
            let dependency = |part: &str| {
                matches!(part, "dependencies" | "dev-dependencies" | "build-dependencies")
            };
            inline = dependency(last);
            section =
                parts.next().filter(|p| dependency(p)).map(|_| last.trim_matches(['"', '\'']));
            return (raw, section);
        }
        if !inline {
            return (raw, section);
        }
        if depth == 0 {
            assignment = line.split_once('=').map(|(key, _)| key.trim().trim_matches(['"', '\'']));
        }
        // Brackets in feature strings, URLs and trailing comments are data.
        let mut quote = None;
        let mut chars = raw.chars();
        while let Some(ch) = chars.next() {
            if let Some(delim) = quote {
                if ch == delim {
                    quote = None;
                } else if delim == '"' && ch == '\\' {
                    let _ = chars.next();
                }
            } else if ch == '#' {
                break;
            } else if matches!(ch, '"' | '\'') {
                quote = Some(ch);
            } else if matches!(ch, '[' | '{') {
                depth = depth.saturating_add(1);
            } else if matches!(ch, ']' | '}') {
                depth = depth.saturating_sub(1);
            }
        }
        (raw, assignment)
    })
}

fn extract_manifest_dep_names(manifest: &str) -> Vec<String> {
    manifest_lines(manifest)
        .filter_map(|(_, name)| name)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(str::to_owned)
        .collect()
}

fn filter_manifest_deps(manifest: &str, active_deps: &[String]) -> String {
    let active: BTreeSet<&str> = active_deps.iter().map(String::as_str).collect();
    let mut out = String::with_capacity(manifest.len());
    for (raw, name) in manifest_lines(manifest) {
        if name.is_none_or(|dep| active.contains(dep)) {
            out.push_str(raw);
            out.push('\n');
        }
    }
    out
}

#[cfg(test)]
#[test]
fn shrink_filters_inline_and_published_dependency_tables() {
    let manifest = "[package]\nname = 'a'\n[dependencies]\nb = '1'\n[dependencies.c]\nversion = '2'\n[target.'cfg(unix)'.dev-dependencies.d]\nversion = '3'\n[lib]\n";
    assert_eq!(extract_manifest_dep_names(manifest), ["b", "c", "d"]);
    let filtered = filter_manifest_deps(manifest, &["c".to_owned()]);
    assert_eq!(extract_manifest_dep_names(&filtered), ["c"]);
    assert!(filtered.contains("[dependencies.c]\nversion = '2'\n[lib]\n"));

    let target = "[target.'cfg(target_os = \"linux\")'.dependencies]\n";
    let manifest = format!("{target}linux_only = '1'\n");
    assert_eq!(extract_manifest_dep_names(&manifest), ["linux_only"]);
    assert_eq!(filter_manifest_deps(&manifest, &[]), target);

    let nested = "[dependencies]\nfoo = { version = '1', features = [ # ]\n  'a#}',\n] }\nb = '1'\n";
    assert_eq!(extract_manifest_dep_names(nested), ["b", "foo"]);
    assert_eq!(filter_manifest_deps(nested, &["b".to_owned()]), "[dependencies]\nb = '1'\n");
}

pub(super) fn render_blast_radius_markdown(
    blaze_version: &str,
    target_layer: PassLayer,
    mode: &IterationMode,
    stats: scheduler::ScheduleStats,
    clusters: &[BlastRadiusCluster],
    total_wall_ms: u64,
    report: &RatchetReport,
) -> Result<String, std::fmt::Error> {
    let mut out = report.markdown();
    writeln!(
        out,
        "# Blaze Corpus Blast-Radius Report\n\n\
         - **Pass rate:** {} ({}/{}) · environment skips={} · check={} · build={} · test={}\n\
         - **Blaze:** `{blaze_version}`\n\
         - **Iteration Mode:** `{mode:?}` · **Target Layer:** `{}`\n\
         - **Schedule:** selected={} · skipped_passing={} · executed={} · passed={} · \
         direct_failed={} · blocked_short_circuited={} · wall={} ms\n\n",
        super::format_pct1(report.passed, report.eligible),
        report.passed,
        report.eligible,
        report.env_skip,
        report.check_pass,
        report.build_pass,
        report.test_pass,
        target_layer.as_str(),
        stats.total_selected,
        stats.prior_passed_skipped,
        stats.executed,
        stats.passed,
        stats.direct_failed,
        stats.blocked_short_circuited,
        total_wall_ms,
    )?;
    if clusters.is_empty() {
        if stats.direct_failed == 0 {
            out.push_str("_Zero failures or perf/RSS anomalies._\n");
        } else {
            writeln!(out, "_Fetch or infrastructure failures: {}. No compiler clusters._", stats.direct_failed)?;
        }
        return Ok(out);
    }
    out.push_str(
        "| Rank | Cluster ID | Layer | Kind | Blast Radius | Direct | Cascade | Blocked | Example | Repro | Signature |\n\
         |---:|---|---|---|---:|---:|---:|---:|---|---|---|\n",
    );
    for c in clusters {
        writeln!(
            out,
            "| {} | `{}` | `{}` | `{}` | **{}** | {} | {} | {} | `{}` | {} | `{}` |",
            c.rank,
            c.cluster_id,
            c.compiler_layer.as_str(),
            c.fail_kind_tag,
            c.blast_radius,
            c.direct_failures.len(),
            c.cascade_crates.len(),
            c.transitive_blocked.len(),
            escape_md_cell(&c.smallest_crate),
            c.repro_path.as_deref().map(escape_md_cell).unwrap_or_else(|| "-".to_owned()),
            escape_md_cell(&c.signature),
        )?;
    }
    Ok(out)
}

pub(super) fn render_blast_radius_json(
    blaze_version: &str,
    target_layer: PassLayer,
    stats: scheduler::ScheduleStats,
    clusters: &[BlastRadiusCluster],
    entries: &BTreeMap<String, LedgerEntry>,
    report: &RatchetReport,
    summary: blaze_script::Value,
) -> String {
    let cluster_vals: Vec<_> = clusters
        .iter()
        .map(|c| {
            json::object([
                ("rank", json::of(&c.rank)),
                ("layer", json::text(c.compiler_layer.as_str())),
                ("suspected_compiler_crate", json::text(&c.suspected_compiler_crate)),
                ("cascade_crates", json::of(&c.cascade_crates)),
                ("unique_crates_unblocked", json::of(&c.unique_crates_unblocked)),
                ("smallest_crate", json::text(&c.smallest_crate)),
                ("root_failing_crate", json::of(&c.root_failing_crate)),
                ("root_dep", json::of(&c.root_dep)),
                ("smallest_crate_loc", json::of(&c.smallest_crate_loc)),
                ("verify_cmd", json::text(&c.verify_cmd)),
                ("cluster_id", json::text(&c.cluster_id)),
                ("fail_layer", json::text(c.fail_layer.as_str())),
                ("fail_kind", json::text(&c.fail_kind_tag)),
                ("slowest_phase", json::of(&c.slowest_phase)),
                ("blast_radius", json::of(&c.blast_radius)),
                ("direct_failures", json::of(&c.direct_failures)),
                ("transitive_blocked", json::of(&c.transitive_blocked)),
                ("fastest_example", json::text(&c.fastest_example)),
                ("repro_path", json::of(&c.repro_path)),
                ("signature", json::text(&c.signature)),
            ])
        })
        .collect();
    let ledger_vals: Vec<_> = entries.values().map(LedgerEntry::to_json_value).collect();
    let root = json::object([
        ("eligible", json::of(&report.eligible)),
        ("env_skip", json::of(&report.env_skip)),
        ("passed", json::of(&report.passed)),
        ("pass_rate_tenths", json::of(&super::pct_tenths(report.passed, report.eligible))),
        ("regressions", report.regressions_json()),
        ("ratchet", summary),
        ("blaze_version", json::text(blaze_version)),
        ("target_layer", json::text(target_layer.as_str())),
        (
            "stats",
            json::object([
                ("total_selected", json::of(&stats.total_selected)),
                ("prior_passed_skipped", json::of(&stats.prior_passed_skipped)),
                ("executed", json::of(&stats.executed)),
                ("passed", json::of(&stats.passed)),
                ("direct_failed", json::of(&stats.direct_failed)),
                ("blocked_short_circuited", json::of(&stats.blocked_short_circuited)),
            ]),
        ),
        ("clusters", json::list(cluster_vals)),
        ("ledger", json::list(ledger_vals)),
    ]);
    json::to_string_pretty(&root)
}
