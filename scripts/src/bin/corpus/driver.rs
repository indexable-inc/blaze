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
    child::Ended,
    input::{Fields, InputError},
    json, run_within,
};

use super::{
    Args, CrateResult, CrateSpec, Mode, SCRIPT, SparseIndexCache, Status, Suite, TempDir,
    check_tmpfs_budget, cleanup_crate_workspace, classify_status, ended_wall_ms, escape_md_cell,
    extract_first_error, input_path, normalize_error_text, optional_input_path,
    prepare_crate_workspace, push_line, run_crate_check, run_one_crate, write_report,
    write_stderr, write_stdout,
    ledger::{
        self, AnomalyBudgets, CorpusLedger, FailKind, IterationMode, LedgerEntry, PassLayer,
        ProfileMetrics, crate_id,
    },
    perses::{
        self, OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkTarget,
    },
    scheduler::{
        self, BlastRadiusCluster, DepGraph, DirectFailure, ShippedSchedulerPolicy, TopoScheduler,
        compute_cluster_id,
    },
};

pub(crate) const DEFAULT_REPRO_DIR: &str = "tests/corpus_regressions";
pub(crate) const MAX_TOP_CRATES: usize = 5_000;

/// Typed options for the 5-layer ledger, DAG scheduler, anomaly envelopes, local mirror,
/// and automated `ZIR`-aware Perses shrinker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HarnessOptions {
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
            iteration: None,
            top: None,
            sync_mirror: None,
            mirror: None,
            ledger: None,
            target_layer: None,
            budgets: AnomalyBudgets::default(),
            shrink: false,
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
            Some(value) => value.as_u64().map(Some).ok_or_else(|| {
                InputError(format!("{} must be an unsigned integer", f.at(name)))
            }),
        };
        let count = |name: &str| {
            number(name)?
                .map(|n| bounded_top_count(n, name).map_err(InputError))
                .transpose()
        };
        let cluster = f.str_or_null("cluster")?;
        let iteration = match (f.str_or_null("iteration")?.as_deref(), cluster) {
            (None | Some("cluster"), Some(id)) => {
                Some(parse_cluster_mode(id).map_err(InputError)?)
            }
            (None, None) => None,
            (Some("frontier" | "failed-only"), None) => Some(IterationMode::Frontier),
            (Some("full-sweep"), None) => Some(IterationMode::FullSweep),
            (Some("repros-only"), None) => Some(IterationMode::ReprosOnly),
            _ => return Err(InputError("invalid iteration or cluster selection".to_owned())),
        };
        let timeout_ms = number("timeout_ms")?;
        if timeout_ms == Some(0) {
            return Err(InputError("timeout_ms must be positive".to_owned()));
        }
        Ok(HarnessOptions {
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
            shrink: f.bool("shrink", Some(defaults.shrink))?,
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
                .map_err(|_| format!("{flag} must be an unsigned integer, got {value:?}"))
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
            "--shrink" => self.shrink = true,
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

    pub(crate) fn prefers_shared_store(&self) -> bool {
        self.iteration.is_some()
            || self.top.is_some()
            || self.sync_mirror.is_some()
            || self.mirror.is_some()
            || self.ledger.is_some()
            || self.shrink
    }

    pub(crate) fn uses_dag_pipeline(&self, root: &Path) -> bool {
        self.iteration.is_some()
            || self.top.is_some()
            || self.ledger.is_some()
            || self.target_layer.is_some()
            || self.shrink
            || self.sync_mirror.is_some()
            || self.mirror.is_some()
            || self.ledger_path(root).is_file()
    }

    pub(crate) fn effective_iteration(&self, ledger_has_entries: bool) -> IterationMode {
        if let Some(mode) = &self.iteration {
            return mode.clone();
        }
        if ledger_has_entries {
            IterationMode::Frontier
        } else {
            IterationMode::FullSweep
        }
    }

    pub(crate) fn apply_legacy_timeout(&mut self, timeout_secs: u64) {
        if self.timeout_ms.is_none() {
            self.budgets.timeout_ms = timeout_secs.saturating_mul(1000);
        }
    }
}

fn parse_target_layer(value: &str) -> Result<PassLayer, String> {
    PassLayer::parse(value)
        .filter(|layer| *layer != PassLayer::None)
        .ok_or_else(|| format!("target layer must be l0, l1, l2, l3, or l4, got {value:?}"))
}

fn parse_cluster_mode(id: String) -> Result<IterationMode, String> {
    if id.is_empty()
        || !id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    {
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
}

pub(crate) fn read_profile(project: &Path) -> ProfileMetrics {
    let profile = std::fs::read_to_string(project.join(blaze_paths::checkout::PROFILE)).unwrap_or_default();
    let start = std::fs::read_to_string(project.join(blaze_paths::checkout::START)).unwrap_or_default();
    ledger::parse_profile_metrics(&format!("{profile}\n{start}"))
}

pub(crate) fn effective_target_layer(args: &Args) -> PassLayer {
    args.harness.target_layer.unwrap_or_else(|| PassLayer::target_for_kind(args.kind))
}

pub(crate) fn blaze_subcommand(args: &Args) -> &'static str {
    if args.suite == Some(Suite::RustcSuites) {
        return "check";
    }
    match effective_target_layer(args) {
        PassLayer::L3Codegen => "build",
        PassLayer::L4TestParity => "test",
        PassLayer::None | PassLayer::L0ParseZir | PassLayer::L1ExpandResolve
        | PassLayer::L2CheckTypeckBorrow => args.kind.as_str(),
    }
}

/// Converts a raw [`CrateResult`] + [`RunMetrics`] into a classified [`LedgerEntry`], turning
/// linear-envelope perf/fuel/RSS violations into first-class failures.
pub(crate) fn build_ledger_entry(
    result: &CrateResult,
    metrics: &RunMetrics,
    args: &Args,
    build_id: &str,
) -> LedgerEntry {
    let (fuel_used, fuel_exhausted) = ledger::parse_fuel_metrics(&metrics.diagnostics);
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
            elapsed_ms: result.wall_ms,
        },
    };
    let fail_kind = if matches!(result.status, Status::Ok | Status::Timeout) || fuel_exhausted {
        ledger::evaluate_envelope(
            metrics.loc,
            result.wall_ms,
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
    let first_fail_layer = fail_kind.is_failure().then(|| {
        let inferred = ledger::infer_fail_layer(
            args.kind,
            result.status,
            &fail_kind,
            &metrics.diagnostics,
            &result.first_error,
        );
        if target_layer == PassLayer::L3Codegen && inferred == PassLayer::L4TestParity {
            PassLayer::L3Codegen
        } else {
            inferred
        }
    });
    let pass_layer = first_fail_layer.map_or_else(
        || if result.status == Status::Ok { target_layer } else { PassLayer::None },
        PassLayer::prior_layer,
    );
    let signature = if fail_kind.is_anomaly() {
        format!("{}:{}", fail_kind.tag(), fail_kind.slowest_phase().unwrap_or("unknown"))
    } else {
        result.signature.clone()
    };
    let cluster_id =
        first_fail_layer.map(|layer| compute_cluster_id(layer, &fail_kind, &signature));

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
        loc: metrics.loc,
        elapsed_ms: result.wall_ms,
        peak_rss_kb,
        fuel_used,
        fuel_exhausted,
        slowest_phase: metrics.profile.slowest_phase.clone(),
        first_error: result.first_error.clone(),
        signature,
    }
}

/// Runs standalone minimized `.rs` repro files directly with `blaze check` in milliseconds
/// (`--repros-only`, or pre-flight check during `--cluster <id>`).
pub(crate) fn run_repro_files(
    repro_files: &[PathBuf],
    args: &Args,
    env: &[(&str, OsString)],
    logs: &Path,
) -> Result<usize, String> {
    let mut rows = Vec::with_capacity(repro_files.len());
    let mut report =
        String::from("# Corpus Repros\n\n| File | Outcome | Milliseconds | Error |\n|---|---|---:|---|\n");
    let mut passed = 0usize;
    for (slot, path) in repro_files.iter().enumerate() {
        let abs = std::path::absolute(path)
            .map_err(|e| format!("resolve repro {}: {e}", path.display()))?;
        let mut temp_holder = None;
        let run_dir: PathBuf = if abs.is_dir() && abs.join("Cargo.toml").is_file() {
            abs.clone()
        } else {
            let work = TempDir::new("blaze-corpus-repro-")
                .map_err(|e| format!("create repro temp dir: {e}"))?;
            let src_dir = work.path().join("src");
            std::fs::create_dir_all(&src_dir)
                .map_err(|e| format!("create {}: {e}", src_dir.display()))?;
            let source = std::fs::read_to_string(&abs)
                .map_err(|e| format!("read {}: {e}", abs.display()))?;
            std::fs::write(
                work.path().join("Cargo.toml"),
                "[package]\nname = \"blaze_repro\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
            )
            .map_err(|e| format!("write repro Cargo.toml: {e}"))?;
            std::fs::write(src_dir.join("lib.rs"), &source)
                .map_err(|e| format!("write repro src/lib.rs: {e}"))?;
            let dir = work.path().to_path_buf();
            temp_holder = Some(work);
            dir
        };
        let mut argv = vec![
            args.blaze.clone(),
            blaze_subcommand(args).to_owned(),
            "--workers".to_owned(),
            args.blaze_workers.to_string(),
        ];
        if args.offline {
            argv.push("--offline".to_owned());
        }
        let (ended, diagnostics) = run_crate_check(
            &argv,
            &run_dir,
            env,
            &logs.join(format!("repro-{slot}")),
            Duration::from_millis(args.harness.budgets.timeout_ms),
        );
        drop(temp_holder);
        let ended = ended.map_err(|e| format!("{SCRIPT}: {}: {e}", path.display()))?;
        let elapsed_ms = ended_wall_ms(ended, args.timeout_secs);
        let first_error = extract_first_error(&diagnostics);
        let (status, _) = classify_status(ended, &diagnostics, &first_error);
        if status == Status::Ok {
            passed += 1;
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
    if let Some(path) = &args.report {
        write_report(path, &report);
    }
    if let Some(path) = &args.json_report {
        write_report(
            path,
            &json::to_string_pretty(&json::object([("repros", json::list(rows))])),
        );
    }
    write_stdout(&report);
    Ok(passed)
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
    let mut ledger = match CorpusLedger::load_jsonl(&ledger_path) {
        Ok(l) => l,
        Err(e) => super::fail(SCRIPT, &e),
    };
    let target_layer = effective_target_layer(args);
    let iteration_mode = args.harness.effective_iteration(!ledger.is_empty());

    let dep_graph = DepGraph::from_sparse_index(specs, sparse_index);
    let spec_map: BTreeMap<String, &CrateSpec> =
        specs.iter().map(|s| (crate_id(&s.name, &s.version), s)).collect();
    let crate_ids: Vec<String> = specs.iter().map(|s| crate_id(&s.name, &s.version)).collect();

    let plan = ledger.plan_iteration(
        &crate_ids,
        &iteration_mode,
        target_layer,
        &dep_graph,
        Some(args.harness.repro_dir.as_path()),
    );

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

    let prior_passed: BTreeSet<String> = plan.skipped_passing.iter().cloned().collect();
    let scheduler = Mutex::new(TopoScheduler::<ShippedSchedulerPolicy>::new(
        dep_graph,
        &plan.to_run,
        &prior_passed,
    ));
    let ledger_lock = Mutex::new(ledger);
    let progress_buf: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let slot_counter = AtomicUsize::new(0);
    let done_counter = AtomicUsize::new(plan.skipped_passing.len());
    let total_target = specs.len();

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

                let handle = std::thread::Builder::new()
                    .name(format!("corpus-dag-w{worker_id}"))
                    .spawn_scoped(scope, move || {
                        loop {
                            if halted.load(Ordering::Relaxed) {
                                break;
                            }
                            let claimed = {
                                let mut sched = scheduler_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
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
                                continue;
                            };
                            let slot = slot_counter_ref.fetch_add(1, Ordering::Relaxed);
                            let (res, metrics) = run_one_crate(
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
                            let entry = build_ledger_entry(&res, &metrics, args, blaze_version);

                            let newly_blocked = {
                                let mut sched = scheduler_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                if entry.passed_target(target_layer)
                                    || matches!(entry.fail_kind, FailKind::SkippedPlatform)
                                {
                                    sched.mark_passed(&crate_key);
                                    Vec::new()
                                } else {
                                    let cluster = entry
                                        .cluster_id
                                        .clone()
                                        .unwrap_or_else(|| "unknown".to_owned());
                                    let fail_layer = entry
                                        .first_fail_layer
                                        .unwrap_or(PassLayer::L2CheckTypeckBorrow);
                                    sched.mark_failed(DirectFailure {
                                        crate_id: crate_key.clone(),
                                        fail_layer,
                                        fail_kind: entry.fail_kind.clone(),
                                        cluster_id: cluster,
                                        signature: entry.signature.clone(),
                                        elapsed_ms: entry.elapsed_ms,
                                    })
                                }
                            };

                            {
                                let mut guard = ledger_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                if let Err(e) = CorpusLedger::append_jsonl(ledger_path_ref, &entry)
                                {
                                    let mut pbuf = progress_buf_ref
                                        .lock()
                                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                                    pbuf.push(format!("{SCRIPT}: warning: {e}\n"));
                                }
                                guard.upsert(entry.clone());
                                for blk in &newly_blocked {
                                    let (bname, bver) = blk
                                        .crate_id
                                        .rsplit_once('@')
                                        .unwrap_or((blk.crate_id.as_str(), ""));
                                    let blocked_entry = LedgerEntry {
                                        crate_name: bname.to_owned(),
                                        crate_version: bver.to_owned(),
                                        pass_layer: PassLayer::None,
                                        first_fail_layer: Some(blk.root_fail_layer),
                                        fail_kind: FailKind::BlockedBy {
                                            root_crate: blk.blocked_by.clone(),
                                        },
                                        cluster_id: Some(blk.root_cluster_id.clone()),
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
                                        let mut pbuf = progress_buf_ref.lock()
                                            .unwrap_or_else(std::sync::PoisonError::into_inner);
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
                            let done_n = done_counter_ref
                                .fetch_add(1 + newly_blocked.len(), Ordering::Relaxed)
                                + 1
                                + newly_blocked.len();
                            let blk_note = if newly_blocked.is_empty() {
                                String::new()
                            } else {
                                format!(" [short-circuited {} downstream]", newly_blocked.len())
                            };
                            {
                                let mut pbuf = progress_buf_ref
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                pbuf.push(format!(
                                    "{SCRIPT}: [{done_n}/{total_target}] {} -> {} ({} ms, {} LOC){} {}\n",
                                    crate_key,
                                    entry.fail_kind.tag(),
                                    entry.elapsed_ms,
                                    entry.loc,
                                    blk_note,
                                    entry.cluster_id.as_deref().unwrap_or("ok"),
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
                    let mut pbuf = progress_buf
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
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
                    reason = "main thread drains DAG progress lines every 100ms"
                )]
                std::thread::sleep(Duration::from_millis(100));
            }
            for line in progress_buf
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .drain(..)
            {
                write_stderr(&line);
            }
        });
    }

    let sched = scheduler.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut final_ledger =
        ledger_lock.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    let stats = sched.stats();

    let mut repro_paths: BTreeMap<String, String> = BTreeMap::new();
    for entry in final_ledger.entries().values() {
        if let (Some(cid), Some(rp)) = (&entry.cluster_id, &entry.repro_path) {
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
            let Some(&spec) = spec_map.get(&cluster.fastest_example) else {
                continue;
            };
            if spec.project.is_some() {
                continue;
            }
            write_stderr(&format!(
                "{SCRIPT}: shrinking cluster #{} ({}, blast_radius={}) from {}...\n",
                cluster.rank, cluster.cluster_id, cluster.blast_radius, cluster.fastest_example
            ));
            match shrink_cluster_example(
                spec,
                cluster,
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
                    for id in &cluster.direct_failures {
                        if let Some(existing) = final_ledger.get(id).cloned() {
                            let mut updated = existing;
                            updated.repro_path = Some(rp.clone());
                            final_ledger.upsert(updated);
                        }
                    }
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

    if let Err(e) = final_ledger.save_atomic(&ledger_path) {
        super::fail(SCRIPT, &e);
    }

    let total_wall_ms = u64::try_from(run_started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let md = render_blast_radius_markdown(
        blaze_version,
        target_layer,
        &iteration_mode,
        stats,
        &clusters,
        total_wall_ms,
    );
    if let Some(path) = &args.report {
        write_report(path, &md);
    }
    if let Some(path) = &args.json_report {
        let json_out = render_blast_radius_json(
            blaze_version,
            target_layer,
            stats,
            &clusters,
            final_ledger.entries(),
        );
        write_report(path, &json_out);
    }
    write_stdout(&md);
}

/// Real production [`ShrinkOracle`] executing `blaze` (plus optional reference `rustc` validity
/// check when `require_valid_rust` is enabled and `ref_rustc` is configured).
struct BlazeShrinkOracle<'a> {
    args: &'a Args,
    env: &'a [(&'a str, OsString)],
    logs_dir: &'a Path,
    manifest_template: String,
    call_idx: usize,
}

impl<'a> ShrinkOracle for BlazeShrinkOracle<'a> {
    type FailKind = FailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        active_deps: &[String],
    ) -> OracleVerdict<FailKind> {
        self.call_idx += 1;
        let Ok(tmp) = TempDir::new("blaze-perses-cand-") else {
            return OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust: Some(false),
                elapsed_ms: 0,
                fuel_used: 0,
                peak_rss_kb: 0,
            };
        };

        // Write filtered Cargo.toml + candidate source files.
        let manifest = filter_manifest_deps(&self.manifest_template, active_deps);
        if std::fs::write(tmp.path().join("Cargo.toml"), manifest).is_err() {
            return OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust: Some(false),
                elapsed_ms: 0,
                fuel_used: 0,
                peak_rss_kb: 0,
            };
        }
        for (rel, content) in files {
            let full = tmp.path().join(rel);
            if full.parent().is_some_and(|parent| std::fs::create_dir_all(parent).is_err())
            {
                return OracleVerdict {
                    reproduced: false,
                    cluster_id: None,
                    fail_kind: FailKind::None,
                    valid_rust: Some(false),
                    elapsed_ms: 0,
                    fuel_used: 0,
                    peak_rss_kb: 0,
                };
            }
            if std::fs::write(&full, content).is_err() {
                return OracleVerdict {
                    reproduced: false,
                    cluster_id: None,
                    fail_kind: FailKind::None,
                    valid_rust: Some(false),
                    elapsed_ms: 0,
                    fuel_used: 0,
                    peak_rss_kb: 0,
                };
            }
        }

        // Optional reference Rust validity check on standalone single-file candidates.
        let valid_rust = if self.args.harness.require_valid_rust {
            if let Some(ref_rustc) = &self.args.harness.ref_rustc {
                if files.len() == 1 && active_deps.is_empty() {
                    let entry_path = tmp.path().join("src/lib.rs");
                    let out_rmeta = tmp.path().join("ref.rmeta");
                    let entry_str = entry_path.display().to_string();
                    let out_str = out_rmeta.display().to_string();
                    let rustc_str = ref_rustc.display().to_string();
                    let ok = run_within(
                        &[
                            &rustc_str,
                            "--edition",
                            "2024",
                            "--crate-type",
                            "lib",
                            "--emit=metadata",
                            "-o",
                            &out_str,
                            &entry_str,
                        ],
                        tmp.path(),
                        Duration::from_secs(15),
                    )
                    .ok()
                    .flatten()
                    .is_some_and(|out| out.status == 0);
                    Some(ok)
                } else {
                    Some(true)
                }
            } else {
                Some(true)
            }
        } else {
            None
        };

        let mut argv = vec![
            self.args.blaze.clone(),
            blaze_subcommand(self.args).to_owned(),
            "--workers".to_owned(),
            self.args.blaze_workers.to_string(),
        ];
        if self.args.offline {
            argv.push("--offline".to_owned());
        }
        let log_stem = self.logs_dir.join(format!("perses-{}", self.call_idx));
        let loc = ledger::count_crate_rust_loc(tmp.path());
        let (ended, combined) = run_crate_check(
            &argv,
            tmp.path(),
            self.env,
            &log_stem,
            Duration::from_millis(self.args.harness.budgets.timeout_ms),
        );
        let profile = read_profile(tmp.path());
        let Ok(outcome) = ended else {
            return OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust,
                elapsed_ms: 0,
                fuel_used: 0,
                peak_rss_kb: 0,
            };
        };
        let elapsed_ms = ended_wall_ms(outcome, self.args.timeout_secs);
        let rss_bytes = match outcome {
            Ended::Exited(m) => m.rss_bytes,
            Ended::TimedOut { .. } => 0,
        };
        let first_error = extract_first_error(&combined);
        let (status, exit_code) = classify_status(outcome, &combined, &first_error);
        let signature =
            super::normalize_signature(status, exit_code, &first_error, self.args.timeout_secs);
        let crate_res = CrateResult {
            name: "perses_cand".to_owned(),
            version: "0.0.0".to_owned(),
            status,
            exit_code,
            wall_ms: elapsed_ms,
            warm_ms: None,
            rss_bytes,
            first_error,
            signature,
        };
        let entry = build_ledger_entry(
            &crate_res,
            &RunMetrics { profile, loc, diagnostics: combined },
            self.args,
            "perses",
        );
        OracleVerdict {
            reproduced: entry.fail_kind.is_direct_failure(),
            cluster_id: entry.cluster_id,
            fail_kind: entry.fail_kind,
            valid_rust,
            elapsed_ms: entry.elapsed_ms,
            fuel_used: entry.fuel_used,
            peak_rss_kb: entry.peak_rss_kb,
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shrinks one cluster example using the caller's workspace, index cache, and ZIR allocator"
)]
fn shrink_cluster_example(
    spec: &CrateSpec,
    cluster: &BlastRadiusCluster,
    args: &Args,
    work_root: &Path,
    logs_dir: &Path,
    child_env: &[(&str, OsString)],
    sparse_index: &SparseIndexCache,
    alloc: blaze_own::Alloc<'_>,
) -> Result<PathBuf, String> {
    let shrink_dir = work_root.join(format!("shrink-{}", cluster.cluster_id));
    let project_dir = prepare_crate_workspace(
        spec,
        &shrink_dir,
        args.kind,
        Mode::Unpack,
        args.offline,
        sparse_index,
        args.harness.mirror_dir(),
    )?;
    let manifest_template = std::fs::read_to_string(project_dir.join("Cargo.toml"))
        .map_err(|e| format!("read Cargo.toml: {e}"))?;
    let files = collect_rust_files(&project_dir);
    let entry_file = if files.contains_key("src/lib.rs") {
        "src/lib.rs".to_owned()
    } else if files.contains_key("src/main.rs") {
        "src/main.rs".to_owned()
    } else {
        files.keys().next().cloned().ok_or_else(|| "no .rs files found in crate".to_owned())?
    };
    let active_deps = extract_manifest_dep_names(&manifest_template);
    let mut oracle =
        BlazeShrinkOracle { args, env: child_env, logs_dir, manifest_template, call_idx: 0 };
    let target = ShrinkTarget::new(
        cluster.cluster_id.clone(),
        args.harness.require_valid_rust && cluster.fail_kind_tag == "compile_err",
    );
    let report =
        perses::shrink_crate(&files, &entry_file, &active_deps, &target, &mut oracle, alloc);
    cleanup_crate_workspace(&shrink_dir);
    if !report.reproduced_originally {
        return Err(format!("could not reproduce cluster {} during shrink setup", cluster.cluster_id));
    }
    let meta = ReproHeaderMeta {
        original_crate: cluster.fastest_example.clone(),
        cluster_id: cluster.cluster_id.clone(),
        fail_layer: cluster.fail_layer.as_str().to_owned(),
        fail_kind_tag: cluster.fail_kind_tag.clone(),
        blast_radius: cluster.blast_radius,
        direct_failures: cluster.direct_failures.len(),
        transitive_blocked: cluster.transitive_blocked.len(),
    };
    let manifest_for_repro = filter_manifest_deps(&oracle.manifest_template, &report.active_deps);
    perses::write_minimized_repro(
        &args.harness.repro_dir,
        &report,
        &meta,
        Some(&manifest_for_repro),
    )
}

fn collect_rust_files(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    collect_rust_files_rec(root, root, 0, &mut out);
    out
}

fn collect_rust_files_rec(root: &Path, dir: &Path, depth: usize, out: &mut BTreeMap<String, String>) {
    if depth >= super::MAX_COPY_DEPTH {
        return;
    }
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_symlink() {
            continue;
        }
        let path = entry.path();
        if ft.is_dir() {
            let name = entry.file_name();
            if name == "target" || name == ".blaze" || name == ".git" {
                continue;
            }
            collect_rust_files_rec(root, &path, depth + 1, out);
        } else if ft.is_file()
            && path.extension().is_some_and(|ext| ext == "rs")
        {
            let Ok(rel) = path.strip_prefix(root) else { continue };
            let Ok(text) = std::fs::read_to_string(&path) else { continue };
            let Some(name) = rel.to_str() else { continue };
            if cfg!(unix) && name.contains('\\') {
                // Never reinterpret a literal backslash as a path separator.
                continue;
            }
            out.insert(name.replace('\\', "/"), text);
        }
    }
}

fn extract_manifest_dep_names(manifest: &str) -> Vec<String> {
    let mut deps = Vec::new();
    let mut in_deps = false;
    for raw in manifest.lines() {
        let trimmed = raw.trim();
        if trimmed.starts_with('[') {
            in_deps = trimmed == "[dependencies]";
            continue;
        }
        if let Some((key, _)) = trimmed.split_once('=').filter(|_| in_deps) {
            let name = key.trim().trim_matches('"');
            if !name.is_empty() && !name.starts_with('#') {
                deps.push(name.to_owned());
            }
        }
    }
    deps
}

fn filter_manifest_deps(manifest: &str, active_deps: &[String]) -> String {
    let active: BTreeSet<&str> = active_deps.iter().map(String::as_str).collect();
    let mut out = String::with_capacity(manifest.len());
    let mut in_deps = false;
    for raw in manifest.lines() {
        let trimmed = raw.trim();
        if trimmed.starts_with('[') {
            in_deps = trimmed == "[dependencies]";
            out.push_str(raw);
            out.push('\n');
            continue;
        }
        if let Some((key, _)) = trimmed.split_once('=').filter(|_| in_deps) {
            let name = key.trim().trim_matches('"');
            if !active.contains(name) {
                continue;
            }
        }
        out.push_str(raw);
        out.push('\n');
    }
    out
}

fn render_blast_radius_markdown(
    blaze_version: &str,
    target_layer: PassLayer,
    mode: &IterationMode,
    stats: scheduler::ScheduleStats,
    clusters: &[BlastRadiusCluster],
    total_wall_ms: u64,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Blaze 5K Corpus Blast-Radius Report\n");
    let _ = writeln!(out, "- **Blaze:** `{blaze_version}`");
    let _ = writeln!(out, "- **Iteration Mode:** `{mode:?}` · **Target Layer:** `{}`", target_layer.as_str());
    let _ = writeln!(
        out,
        "- **Schedule:** selected={} · skipped_passing={} · executed={} · passed={} · direct_failed={} · blocked_short_circuited={} · wall={} ms\n",
        stats.total_selected,
        stats.prior_passed_skipped,
        stats.executed,
        stats.passed,
        stats.direct_failed,
        stats.blocked_short_circuited,
        total_wall_ms,
    );
    if clusters.is_empty() {
        let _ = writeln!(out, "_Zero failures or perf/RSS anomalies._");
        return out;
    }
    let _ = writeln!(
        out,
        "| Rank | Cluster ID | Layer | Kind | Blast Radius | Direct | Blocked | Example | Repro | Signature |"
    );
    let _ = writeln!(out, "|---:|---|---|---|---:|---:|---:|---|---|---|");
    for c in clusters {
        let _ = writeln!(
            out,
            "| {} | `{}` | `{}` | `{}` | **{}** | {} | {} | `{}` | {} | `{}` |",
            c.rank,
            c.cluster_id,
            c.fail_layer.short_tag(),
            c.fail_kind_tag,
            c.blast_radius,
            c.direct_failures.len(),
            c.transitive_blocked.len(),
            escape_md_cell(&c.fastest_example),
            c.repro_path.as_deref().map(escape_md_cell).unwrap_or_else(|| "-".to_owned()),
            escape_md_cell(&c.signature),
        );
    }
    out
}

fn render_blast_radius_json(
    blaze_version: &str,
    target_layer: PassLayer,
    stats: scheduler::ScheduleStats,
    clusters: &[BlastRadiusCluster],
    entries: &BTreeMap<String, LedgerEntry>,
) -> String {
    let cluster_vals: Vec<_> = clusters
        .iter()
        .map(|c| {
            json::object([
                ("rank", json::of(&c.rank)),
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
