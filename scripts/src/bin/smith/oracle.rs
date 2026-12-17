//! Differential compiler oracle, parallel batch executor, 2-stage auto-shrinker
//! (`blaze-sim::ShrinkerIn` tape shrink -> upgraded `perses` 1-hop + ZIR HDD), and
//! `--add-canary` file appender.
//!
//! Zero `rustc` or `cargo` invocations (rule 1): compares Blaze's own execution & codegen tiers
//! (`JIT` vs `--aot-experimental` vs `--compile-all`, plus `check` for real-world slices).

use std::{
    collections::BTreeMap,
    ffi::OsString,
    fmt::Write as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_own::Alloc;
use blaze_script::{
    TempDir,
    child::{self, Ended},
    fan_out, read_text_lossy,
};

use super::{
    extract::{
        CanaryMeta, CanaryRung, ExtractedSlice, FailureClusterer, failure_cluster_id,
        format_canary_test, normalize_failure_signature,
    },
    generator::{EditionMode, SmithConfig, SmithProgram, generate_from_seed, shrink_tape},
    perses::{
        self, OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkReport, ShrinkTarget,
    },
};

/// One Blaze execution/compilation mode compared by the differential oracle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum RunMode {
    /// Default lazy JIT (`blaze run -q`).
    Jit,
    /// Standalone AOT native executable (`blaze build --aot-experimental -o ...` + execute).
    Aot,
    /// Eager parallel JIT compilation without AOT linking (`blaze build --compile-all -o ...` + execute).
    CompileAll,
    /// Front-end + typeck + borrowck only (`blaze check`), used for high-throughput slice sweeps.
    Check,
}

impl RunMode {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Jit => "jit",
            Self::Aot => "aot",
            Self::CompileAll => "compile-all",
            Self::Check => "check",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s {
            "jit" => Some(Self::Jit),
            "aot" | "aot-experimental" => Some(Self::Aot),
            "compile-all" | "compile_all" => Some(Self::CompileAll),
            "check" => Some(Self::Check),
            _ => None,
        }
    }
}

/// Configuration for subprocess Blaze invocations.
#[derive(Debug, Clone)]
pub(crate) struct OracleConfig {
    pub(crate) blaze: String,
    pub(crate) blaze_workers: usize,
    pub(crate) timeout: Duration,
    pub(crate) modes: Vec<RunMode>,
    pub(crate) edition: EditionMode,
    pub(crate) offline: bool,
}

/// Parsed runtime checksum & drop-count emitted by a `BlazeSmith` binary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RuntimeDigest {
    pub(crate) checksum_hex: u64,
    pub(crate) drops: u64,
}

/// Parses `BLAZESMITH_CHECKSUM=<hex16> DROPS=<n>` from program stdout.
pub(crate) fn parse_runtime_digest(stdout: &str) -> Option<RuntimeDigest> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("BLAZESMITH_CHECKSUM=") else {
            continue;
        };
        let mut parts = rest.split_whitespace();
        let hex_str = parts.next()?;
        let drops_part = parts.next()?.strip_prefix("DROPS=")?;
        let checksum_hex = u64::from_str_radix(hex_str, 16).ok()?;
        let drops = drops_part.parse::<u64>().ok()?;
        return Some(RuntimeDigest { checksum_hex, drops });
    }
    None
}

/// Outcome of running a single crate under one [`RunMode`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ModeOutcome {
    pub(crate) mode: RunMode,
    pub(crate) status: i32,
    pub(crate) timed_out: bool,
    pub(crate) wall_ms: u64,
    pub(crate) stdout: String,
    pub(crate) stderr: String,
    pub(crate) digest: Option<RuntimeDigest>,
}

/// Failure category produced by differential or single-mode evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SmithFailKind {
    Pass,
    Ice,
    Timeout,
    CompileError,
    RuntimeCrash,
    ChecksumDivergence,
    ModeStatusDivergence,
}

impl SmithFailKind {
    pub(crate) fn tag(&self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Ice => "ice",
            Self::Timeout => "timeout",
            Self::CompileError => "compile_err",
            Self::RuntimeCrash => "runtime_crash",
            Self::ChecksumDivergence => "checksum_divergence",
            Self::ModeStatusDivergence => "mode_divergence",
        }
    }

    pub(crate) fn is_failure(&self) -> bool {
        !matches!(self, Self::Pass)
    }
}

/// Aggregated differential verdict across all configured [`RunMode`]s for one program or slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DiffVerdict {
    pub(crate) kind: SmithFailKind,
    pub(crate) cluster_id: Option<String>,
    pub(crate) signature: Option<String>,
    pub(crate) detail: String,
    pub(crate) outcomes: Vec<ModeOutcome>,
}

/// Pure classifier comparing outcomes across modes (100% deterministic, unit-testable without
/// spawning subprocesses).
pub(crate) fn classify_outcomes(outcomes: &[ModeOutcome]) -> DiffVerdict {
    // 1. Any ICE / panic / signal crash in compiler or runtime takes highest priority.
    for out in outcomes {
        let combined = format!("{}\n{}", out.stderr, out.stdout);
        if is_ice_or_signal(&combined, out.status) {
            let detail = format!("mode={} status={}: {}", out.mode.as_str(), out.status, combined);
            let cluster_id = failure_cluster_id(SmithFailKind::Ice.tag(), &detail);
            let signature = normalize_failure_signature(SmithFailKind::Ice.tag(), &detail);
            return DiffVerdict {
                kind: SmithFailKind::Ice,
                cluster_id: Some(cluster_id),
                signature: Some(signature),
                detail,
                outcomes: outcomes.to_vec(),
            };
        }
    }

    // 2. Any timeout / hang.
    for out in outcomes {
        if out.timed_out {
            let detail = format!("timeout in mode={} after {}ms", out.mode.as_str(), out.wall_ms);
            let cluster_id = failure_cluster_id(SmithFailKind::Timeout.tag(), &detail);
            let signature = normalize_failure_signature(SmithFailKind::Timeout.tag(), &detail);
            return DiffVerdict {
                kind: SmithFailKind::Timeout,
                cluster_id: Some(cluster_id),
                signature: Some(signature),
                detail,
                outcomes: outcomes.to_vec(),
            };
        }
    }

    // 3. Differential mode status divergence (e.g., JIT passed while AOT or compile-all failed).
    let any_ok = outcomes.iter().any(|o| o.status == 0);
    let first_failure = outcomes.iter().find(|o| o.status != 0);
    if let (true, Some(failed)) = (any_ok, first_failure) {
        let mut detail = String::from("MODE_DIVERGENCE:");
        for out in outcomes {
            drop(write!(detail, " {}={}", out.mode.as_str(), out.status));
        }
        drop(write!(detail, "\n{}", failed.stderr));
        let kind = SmithFailKind::ModeStatusDivergence;
        let cluster_id = failure_cluster_id(kind.tag(), &detail);
        let signature = normalize_failure_signature(kind.tag(), &detail);
        return DiffVerdict {
            kind,
            cluster_id: Some(cluster_id),
            signature: Some(signature),
            detail,
            outcomes: outcomes.to_vec(),
        };
    }

    // 4. All modes failed -> classify as compile error vs runtime crash.
    if let Some(first) = first_failure {
        let combined = format!("{}\n{}", first.stderr, first.stdout);
        let kind = if combined.contains("error[")
            || combined.contains("error:")
            || combined.contains("refused:")
        {
            SmithFailKind::CompileError
        } else {
            SmithFailKind::RuntimeCrash
        };
        let cluster_id = failure_cluster_id(kind.tag(), &combined);
        let signature = normalize_failure_signature(kind.tag(), &combined);
        return DiffVerdict {
            kind,
            cluster_id: Some(cluster_id),
            signature: Some(signature),
            detail: combined,
            outcomes: outcomes.to_vec(),
        };
    }

    // 5. All modes exited 0 -> compare `BLAZESMITH_CHECKSUM` + `DROPS` across all execution modes!
    let mut digests = outcomes.iter().filter_map(|o| o.digest.map(|d| (o.mode, d)));
    if let Some((base_mode, base_digest)) = digests.next() {
        for (other_mode, other_digest) in digests {
            if other_digest != base_digest {
                // Keep line 1 free of volatile hex/drop values so Stage-1/Stage-2 shrinking and
                // signature clustering preserve the exact same `cluster_id` as unrelated code drops.
                let detail = format!(
                    "CHECKSUM_DIVERGENCE: {} vs {}\n{}={:016x}/drops={} vs {}={:016x}/drops={}",
                    base_mode.as_str(),
                    other_mode.as_str(),
                    base_mode.as_str(),
                    base_digest.checksum_hex,
                    base_digest.drops,
                    other_mode.as_str(),
                    other_digest.checksum_hex,
                    other_digest.drops,
                );
                let kind = SmithFailKind::ChecksumDivergence;
                let cluster_id = failure_cluster_id(kind.tag(), &detail);
                let signature = normalize_failure_signature(kind.tag(), &detail);
                return DiffVerdict {
                    kind,
                    cluster_id: Some(cluster_id),
                    signature: Some(signature),
                    detail,
                    outcomes: outcomes.to_vec(),
                };
            }
        }
    }

    DiffVerdict {
        kind: SmithFailKind::Pass,
        cluster_id: None,
        signature: None,
        detail: String::new(),
        outcomes: outcomes.to_vec(),
    }
}

fn is_ice_or_signal(combined: &str, status: i32) -> bool {
    status < 0
        || status >= 128
        || combined.contains("panicked at")
        || combined.contains("internal compiler error")
        || combined.contains("SIGSEGV")
        || combined.contains("SIGABRT")
        || combined.contains("SIGBUS")
        || combined.contains("fatal runtime error")
}

/// Builds a deterministic host environment slice preserving `HOME`, `PATH`, and `BLAZE_HOME`
/// (rule 105: never bypass `~/.blaze/store` with a scratch `/tmp` `BLAZE_HOME`).
pub(crate) fn inherited_blaze_env() -> Vec<(String, OsString)> {
    let mut env = Vec::new();
    for key in ["HOME", "PATH", "BLAZE_HOME", "USER", "TMPDIR", "TERM"] {
        if let Some(val) = std::env::var_os(key) {
            env.push((key.to_owned(), val));
        }
    }
    env
}

fn env_as_refs(env: &[(String, OsString)]) -> Vec<(&str, OsString)> {
    env.iter().map(|(k, v)| (k.as_str(), v.clone())).collect()
}

/// Runs one Rust source string through all configured Blaze modes in an isolated temp project.
pub(crate) fn evaluate_source(
    source: &str,
    pkg_name: &str,
    cfg: &OracleConfig,
    env: &[(String, OsString)],
    generated: bool,
) -> DiffVerdict {
    let tmp = match TempDir::new("blaze-smith-case-") {
        Ok(tmp) => tmp,
        Err(err) => return DiffVerdict {
            kind: SmithFailKind::RuntimeCrash,
            cluster_id: Some("runtime_crash-tmpdir".to_owned()),
            signature: Some("failed to create temp dir".to_owned()),
            detail: format!("failed to create temp dir: {err}"),
            outcomes: Vec::new(),
        },
    };

    let manifest = format!(
        "[package]\nname = \"{pkg_name}\"\nversion = \"0.1.0\"\nedition = \"{}\"\n",
        cfg.edition.as_str()
    );
    let src_dir = tmp.path().join("src");
    if let Err(err) = std::fs::create_dir_all(&src_dir)
        .and_then(|()| std::fs::write(tmp.path().join("Cargo.toml"), manifest))
        .and_then(|()| std::fs::write(src_dir.join("main.rs"), source))
    {
        return DiffVerdict {
            kind: SmithFailKind::RuntimeCrash,
            cluster_id: Some("runtime_crash-write".to_owned()),
            signature: Some("failed to write temp crate".to_owned()),
            detail: format!("failed to write temp crate {}: {err}", tmp.path().display()),
            outcomes: Vec::new(),
        };
    }

    let env_refs = env_as_refs(env);
    let mut outcomes = Vec::with_capacity(cfg.modes.len());
    for &mode in &cfg.modes {
        let out = run_single_mode(tmp.path(), pkg_name, mode, cfg, &env_refs);
        outcomes.push(out);
    }
    let verdict = classify_outcomes(&outcomes);
    let expects_digest = outcomes.iter().any(|o| o.digest.is_some())
        || (cfg.edition == EditionMode::Rust2024 && generated);
    if !verdict.kind.is_failure() && expects_digest {
        if let Some(missing) = outcomes.iter().find(|o| o.mode != RunMode::Check && o.digest.is_none()) {
            let detail = format!("missing runtime checksum in mode={}", missing.mode.as_str());
            let kind = SmithFailKind::ChecksumDivergence;
            return DiffVerdict {
                cluster_id: Some(failure_cluster_id(kind.tag(), &detail)),
                signature: Some(normalize_failure_signature(kind.tag(), &detail)),
                kind,
                detail,
                outcomes,
            };
        }
    }
    verdict
}

fn run_single_mode(
    project_dir: &Path,
    pkg_name: &str,
    mode: RunMode,
    cfg: &OracleConfig,
    env: &[(&str, OsString)],
) -> ModeOutcome {
    let workers = cfg.blaze_workers.to_string();
    let log_build = project_dir.join(format!("log-{}", mode.as_str()));

    match mode {
        RunMode::Check => {
            let mut argv =
                vec![cfg.blaze.clone(), "check".to_owned(), "--workers".to_owned(), workers];
            if cfg.offline {
                argv.push("--offline".to_owned());
            }
            run_logged_argv(&argv, project_dir, env, &log_build, cfg.timeout, mode)
        }
        RunMode::Jit => {
            let mut argv = vec![
                cfg.blaze.clone(),
                "run".to_owned(),
                "-q".to_owned(),
                "--workers".to_owned(),
                workers,
            ];
            if cfg.offline {
                argv.push("--offline".to_owned());
            }
            run_logged_argv(&argv, project_dir, env, &log_build, cfg.timeout, mode)
        }
        RunMode::Aot | RunMode::CompileAll => {
            let out_bin = project_dir.join(format!("{pkg_name}-{}", mode.as_str()));
            let flag = match mode {
                RunMode::Aot => "--aot-experimental",
                RunMode::CompileAll => "--compile-all",
                RunMode::Jit | RunMode::Check => "",
            };
            let mut argv = vec![
                cfg.blaze.clone(),
                "build".to_owned(),
                flag.to_owned(),
                "-o".to_owned(),
                out_bin.display().to_string(),
                "--workers".to_owned(),
                workers,
            ];
            if cfg.offline {
                argv.push("--offline".to_owned());
            }
            let build_res =
                run_logged_argv(&argv, project_dir, env, &log_build, cfg.timeout, mode);
            if build_res.status != 0 || build_res.timed_out {
                return build_res;
            }
            let log_exec = project_dir.join(format!("exec-{}", mode.as_str()));
            let exec_argv = vec![out_bin.display().to_string()];
            let mut exec_res =
                run_logged_argv(&exec_argv, project_dir, env, &log_exec, cfg.timeout, mode);
            exec_res.wall_ms = exec_res.wall_ms.saturating_add(build_res.wall_ms);
            exec_res
        }
    }
}

fn run_logged_argv(
    argv: &[String],
    cwd: &Path,
    env: &[(&str, OsString)],
    log_stem: &Path,
    timeout: Duration,
    mode: RunMode,
) -> ModeOutcome {
    let ended = child::run_logged(argv, cwd, env, log_stem, timeout);
    let mut ended = ended;
    let mut read_log = |ext: &str| {
        let path = log_stem.with_extension(ext);
        match read_text_lossy(&path) {
            Ok(text) => text,
            Err(err) => {
                let msg = format!("read {}: {err}", path.display());
                ended = Err(match &ended {
                    Err(previous) => format!("{previous}\n{msg}"),
                    Ok(_) => msg,
                });
                String::new()
            }
        }
    };
    let stdout = read_log("out");
    let stderr = read_log("err");
    let digest = parse_runtime_digest(&stdout);
    match ended {
        Ok(Ended::Exited(m)) => ModeOutcome {
            mode,
            status: m.status,
            timed_out: false,
            wall_ms: m.wall_ns / 1_000_000,
            stdout,
            stderr,
            digest,
        },
        Ok(Ended::TimedOut { after }) => ModeOutcome {
            mode,
            status: 124,
            timed_out: true,
            wall_ms: u64::try_from(after.as_millis()).unwrap_or(u64::MAX),
            stdout,
            stderr,
            digest,
        },
        Err(msg) => ModeOutcome {
            mode,
            status: 127,
            timed_out: false,
            wall_ms: 0,
            stdout,
            stderr: if stderr.is_empty() { msg } else { format!("{stderr}\n{msg}") },
            digest,
        },
    }
}

/// Production [`ShrinkOracle`] adapter connecting our differential Blaze oracle straight into
/// the upgraded `perses` 1-hop + ZIR HDD shrinker!
pub(crate) struct DifferentialShrinkOracle<'a> {
    pub(crate) cfg: &'a OracleConfig,
    pub(crate) env: &'a [(String, OsString)],
    pub(crate) pkg_name: &'a str,
}

impl ShrinkOracle for DifferentialShrinkOracle<'_> {
    type FailKind = SmithFailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        _active_deps: &[String],
    ) -> OracleVerdict<SmithFailKind> {
        let src = files
            .get("src/main.rs")
            .or_else(|| files.get("src/lib.rs"))
            .or_else(|| files.values().next())
            .map_or("", String::as_str);
        // Keep the checksum obligation while the shrink candidate still prints it.
        let verdict = evaluate_source(
            src, self.pkg_name, self.cfg, self.env, src.contains("BLAZESMITH_CHECKSUM="),
        );
        let wall_ms = verdict.outcomes.iter().map(|o| o.wall_ms).fold(0u64, u64::saturating_add);
        OracleVerdict {
            reproduced: verdict.kind.is_failure(),
            cluster_id: verdict.cluster_id,
            fail_kind: verdict.kind,
            valid_rust: Some(true),
            elapsed_ms: wall_ms,
            fuel_used: 0,
            peak_rss_kb: 0,
        }
    }
}

/// Result of one fuzzing seed run.
#[derive(Debug, Clone)]
pub(crate) struct FuzzSeedResult {
    pub(crate) seed: u64,
    pub(crate) program: SmithProgram,
    pub(crate) verdict: DiffVerdict,
}

/// Summary of a parallel `BlazeSmith` differential fuzzing campaign.
#[derive(Debug)]
pub(crate) struct FuzzCampaignReport {
    pub(crate) seeds_run: usize,
    pub(crate) passed: usize,
    pub(crate) failed: usize,
    pub(crate) clusterer: FailureClusterer,
    pub(crate) minimized_repros: Vec<(String, PathBuf)>,
    pub(crate) canary_snippets: Vec<String>,
}

/// Runs `count` `BlazeSmith` seeds starting at `start_seed` in parallel across `jobs` threads,
/// deduplicating failures by normalized root signature, and optionally running the 2-stage
/// auto-shrinker (Stage 1: `blaze-sim::ShrinkerIn` tape shrink -> Stage 2: upgraded `perses`)
/// + `--add-canary` export.
pub(crate) fn run_fuzz_campaign(
    start_seed: u64,
    count: usize,
    jobs: usize,
    smith_cfg: &SmithConfig,
    oracle_cfg: &OracleConfig,
    do_shrink: bool,
    repro_dir: Option<&Path>,
    add_canary_path: Option<&Path>,
    alloc: Alloc<'_>,
) -> Result<FuzzCampaignReport, String> {
    let env = inherited_blaze_env();
    // fan_out also allocates an ordered result slot for each seed.
    std::alloc::Layout::array::<Option<FuzzSeedResult>>(count)
        .map_err(|e| format!("invalid --count {count} for ordered fuzz results: {e}"))?;
    let mut results: Vec<FuzzSeedResult> = Vec::new();
    results.try_reserve_exact(count)
        .map_err(|e| format!("reserve {count} fuzz results: {e}"))?;
    let mut seeds: Vec<u64> = Vec::new();
    seeds.try_reserve_exact(count)
        .map_err(|e| format!("reserve {count} seeds: {e}"))?;
    let seed_count = u64::try_from(count).map_err(|e| format!("invalid --count {count}: {e}"))?;
    seeds.extend((0..seed_count).map(|i| start_seed.wrapping_add(i)));

    fan_out(
        jobs.max(1),
        &seeds,
        |&seed| {
            let (program, _rec) = generate_from_seed(seed, smith_cfg);
            let pkg = format!("smith_s{seed}");
            let verdict = evaluate_source(&program.source, &pkg, oracle_cfg, &env, true);
            FuzzSeedResult { seed, program, verdict }
        },
        |res| results.push(res),
    );

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut clusterer = FailureClusterer::new();
    let mut first_seed_for_cluster: BTreeMap<String, u64> = BTreeMap::new();

    for res in &results {
        if res.verdict.kind.is_failure() {
            failed += 1;
            let label = format!("seed={}", res.seed);
            let (cid, is_new) = clusterer.record(
                res.verdict.kind.tag(),
                &res.verdict.detail,
                &label,
                &res.program.source,
            );
            if is_new {
                first_seed_for_cluster.insert(cid, res.seed);
            }
        } else {
            passed += 1;
        }
    }

    let mut minimized_repros = Vec::new();
    let mut canary_snippets = Vec::new();

    if do_shrink {
        for cluster in clusterer.ranked() {
            let Some(&seed) = first_seed_for_cluster.get(&cluster.cluster_id) else {
                continue;
            };
            let (_orig_prog, initial_record) = generate_from_seed(seed, smith_cfg);
            let target_cid = cluster.cluster_id.clone();

            // Stage 1: `blaze-sim::ShrinkerIn` tape shrinking (deletes unused feature spans!).
            let tape_shrunk = shrink_tape(seed, &initial_record, smith_cfg, 64, alloc, |cand| {
                let v = evaluate_source(&cand.source, "smith_tshrink", oracle_cfg, &env, true);
                v.kind.is_failure() && v.cluster_id.as_deref() == Some(target_cid.as_str())
            });

            // Stage 2: Upgraded `perses` 1-hop + ZIR HDD + Pass 3c syntax-aware reduction.
            let mut shrink_oracle = DifferentialShrinkOracle {
                cfg: oracle_cfg,
                env: &env,
                pkg_name: "smith_pshrink",
            };
            let mut target = ShrinkTarget::new(target_cid.clone(), false);
            target.extensions = smith_cfg.edition.zir_extensions();
            let report =
                perses::shrink_single_file(&tape_shrunk.program.source, &target, &mut shrink_oracle, alloc);

            if !report.reproduced_originally {
                return Err(format!("failed to reproduce {target_cid} for seed {seed}"));
            }
            if let Some(dir) = repro_dir {
                let meta = ReproHeaderMeta {
                    original_crate: format!("blazesmith:seed={seed}"),
                    cluster_id: target_cid.clone(),
                    fail_layer: "differential".to_owned(),
                    fail_kind_tag: cluster.kind_tag.clone(),
                    blast_radius: cluster.hits,
                    direct_failures: cluster.hits,
                    transitive_blocked: 0,
                };
                let saved = perses::write_minimized_repro(dir, &report, &meta, None)?;
                minimized_repros.push((target_cid.clone(), saved));
            }

            let canary = format_canary_test(
                &report.source,
                &CanaryMeta {
                    test_name: format!("smith_{target_cid}"),
                    origin: format!("blazesmith seed={seed} ({})", smith_cfg.edition.as_str()),
                    signature: cluster.signature.clone(),
                    rung: match smith_cfg.edition {
                        EditionMode::Rust2024 => CanaryRung::Std,
                        EditionMode::Blaze202611 => CanaryRung::Blaze2040,
                    },
                    expected_exit: 0,
                },
            );
            if let Some(canary_path) = add_canary_path {
                append_canary_to_file(canary_path, &canary)?;
            }
            canary_snippets.push(canary);
        }
    }

    Ok(FuzzCampaignReport {
        seeds_run: count,
        passed,
        failed,
        clusterer,
        minimized_repros,
        canary_snippets,
    })
}

/// Summary of running extracted real-world leaf/1-hop slices in parallel batches.
#[derive(Debug)]
pub(crate) struct SliceBatchReport {
    pub(crate) total_slices: usize,
    pub(crate) passed: usize,
    pub(crate) failed: usize,
    pub(crate) clusterer: FailureClusterer,
}

/// Runs `slices` in parallel batches across `jobs` threads, deduplicating all failures by
/// normalized root panic/error signature.
pub(crate) fn run_slice_batch(
    slices: &[ExtractedSlice],
    jobs: usize,
    oracle_cfg: &OracleConfig,
) -> SliceBatchReport {
    let env = inherited_blaze_env();
    let indexed: Vec<(usize, &ExtractedSlice)> = slices.iter().enumerate().collect();
    let mut outcomes = Vec::with_capacity(slices.len());

    fan_out(
        jobs.max(1),
        &indexed,
        |&(idx, slice)| {
            let pkg = format!("slice_{idx}");
            let verdict = evaluate_source(&slice.source, &pkg, oracle_cfg, &env, false);
            (slice, verdict)
        },
        |res| outcomes.push(res),
    );

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut clusterer = FailureClusterer::new();
    for (slice, verdict) in outcomes {
        if verdict.kind.is_failure() {
            failed += 1;
            let label = format!("{}::{}", slice.source_file, slice.target_fn);
            clusterer.record(verdict.kind.tag(), &verdict.detail, &label, &slice.source);
        } else {
            passed += 1;
        }
    }

    SliceBatchReport {
        total_slices: slices.len(),
        passed,
        failed,
        clusterer,
    }
}

/// Runs the standalone upgraded `perses` minimizer (Pass 0 1-hop -> Pass 1–4 + Pass 3c) on one
/// `.rs` source file against our Blaze oracle.
pub(crate) fn minimize_standalone_file(
    source: &str,
    target_item: Option<String>,
    signature_override: Option<String>,
    oracle_cfg: &OracleConfig,
    alloc: Alloc<'_>,
) -> Result<(ShrinkReport<SmithFailKind>, String), String> {
    let env = inherited_blaze_env();
    let initial = evaluate_source(
        source, "smith_min_init", oracle_cfg, &env, source.contains("BLAZESMITH_CHECKSUM="),
    );
    if !initial.kind.is_failure() {
        return Err("input source did not fail under the configured Blaze oracle modes".to_owned());
    }
    let cluster_id = signature_override
        .or(initial.cluster_id)
        .unwrap_or_else(|| "unknown-failure".to_owned());
    let mut oracle =
        DifferentialShrinkOracle { cfg: oracle_cfg, env: &env, pkg_name: "smith_min_cand" };
    let mut target = ShrinkTarget::new(cluster_id, false);
    target.target_item = target_item;
    target.extensions = oracle_cfg.edition.zir_extensions();
    let mut files = BTreeMap::new();
    files.insert("src/main.rs".to_owned(), source.to_owned());
    let report = perses::shrink_crate(&files, "src/main.rs", &[], &target, &mut oracle, alloc);
    if !report.reproduced_originally {
        return Err(format!("failed to reproduce {}", report.cluster_id));
    }
    let sig = initial.signature.unwrap_or_else(|| report.cluster_id.clone());
    Ok((report, sig))
}

/// Appends a formatted `--add-canary` regression test to `canary_path` (e.g.,
/// `crates/blaze-ladder/tests/canary_ladder.rs`) if a test with the same name is not already present.
pub(crate) fn append_canary_to_file(canary_path: &Path, snippet: &str) -> Result<bool, String> {
    let parent = canary_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent)
        .map_err(|e| format!("create canary parent dir {}: {e}", parent.display()))?;
    let _guard = super::lock::directory(parent)
        .map_err(|e| format!("lock canary directory {}: {e}", parent.display()))?;
    let mut existing = match std::fs::read_to_string(canary_path) {
        Ok(text) => text,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(err) => return Err(format!("read canary file {}: {err}", canary_path.display())),
    };
    let header = snippet.lines().find(|l| l.starts_with("fn "))
        .ok_or_else(|| "missing canary function header".to_owned())?;
    if existing.lines().any(|line| line.trim() == header) {
        return Ok(false);
    }
    existing.push('\n');
    existing.push_str(snippet);
    existing.push('\n');
    super::atomic::write(canary_path, existing.as_bytes())
        .map_err(|e| format!("publish canary test to {}: {e}", canary_path.display()))?;
    Ok(true)
}
