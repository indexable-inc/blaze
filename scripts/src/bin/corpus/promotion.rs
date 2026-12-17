//! Check and build share stripped sources. Tests get a fresh upstream workspace.

use std::{
    ffi::OsString,
    path::Path,
    time::{Duration, Instant},
};

use super::{
    Args, CrateResult, CrateSpec, Kind, Mode, SparseIndexCache, Status, classify_status, crate_ident,
    driver::{self, RunMetrics},
    extract_first_error,
    ledger::{self, FailKind, PassLayer, ProfileMetrics, PromotionOutcome, PromotionStage},
    normalize_signature, run_within,
    watchdog::{WatchedEnded, run_crate_watched},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PromotionState {
    Running(PromotionStage),
    Finished(PromotionOutcome),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StageVerdict {
    Passed,
    Failed,
    Timeout,
    StallHang,
    UpstreamEnvFail,
}

pub(crate) fn advance_promotion(state: PromotionState, verdict: StageVerdict) -> PromotionState {
    use PromotionStage::{L1Check, L2Build, L3Test};
    use PromotionState::{Finished, Running};

    let Running(stage) = state else { return state };
    match verdict {
        StageVerdict::Passed => match stage {
            L1Check => Running(L2Build),
            L2Build => Running(L3Test),
            L3Test => Finished(PromotionOutcome::PassedAll),
        },
        StageVerdict::Failed => Finished(match stage {
            L1Check => PromotionOutcome::CheckFail,
            L2Build => PromotionOutcome::BuildFail,
            L3Test => PromotionOutcome::TestFail,
        }),
        StageVerdict::Timeout => Finished(PromotionOutcome::Timeout),
        StageVerdict::StallHang => Finished(PromotionOutcome::StallHang),
        StageVerdict::UpstreamEnvFail => Finished(PromotionOutcome::UpstreamEnvFail),
    }
}

fn command(blaze_bin: &str, stage: PromotionStage, workers: usize, offline: bool) -> Vec<String> {
    let mut argv = vec![
        blaze_bin.to_owned(),
        stage.as_str().to_owned(),
        "--workers".to_owned(),
        workers.to_string(),
    ];
    if offline {
        argv.push("--offline".to_owned());
    }
    argv
}

pub(super) const HERMETIC_TEST_FLAGS: [&str; 8] =
    ["--fail-fast", "--", "--skip", "network", "--skip", "online", "--skip", "internet"];

pub(crate) fn build_hermetic_test_args(
    blaze_bin: &str,
    workers: usize,
    offline: bool,
    has_lib: bool,
    hermetic_tests: bool,
) -> Vec<String> {
    let mut argv = command(blaze_bin, PromotionStage::L3Test, workers, offline);
    if hermetic_tests {
        if has_lib {
            argv.push("--lib".to_owned());
        }
        argv.extend(HERMETIC_TEST_FLAGS.map(str::to_owned));
    }
    argv
}

fn has_library_target(project: &Path) -> Result<bool, String> {
    use blaze_script::toml;

    let manifest = project.join("Cargo.toml");
    let text = std::fs::read_to_string(&manifest)
        .map_err(|e| format!("read {}: {e}", manifest.display()))?;
    let doc = toml::parse(&text)
        .map_err(|e| format!("parse {}: {}", manifest.display(), e.display(&text)))?;
    let lib = doc.get("lib");
    let autolib = doc.get("package").and_then(|p| p.get("autolib")).and_then(toml::Value::as_bool);
    if lib.is_none() && autolib == Some(false) {
        return Ok(false);
    }
    let path = lib
        .and_then(|target| target.get("path"))
        .and_then(toml::Value::as_str)
        .unwrap_or("src/lib.rs");
    let source = project.join(path);
    match std::fs::metadata(&source) {
        Ok(meta) => Ok(meta.is_file()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("inspect library target {}: {e}", source.display())),
    }
}

fn package_header(line: &str) -> bool {
    line.strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .is_some_and(|key| key.trim().trim_matches(['"', '\'']) == "package")
}

pub(super) fn manifest_edition(manifest: &str) -> Option<&str> {
    let mut package = false;
    for line in manifest.lines() {
        let line = line.split_once('#').map_or(line, |(content, _)| content).trim();
        if line.starts_with('[') {
            package = package_header(line);
        } else if package
            && let Some((key, value)) = line.split_once('=')
            && key.trim().trim_matches(['"', '\'']) == "edition"
        {
            return Some(value.trim().trim_matches(['"', '\'']));
        }
    }
    None
}

// Only model implicit Cargo targets. A bare compiler cannot reproduce arbitrary
// target names, paths, features, dependency artifacts or build-script outputs.
fn reference_package(manifest: &str) -> Option<(&str, &str)> {
    let mut lines = manifest
        .lines()
        .map(|line| line.split_once('#').map_or(line, |(text, _)| text).trim())
        .filter(|line| !line.is_empty());
    if !package_header(lines.next()?) {
        return None;
    }
    let mut name = None;
    let mut version = "0.0.0";
    for line in lines {
        // This also declines every additional table, including [lib] and [[bin]].
        let (key, value) = line.split_once('=')?;
        let key = key.trim().trim_matches(['"', '\'']);
        if !super::valid_crate_name(key) {
            return None;
        }
        let raw = value.trim().trim_matches(['"', '\'']);
        if key == "name" {
            if !super::valid_crate_name(raw) {
                return None;
            }
            name = Some(raw);
        } else if key == "version" {
            if !super::valid_registry_token(raw) {
                return None;
            }
            version = raw;
        } else if matches!(key, "autolib" | "autobins" | "proc-macro" | "proc_macro")
            || (key == "build" && value.trim() != "false")
        {
            return None;
        }
    }
    Some((name?, version))
}

fn reference_rejects(
    compiler: &Path,
    project: &Path,
    stage: PromotionStage,
) -> Result<bool, String> {
    let manifest = std::fs::read_to_string(project.join("Cargo.toml"))
        .map_err(|e| format!("read reference manifest in {}: {e}", project.display()))?;
    let Some((package, version)) = reference_package(&manifest) else {
        return Ok(false);
    };
    if ["build.rs", "src/bin", "tests", "examples", "benches"]
        .iter()
        .any(|path| project.join(path).exists())
    {
        return Ok(false);
    }
    let has_lib = project.join("src/lib.rs").is_file();
    let has_main = project.join("src/main.rs").is_file();
    let (entry, target) = match (has_lib, has_main) {
        (true, false) => ("src/lib.rs", "lib"),
        (false, true) => ("src/main.rs", "bin"),
        (true, true) | (false, false) => return Ok(false),
    };
    let edition = manifest_edition(&manifest).unwrap_or("2015");
    if !matches!(edition, "2015" | "2018" | "2021" | "2024") {
        return Ok(false);
    }
    let compiler = compiler.to_str().ok_or_else(|| format!("non-UTF8 compiler {compiler:?}"))?;
    let name = crate_ident(package);
    let pkg_name = format!("CARGO_PKG_NAME={package}");
    let pkg_version = format!("CARGO_PKG_VERSION={version}");
    let mut argv = vec![
        "/usr/bin/env", pkg_name.as_str(), pkg_version.as_str(), compiler,
        "--edition", edition, "--crate-name", name.as_str(), "--crate-type", target,
    ];
    if stage == PromotionStage::L3Test {
        argv.push("--test");
    }
    let scratch = super::TempDir::new("corpus-reference-")
        .map_err(|e| format!("create reference compiler output directory: {e}"))?;
    let output_dir = scratch
        .path()
        .to_str()
        .ok_or_else(|| format!("non-UTF8 reference output directory {:?}", scratch.path()))?;
    argv.extend(["--emit=metadata", "--out-dir", output_dir, "--", entry]);
    let output = run_within(&argv, project, Duration::from_secs(15))?
        .ok_or_else(|| format!("reference compiler {compiler} timed out"))?;
    let stderr = output.err();
    if matches!(output.status, 126 | 127) {
        return Err(format!("launch reference compiler {compiler}: {stderr}"));
    }
    Ok(output.status == 1
        && !stderr.contains("environment variable `CARGO_")
        && !stderr.contains("invalid value for `--edition`"))
}

// Preserve the full transcript for reporting. Only the current stage can supply
// a primary error or dependency span for classification.
fn record_stage(
    metrics: &mut RunMetrics,
    stage: PromotionStage,
    profile: ProfileMetrics,
    diagnostics: &str,
    exit_code: i32,
) {
    let (fuel, exhausted) = ledger::parse_fuel_metrics(diagnostics, exit_code);
    metrics.fuel_used = metrics.fuel_used.max(fuel);
    metrics.fuel_exhausted |= exhausted;
    metrics.diagnostics.push_str(&format!("--- {} ---\n", stage.as_str()));
    metrics.diagnostics.push_str(diagnostics);
    if !diagnostics.ends_with('\n') {
        metrics.diagnostics.push('\n');
    }
    let total = &mut metrics.profile;
    total.peak_rss_kb = total.peak_rss_kb.max(profile.peak_rss_kb);
    if total.slowest_phase.is_none() || profile.slowest_phase_ms > total.slowest_phase_ms {
        total.slowest_phase = profile.slowest_phase;
        total.slowest_phase_ms = profile.slowest_phase_ms;
    }
    for (phase, elapsed) in profile.phase_ms {
        let peak = total.phase_ms.entry(phase).or_default();
        *peak = (*peak).max(elapsed);
    }
}

pub(super) fn preparation_failure(
    spec: &CrateSpec,
    args: &Args,
    error: String,
    wall_ms: u64,
    mut metrics: RunMetrics,
) -> (CrateResult, RunMetrics) {
    let first_error = super::truncate_chars(
        &super::collapse_whitespace(&error),
        super::MAX_FIRST_ERROR_CHARS,
    );
    metrics.diagnostics.push_str(&error);
    metrics.stage_diagnostics = Some(error);
    metrics.failure = Some(FailKind::FetchError { reason: first_error.clone() });
    let result = CrateResult {
        fail_kind: None,
        stages: None,
        checkpoint: None,
        name: spec.name.clone(),
        version: spec.version.clone(),
        status: Status::FetchErr,
        exit_code: -1,
        wall_ms,
        warm_ms: None,
        rss_bytes: metrics.profile.peak_rss_kb.saturating_mul(1024),
        signature: normalize_signature(Status::FetchErr, -1, &first_error, args.timeout_secs),
        first_error,
    };
    (result, metrics)
}

pub(crate) fn run_prepared(
    spec: &CrateSpec,
    args: &Args,
    project: &Path,
    env: &[(&str, OsString)],
    log: &Path,
    registry: Option<(&Path, &SparseIndexCache)>,
) -> (CrateResult, RunMetrics) {
    let last = PromotionStage::parse(driver::blaze_subcommand(args))
        .unwrap_or_else(|| super::fail(super::SCRIPT, "invalid promotion target"));
    let mut stage = if args.harness.promote { PromotionStage::L1Check } else { last };
    let mut metrics =
        RunMetrics { loc: ledger::count_crate_rust_loc(project), ..RunMetrics::default() };
    let mut wall_ms = 0_u64;
    let mut rss_bytes = 0_u64;
    loop {
        metrics.stage = Some(stage);
        let test_project;
        let project = if stage == PromotionStage::L3Test
            && args.harness.promote
            && args.mode != Mode::Wrapper
            && let Some((work, index)) = registry
        {
            // Reuse the first download when neither a mirror nor a cached archive supplied it.
            let mut upstream = spec.clone();
            if upstream.tarball.is_none() {
                upstream.tarball = Some(
                    work.join("initial").join(format!("{}-{}.crate", spec.name, spec.version)),
                );
            }
            let started = Instant::now();
            test_project = match super::prepare_crate_workspace(
                &upstream, &work.join("test"), Kind::Test, args.mode, args.offline, index,
                args.harness.mirror_dir(),
            ) {
                Ok(path) => path,
                Err(error) => {
                    let elapsed = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                    return preparation_failure(
                        spec, args, error, wall_ms.saturating_add(elapsed), metrics,
                    );
                }
            };
            metrics.loc = ledger::count_crate_rust_loc(&test_project);
            test_project.as_path()
        } else {
            project
        };
        let argv = match stage {
            PromotionStage::L1Check | PromotionStage::L2Build => {
                command(&args.blaze, stage, args.blaze_workers, args.offline)
            }
            PromotionStage::L3Test => {
                let hermetic = args.harness.hermetic_tests;
                let has_lib = if hermetic {
                    match has_library_target(project) {
                        Ok(found) => found,
                        Err(error) => return preparation_failure(spec, args, error, wall_ms, metrics),
                    }
                } else {
                    false
                };
                build_hermetic_test_args(
                    &args.blaze, args.blaze_workers, args.offline, has_lib, hermetic,
                )
            }
        };
        let started = Instant::now();
        let (ended, mut diagnostics) = run_crate_watched(
            &argv,
            project,
            env,
            log,
            args.harness.budgets.timeout_ms,
            args.harness.stall_secs,
        );
        let mut profile_note = None;
        let (ended, profile) = match (ended, driver::try_read_profile(project)) {
            (ended, Ok(profile)) => (ended, profile),
            (Ok(ended @ (WatchedEnded::Stalled { .. } | WatchedEnded::CeilingTimedOut { .. })), Err(error)) => {
                let note = format!("profile read failed: {error}");
                diagnostics.push_str(&format!("\n{note}\n"));
                profile_note = Some(note);
                (Ok(ended), ProfileMetrics::default())
            }
            (Ok(ended @ WatchedEnded::Exited(_)), Err(error)) => {
                (Err(format!("{ended:?}: {error}")), ProfileMetrics::default())
            }
            (Err(prior), Err(error)) => {
                (Err(format!("{prior}; {error}")), ProfileMetrics::default())
            }
        };
        let stage_exit = match &ended {
            Ok(WatchedEnded::Exited(m)) => m.status,
            Ok(WatchedEnded::Stalled { .. } | WatchedEnded::CeilingTimedOut { .. }) => -124,
            Err(_) => -1,
        };
        record_stage(&mut metrics, stage, profile, &diagnostics, stage_exit);
        rss_bytes = rss_bytes.max(metrics.profile.peak_rss_kb.saturating_mul(1024));
        let (mut status, mut exit_code, mut first_error, mut verdict) = match ended {
            Ok(WatchedEnded::Exited(m)) => {
                wall_ms = wall_ms.saturating_add(m.wall_ns / 1_000_000);
                rss_bytes = rss_bytes.max(m.rss_bytes);
                let error = extract_first_error(&diagnostics);
                let (status, code) = classify_status(super::Ended::Exited(m), &diagnostics, &error);
                let verdict = match status {
                    Status::Ok => StageVerdict::Passed,
                    Status::Timeout => StageVerdict::Timeout,
                    Status::SkippedPlatform => StageVerdict::UpstreamEnvFail,
                    Status::CompileErr | Status::CrashSignal | Status::FetchErr => {
                        StageVerdict::Failed
                    }
                };
                (status, code, error, verdict)
            }
            Ok(WatchedEnded::Stalled {
                stall_ms,
                wall_ms: elapsed,
                last_phase,
                rss_bytes: peak,
            }) => {
                rss_bytes = rss_bytes.max(peak);
                wall_ms = wall_ms.saturating_add(elapsed);
                let error = format!("stalled for {stall_ms} ms in {last_phase}");
                metrics.profile.slowest_phase = Some(last_phase.clone());
                metrics.failure =
                    Some(FailKind::StallHang { stall_ms, wall_ms: elapsed, last_phase });
                (Status::Timeout, -124, error, StageVerdict::StallHang)
            }
            Ok(WatchedEnded::CeilingTimedOut { wall_ms: elapsed, last_phase, rss_bytes: peak }) => {
                rss_bytes = rss_bytes.max(peak);
                wall_ms = wall_ms.saturating_add(elapsed);
                let error = format!("watchdog ceiling after {elapsed} ms in {last_phase}");
                metrics.profile.slowest_phase = Some(last_phase);
                (Status::Timeout, -124, error, StageVerdict::Timeout)
            }
            Err(error) => {
                let elapsed = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
                wall_ms = wall_ms.saturating_add(elapsed);
                let reason = format!("{} infrastructure error: {error}", stage.as_str());
                metrics.failure = Some(FailKind::FetchError { reason: reason.clone() });
                (Status::FetchErr, -1, reason, StageVerdict::Failed)
            }
        };
        metrics.profile.peak_rss_kb = metrics.profile.peak_rss_kb.max(rss_bytes / 1024);
        if verdict == StageVerdict::Passed {
            first_error.clear();
            metrics.completed = Some(match stage {
                PromotionStage::L1Check => PassLayer::L2CheckTypeckBorrow,
                PromotionStage::L2Build => PassLayer::L3Codegen,
                PromotionStage::L3Test => PassLayer::L4TestParity,
            });
        } else if verdict == StageVerdict::Failed
            && status != Status::FetchErr
            && !metrics.fuel_exhausted
        {
            let reference = match &args.harness.ref_rustc {
                Some(compiler) if exit_code != -1 => {
                    reference_rejects(compiler, project, stage)
                }
                Some(_) | None => Ok(false),
            };
            match reference {
                Ok(rejected) => {
                    if let Some(reason) = ledger::classify_upstream_env_failure(
                        &diagnostics,
                        &first_error,
                        std::env::consts::OS,
                        rejected,
                    ) {
                        verdict = StageVerdict::UpstreamEnvFail;
                        status = Status::SkippedPlatform;
                        metrics.failure = Some(FailKind::UpstreamEnvFail { reason });
                    }
                }
                Err(error) => {
                    first_error =
                        format!("{} reference check infrastructure error: {error}", stage.as_str());
                    metrics.failure = Some(FailKind::FetchError { reason: first_error.clone() });
                    status = Status::FetchErr;
                    exit_code = -1;
                }
            }
        }
        metrics.stage_diagnostics = Some(diagnostics);
        if args.harness.promote && status != Status::FetchErr {
            match advance_promotion(PromotionState::Running(stage), verdict) {
                PromotionState::Running(next) if stage != last => {
                    stage = next;
                    continue;
                }
                PromotionState::Running(_) => {}
                PromotionState::Finished(outcome) => metrics.outcome = Some(outcome),
            }
        }
        let signature = normalize_signature(status, exit_code, &first_error, args.timeout_secs);
        if let Some(note) = profile_note {
            first_error.push_str(&format!("\n{note}"));
        }
        return (
            CrateResult {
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
            },
            metrics,
        );
    }
}

#[cfg(test)]
#[test]
fn hermetic_library_target_uses_prepared_manifest() -> Result<(), String> {
    let tmp = super::TempDir::new("corpus-lib-").map_err(|e| e.to_string())?;
    let root = tmp.path();
    std::fs::create_dir(root.join("src")).map_err(|e| e.to_string())?;
    std::fs::write(root.join("src/lib.rs"), "").map_err(|e| e.to_string())?;
    std::fs::write(root.join("custom.rs"), "").map_err(|e| e.to_string())?;
    for (settings, expected) in [
        ("", true),
        ("autolib = false", false),
        ("autolib = false\n[lib]\npath = 'custom.rs'", true),
        ("[lib]\npath = 'missing.rs'", false),
    ] {
        std::fs::write(root.join("Cargo.toml"), format!("[package]\nname = 'lib'\n{settings}\n"))
            .map_err(|e| e.to_string())?;
        assert_eq!(has_library_target(root)?, expected, "{settings}");
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn preparation_failure_preserves_only_completed_stages() {
    let spec = CrateSpec {
        name: "fixture".to_owned(),
        version: "1.0.0".to_owned(),
        tarball: None,
        estimated_weight: 0,
        project: None,
    };
    for completed in [None, Some(PassLayer::L3Codegen)] {
        let (result, metrics) = preparation_failure(
            &spec,
            &Args::default(),
            "lock resolution failed".to_owned(),
            15,
            RunMetrics { completed, ..RunMetrics::default() },
        );
        assert_eq!(result.status, Status::FetchErr);
        assert_eq!(metrics.completed, completed);
        assert!(matches!(metrics.failure, Some(FailKind::FetchError { .. })));
    }
}

#[cfg(test)]
#[test]
fn promotion_keeps_stage_peaks_and_earlier_exhaustion() {
    let mut metrics = RunMetrics::default();
    record_stage(
        &mut metrics,
        PromotionStage::L1Check,
        ledger::parse_profile_metrics("build phases front=20ms\nmeter most resident 64 MiB"),
        "fuel exhausted, fuel used: 900",
        1,
    );
    record_stage(
        &mut metrics,
        PromotionStage::L2Build,
        ledger::parse_profile_metrics(
            "build phases front=4ms emit=17ms\nmeter most resident 4 MiB",
        ),
        "fuel=31",
        0,
    );
    assert_eq!(metrics.fuel_used, 900);
    assert!(metrics.fuel_exhausted);
    assert_eq!(metrics.profile.peak_rss_kb, 65_536);
    assert_eq!(metrics.profile.slowest_phase.as_deref(), Some("front"));
    assert_eq!(metrics.profile.phase_ms.get("front"), Some(&20));
    assert_eq!(metrics.profile.phase_ms.get("emit"), Some(&17));
    assert_eq!(
        metrics.diagnostics,
        "--- check ---\nfuel exhausted, fuel used: 900\n--- build ---\nfuel=31\n"
    );
}

#[cfg(test)]
#[test]
fn reference_only_accepts_implicit_targets() {
    let package = "[package]\nname = 'my-lib'\nedition = '2021'\n";
    assert_eq!(reference_package(package), Some(("my-lib", "0.0.0")));
    assert_eq!(
        reference_package("[ package ]\n'name' = 'my-lib'\nversion = '1.2.3-beta+build'"),
        Some(("my-lib", "1.2.3-beta+build"))
    );
    for custom in [
        "[lib] # custom name\nname = 'other'",
        "[lib]\npath = 'other.rs'",
        "[lib]\nproc-macro = true",
        "[[bin]]\nname = 'other'",
        "build = 'generate.rs'",
        "autolib = false",
        "[dependencies]\nfoo = '1'",
    ] {
        assert_eq!(reference_package(&format!("{package}{custom}")), None);
    }
}

#[cfg(test)]
#[test]
fn repro_edition_comes_from_package() {
    assert_eq!(manifest_edition("[ package ]\n\"edition\" = \"2021\""), Some("2021"));
    assert_eq!(
        manifest_edition("[package]\nedition = '2018' # old\n[lib]\nedition = '2024'"),
        Some("2018")
    );
    assert_eq!(manifest_edition("[package]\n[dependencies]\nedition = '2'"), None);
}
