use std::{
    fs,
    io::{self, BufRead as _, BufReader, Read as _, Write as _},
    net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::Duration,
};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;

use blaze_script::{
    TempDir,
    json::{self, Value},
};

use super::{
    EXAMPLE, EXAMPLE_FILE, OpenOptions,
    causal::{
        AbPairSample, CausalVerdict, IntermediateMetrics, KpiConfounders, KpiMetric, KpiSample,
        PairOrder, analyze_interleaved_ab, bocpd_detect, stratify_and_compare,
    },
    decision::{
        CounterfactualWinner, DecisionInput, FixOptionKind, HistoryRecord, HistoryStore,
        MachineSpec, MixturePrior, MoldableJob, PriorSpec, ProgressSample, Provenance, SprtState,
        allocate_cores_amdahl, amdahl_time_s, decide_counterfactual, detect_speedup_opportunity,
        eval_relative_ev, evaluate_decision, evaluate_fix, fit_amdahl_p_par, smith_wspt_score,
    },
    exec::RuntimeHandle,
    lang::{self, ErrorKind, PlanNotice, Resource, SwarmPlan},
    open_command, parse_open_options,
    sched::{CheckpointStatus, Directive, Event, NodeStatus, Plant, SwarmEngine},
    store::{
        DEFAULT_KPIS_REL, DEFAULT_MACHINES_REL, DEFAULT_PRIORS_REL, RunEvent, RunStore,
        append_history_record, append_kpi_sample, export_baselines_tab, format_open_json,
        format_open_tab, format_updates_tab, list_runs, load_history, load_kpis, load_machines,
        parse_priors_tab, read_fleet_leases, read_updates, update_fleet_lease,
    },
    ui::{
        self, DEFAULT_PORT, DashboardProbe, HostOs, browser_open_command, dashboard_html,
        dashboard_url, probe_dashboard,
    },
    verify_dashboard_html,
};

const MINUTE: u64 = 60_000;

const SCENARIO: &str = r#"
swarm simulation [budget: wall 50m, cpu 4]:
run a [cmd: "true", lease: lir/**, uses: cpu]:
    done when: "true"
    prior: expected = guess(14m, because: "race arm A baseline"), p_hang = guess(0.10, because: "rare stall")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => abort
run b [cmd: "true", writes: lir/target, uses: cpu]:
    done when: "true"
    prior: expected = guess(15m, because: "race arm B baseline"), p_hang = guess(0.10, because: "rare stall")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => abort
race lower(a, b)
run serial_a [cmd: "true", lease: shared/**, uses: cpu]:
    prior: expected = guess(16m, because: "shared edit part A"), p_hang = guess(0.08, because: "bounded edit")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => sample_profile
run serial_b [cmd: "true", writes: shared/file, uses: cpu]:
    prior: expected = guess(10m, because: "shared edit part B"), p_hang = guess(0.08, because: "bounded edit")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => sample_profile
agent ladder [engine: codex, model: small -> large @ 40m, lease: src/**, uses: cpu]:
    prompt: "Improve the planner # including edge cases"
    prior: expected = guess(35m, because: "long planner sweep"), p_hang = guess(0.10, because: "multi-step loop")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.90 => abort_and_probe
    at 45m => abort
    at 10m if rate < 2 => escalate
    at 2m => sample_profile
run legacy_active [cmd: "echo legacy aot", writes: aot/current, uses: store]:
    prior: expected = guess(12m, because: "legacy probe"), p_hang = guess(0.15, because: "legacy hang risk")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => abort
run legacy_future [cmd: "echo legacy aot", writes: aot/future, after: a | b, uses: store]:
    prior: expected = guess(10m, because: "legacy followup"), p_hang = guess(0.15, because: "legacy hang risk")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => abort
run report [cmd: "true", after: a | b, uses: store]:
    prior: expected = guess(8m, because: "summary aggregation"), p_hang = guess(0.05, because: "fast report")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => sample_profile
run standby [cmd: "true", on_demand: true, uses: cpu]:
    prior: expected = guess(5m, because: "on-demand diagnostics"), p_hang = guess(0.05, because: "short script")
    probe every 1m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 49m => sample_profile
run stalled_side [cmd: "true", uses: store]:
    prior: expected = guess(10m, because: "side probe expected 10m"), p_hang = guess(0.12, because: "may hang")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.80 => abort_and_probe
    parallel_when: p_catch = guess(0.25, because: "catches 1 in 4 bugs"), t_saved = guess(27m, because: "saves 27m"), c_contention = guess(18s, because: "0.3m contention"), cores = 1
    at 49m => abort
run bad_ev_side [cmd: "true", uses: store]:
    prior: expected = guess(8m, because: "expensive side check"), p_hang = guess(0.08, because: "low hang")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    parallel_when: p_catch = guess(0.01, because: "1% catch"), t_saved = guess(1m, because: "saves 1m"), c_contention = guess(5m, because: "5m contention"), cores = 1
    at 49m => abort
on fact(forbid(key, mode)) => cancel_matching(key, mode)
on fact(need_diag(node)) => spawn standby
"#;

fn plan(source: &str) -> SwarmPlan {
    lang::parse_and_validate(source).expect("fixture must pass .orc preflight")
}

#[test]
fn preflight_accepts_shipping_plan_and_classifies_leases() {
    let disk_example = fs::read_to_string(blaze_script::repo_root().join(EXAMPLE_FILE))
        .expect("examples/ship_2ir.orc must exist");
    assert_eq!(disk_example, EXAMPLE, "embedded EXAMPLE must match examples/ship_2ir.orc");

    let shipping = plan(EXAMPLE);
    assert_eq!(shipping.name, "ship_2ir");
    assert_eq!(shipping.budget_wall_ms, 90 * MINUTE);
    assert_eq!(shipping.budget_cpu, 6);
    assert!(
        shipping
            .nodes
            .iter()
            .find(|node| node.id == "fix_lir_a")
            .expect("LIR race member")
            .auto_worktree
    );
    assert!(shipping.notices.iter().any(|notice| matches!(notice, PlanNotice::AutoWorktree(..))));
    assert_eq!(shipping.fixes.len(), 1);
    assert_eq!(shipping.fixes[0].name, "buckets_shape_drift");

    let fixture = plan(SCENARIO);
    assert!(fixture.notices.iter().any(|notice| {
        matches!(notice, PlanNotice::SerializedLease(left, right) if left == "serial_a" && right == "serial_b")
    }));
    let ladder = fixture.nodes.iter().find(|node| node.id == "ladder").expect("ladder node");
    assert_eq!(
        ladder.checkpoints.iter().map(|point| point.at_ms).collect::<Vec<_>>(),
        [2 * MINUTE, 10 * MINUTE, 45 * MINUTE]
    );
}

#[test]
fn preflight_rejects_missing_ladders_cycles_and_unknown_references() {
    let valid_tail = "    prior: from_history(\"hello_world_cold\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80 => abort_and_probe\n";
    let cases = [
        (format!("run a [cmd: \"true\"]:\n{valid_tail}"), ErrorKind::MissingTimeLadder),
        (
            format!(
                "run a [cmd: \"true\", after: b]:\n{valid_tail}    at 1s => abort\nrun b [cmd: \"true\", after: a]:\n{valid_tail}    at 1s => abort\n"
            ),
            ErrorKind::DependencyCycle,
        ),
        (
            format!("run a [cmd: \"true\", after: missing]:\n{valid_tail}    at 1s => abort\n"),
            ErrorKind::UnknownNodeRef,
        ),
        (
            format!("run a [cmd: \"true\"]:\n{valid_tail}    at 1s => pivot(missing)\n"),
            ErrorKind::UnknownNodeRef,
        ),
        (
            format!("run a [cmd: \"true\"]:\n{valid_tail}    at 1s => spawn missing\n"),
            ErrorKind::UnknownNodeRef,
        ),
        (
            format!("run a [cmd: \"true\"]:\n{valid_tail}    at 1s => abort\nrace(a, missing)\n"),
            ErrorKind::UnknownNodeRef,
        ),
        (
            format!(
                "run a [cmd: \"true\"]:\n{valid_tail}    at 1s => abort\non fact(change(name)) => steer(missing, \"review\")\n"
            ),
            ErrorKind::UnknownNodeRef,
        ),
        (
            format!(
                "run a [cmd: \"true\"]:\n{valid_tail}    at 1s => abort\nrun a [cmd: \"true\"]:\n{valid_tail}    at 1s => abort\n"
            ),
            ErrorKind::DuplicateNodeId,
        ),
    ];
    for (body, expected) in cases {
        let source = format!("swarm test [budget: wall 1h30m, cpu 2]:\n{body}");
        let errors = lang::parse_and_validate(&source).expect_err("invalid plan accepted");
        let diagnostic = errors.iter().find(|error| error.kind == expected).expect(&body);
        assert!(diagnostic.line > 0);
        if expected == ErrorKind::DependencyCycle {
            assert!(diagnostic.message.contains('a') && diagnostic.message.contains('b'));
        }
    }
}

#[test]
fn preflight_refuses_missing_decision_specs_and_bare_magic_numbers() {
    let cases = [
        (
            "run a [cmd: \"true\"]:\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::MissingPrior,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: from_history(\"hello_world_cold\")\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::MissingProbe,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: from_history(\"hello_world_cold\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    at 5m => abort\n",
            ErrorKind::MissingStopRule,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: expected = 44m, p_hang = guess(0.15, because: \"measured\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::BareMagicNumber,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: expected = guess(44m, because: \"v6\"), p_hang = 0.15\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::BareMagicNumber,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: expected = guess(44m, because: \"\"), p_hang = guess(0.15, because: \"ok\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::BareMagicNumber,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: expected = guess(44m), p_hang = guess(0.15, because: \"ok\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\n",
            ErrorKind::BareMagicNumber,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: from_history(\"hello_world_cold\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    parallel_when: p_catch = 0.25, t_saved = guess(10m, because: \"x\"), c_contention = guess(10s, because: \"y\"), cores = 1\n    at 5m => abort\n",
            ErrorKind::BareMagicNumber,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: from_history(\"hello_world_cold\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\nfix \"drift\":\n    symptom: \"broken\"\n    five_whys: []\n    sibling_sites: measured(2, from: \"query\")\n    t_recur: guess(10m, because: \"x\")\n    option p [kind: Patch, t_now: guess(2m, because: \"y\"), eliminates_class: false]\n",
            ErrorKind::InvalidFixSpec,
        ),
        (
            "run a [cmd: \"true\"]:\n    prior: from_history(\"hello_world_cold\")\n    probe every 1m: source = stdout_delta, stall_after = 2\n    stop_when: p_hang_post >= 0.80\n    at 5m => abort\nfix \"drift\":\n    symptom: \"broken\"\n    five_whys: [\"root\"]\n    sibling_sites: 2\n    t_recur: guess(10m, because: \"x\")\n    option p [kind: Patch, t_now: guess(2m, because: \"y\"), eliminates_class: false]\n",
            ErrorKind::BareMagicNumber,
        ),
    ];
    for (body, expected) in cases {
        let source = format!("swarm test [budget: wall 30m, cpu 2]:\n{body}");
        let errors = lang::parse_and_validate(&source).expect_err("invalid decision spec accepted");
        assert!(
            errors.iter().any(|e| e.kind == expected),
            "expected {expected:?}, got {errors:?} for:\n{body}"
        );
    }
}

#[test]
fn glob_overlap_covers_segment_and_recursive_wildcards() {
    for (left, right, expected) in [
        ("src/**", "src/a/b.rs", true),
        ("src/**", "src", true),
        ("src/*", "src/a/b.rs", false),
        ("src/*.rs", "src/lib.*", true),
        ("src/a*.rs", "src/b*.rs", false),
        ("src/**/mod.rs", "src/mod.rs", true),
        ("src/**/mod.rs", "src/foo/lib.rs", false),
        ("src", "src-other", false),
    ] {
        assert_eq!(lang::globs_overlap(left, right), expected, "{left}, {right}");
        assert_eq!(lang::globs_overlap(right, left), expected, "{right}, {left}");
    }
}

#[test]
fn bayesian_survival_progress_and_wald_sprt_optimal_stopping() {
    let prior = MixturePrior { expected_s: 600.0, sigma: 0.4, p_hang: 0.12 };

    // 1. Silent run passing expected monotonically increases p_hang_post.
    let eval_silent = |elapsed_s: f64| {
        evaluate_decision(&DecisionInput {
            prior,
            elapsed_s,
            wall_budget_s: 3600.0,
            progress_pct: 0,
            samples: &[],
            stall_after: 2,
            stop_p_hang: Some(0.80),
            stop_alt_cost_s: None,
            stop_sprt_stall: false,
            sprt_alpha: 0.05,
            sprt_beta: 0.05,
            ignore_zero_delta_stall: false,
        })
    };
    let d0 = eval_silent(0.0);
    let d_exp = eval_silent(600.0);
    let d_late = eval_silent(1500.0);
    assert!(d_exp.p_hang_post > d0.p_hang_post);
    assert!(d_late.p_hang_post > d_exp.p_hang_post);
    assert!(d_late.p_hang_post >= 0.80 && d_late.should_stop);

    // 2. Positive monotonic progress collapses p_hang_post -> ~0 and SPRT accepts healthy.
    let healthy_samples = [
        ProgressSample { elapsed_s: 120.0, delta: 10.0 },
        ProgressSample { elapsed_s: 240.0, delta: 12.0 },
        ProgressSample { elapsed_s: 360.0, delta: 15.0 },
    ];
    let d_prog = evaluate_decision(&DecisionInput {
        prior,
        elapsed_s: 360.0,
        wall_budget_s: 3600.0,
        progress_pct: 45,
        samples: &healthy_samples,
        stall_after: 2,
        stop_p_hang: Some(0.80),
        stop_alt_cost_s: None,
        stop_sprt_stall: false,
        sprt_alpha: 0.05,
        sprt_beta: 0.05,
        ignore_zero_delta_stall: false,
    });
    assert!(d_prog.p_hang_post < 0.02, "expected ~0, got {}", d_prog.p_hang_post);
    assert_eq!(d_prog.sprt_state, SprtState::AcceptHealthy);
    assert!(!d_prog.should_stop);
    assert!(d_prog.progress_slope > 0.0);

    // 3. Two consecutive zero-delta probes drive p_hang_post >= 0.80, SPRT stall, and abort!
    let stall_samples = [
        ProgressSample { elapsed_s: 120.0, delta: 0.0 },
        ProgressSample { elapsed_s: 240.0, delta: 0.0 },
    ];
    let d_stall = evaluate_decision(&DecisionInput {
        prior,
        elapsed_s: 240.0,
        wall_budget_s: 3600.0,
        progress_pct: 0,
        samples: &stall_samples,
        stall_after: 2,
        stop_p_hang: Some(0.80),
        stop_alt_cost_s: None,
        stop_sprt_stall: false,
        sprt_alpha: 0.05,
        sprt_beta: 0.05,
        ignore_zero_delta_stall: false,
    });
    assert!(d_stall.p_hang_post >= 0.80, "p_hang_post={}", d_stall.p_hang_post);
    assert_eq!(d_stall.sprt_state, SprtState::AcceptStall);
    assert!(d_stall.should_stop);
}

#[test]
fn relative_ev_gate_and_symmetric_counterfactual_match_exact_math() {
    // p = 0.25, t_saved = 27m (1620s), c_contention = 0.3m (18s) -> delta = -391.5s (-6.525m), run = true
    let good = eval_relative_ev(0.25, 27.0 * 60.0, 0.3 * 60.0, 2, false);
    assert!(good.run);
    assert!((good.delta_e_done_s - (-391.5)).abs() < 1e-6, "delta={}", good.delta_e_done_s);

    // p = 0.01, t_saved = 1m (60s), c_contention = 5m (300s) -> delta = +296.4s, run = false
    let bad = eval_relative_ev(0.01, 60.0, 5.0 * 60.0, 2, false);
    assert!(!bad.run);
    assert!(bad.delta_e_done_s > 0.0);

    let cf_do = decide_counterfactual(100, "side", "parallel(2)", 900.0 + good.delta_e_done_s, 900.0, "good EV");
    assert_eq!(cf_do.winner, CounterfactualWinner::Do);
    let cf_skip = decide_counterfactual(100, "side", "parallel(2)", 900.0 + bad.delta_e_done_s, 900.0, "bad EV");
    assert_eq!(cf_skip.winner, CounterfactualWinner::Skip);
}

#[test]
fn empirical_calibration_corrects_optimism_loads_baseline_and_forbids_dead_arms() {
    let priors_path = blaze_script::repo_root().join(DEFAULT_PRIORS_REL);
    let baselines =
        parse_priors_tab(&fs::read_to_string(&priors_path).expect("tools/orc/priors.tab"))
            .expect("parse committed priors.tab");
    assert!(baselines.iter().any(|b| b.job_key == "hello_world_warm" && (b.expected_s - 0.14).abs() < 1e-6));
    assert!(baselines.iter().any(|b| b.job_key == "blaze_cli_aot_stage0" && (b.expected_s - 2726.0).abs() < 1e-6));

    // Seed 2x optimistic history + overconfident pass probability -> high Brier score & 2.0 bias_factor.
    let mut history = HistoryStore::new();
    for base in baselines {
        history.add_baseline(base);
    }
    for i in 0..4 {
        history.record(HistoryRecord {
            job_key: format!("job_{i}"),
            tool: String::from("codex"),
            mode: String::from("cpu"),
            predicted_s: 600.0,
            actual_s: 1200.0,
            predicted_p_pass: 0.95,
            passed: i == 0,
            stalled: i != 0,
            ts_epoch_s: 1000 + i,
        });
    }
    // Also record 2 failures, 0 successes on ("legacy_tool", "aot") -> auto-forbid!
    for i in 0..2 {
        history.record(HistoryRecord {
            job_key: String::from("dead_arm"),
            tool: String::from("shell"),
            mode: String::from("store"),
            predicted_s: 60.0,
            actual_s: 120.0,
            predicted_p_pass: 0.80,
            passed: false,
            stalled: true,
            ts_epoch_s: 2000 + i,
        });
    }

    let cal = history.calibration();
    assert!((cal.bias_factor - 2.0).abs() < 1e-6, "bias={}", cal.bias_factor);
    assert!(cal.brier_score > 0.20, "brier={}", cal.brier_score);
    assert!(cal.overconfident);

    let guess_spec = PriorSpec {
        expected: Provenance::Guess { value: 10 * MINUTE, because: String::from("initial estimate") },
        sigma: None,
        p_hang: Provenance::Guess { value: 0.10, because: String::from("initial hang guess") },
    };
    let resolved = history.resolve_prior(&guess_spec);
    assert!((resolved.mixture.expected_s - 1200.0).abs() < 1e-3, "expected 2x bias scale to 1200s, got {}", resolved.mixture.expected_s);
    assert!(resolved.mixture.p_hang > 0.10, "overconfidence must lift p_hang upward");
    assert!(resolved.mixture.sigma >= 0.55, "guess must widen sigma");

    let hist_spec = PriorSpec {
        expected: Provenance::FromHistory { key: String::from("blaze_fact_shim_aot") },
        sigma: Some(Provenance::FromHistory { key: String::from("blaze_fact_shim_aot") }),
        p_hang: Provenance::FromHistory { key: String::from("blaze_fact_shim_aot") },
    };
    let resolved_hist = history.resolve_prior(&hist_spec);
    assert!((resolved_hist.mixture.expected_s - 168.0).abs() < 1e-3);
    assert!(!resolved_hist.from_guess);

    let arms = history.bandit_arms();
    assert!(arms.iter().any(|a| a.tool == "shell" && a.mode == "store" && a.auto_forbidden));
}

#[test]
fn cpm_critical_path_slack_prioritizes_zero_slack_jobs() {
    let src = r#"
swarm cpm_test [budget: wall 60m, cpu 1]:
run short_branch [cmd: "true", uses: cpu]:
    prior: expected = guess(5m, because: "short off-critical task"), p_hang = guess(0.05, because: "tiny")
    probe every 1m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85
    at 20m => abort
run crit_a [cmd: "true", uses: cpu]:
    prior: expected = guess(20m, because: "critical step 1"), p_hang = guess(0.05, because: "steady")
    probe every 1m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85
    at 30m => abort
run crit_b [cmd: "true", uses: cpu, after: crit_a]:
    prior: expected = guess(15m, because: "critical step 2"), p_hang = guess(0.05, because: "steady")
    probe every 1m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.85
    at 30m => abort
"#;
    let mut engine = SwarmEngine::new(plan(src));
    assert_eq!(engine.nodes["crit_a"].cpm.slack_ms, 0);
    assert!(engine.nodes["crit_a"].cpm.is_critical);
    assert_eq!(engine.nodes["crit_b"].cpm.slack_ms, 0);
    assert!(engine.nodes["short_branch"].cpm.slack_ms > 0);
    assert!(!engine.nodes["short_branch"].cpm.is_critical);

    drop(engine.step(0, Event::Start));
    // Under 1 CPU slot, critical path `crit_a` (slack == 0) MUST dispatch ahead of `short_branch`.
    assert_eq!(engine.nodes["crit_a"].status, NodeStatus::Running);
    assert_eq!(engine.nodes["short_branch"].status, NodeStatus::Pending);
}

#[test]
fn bellman_fix_rejects_two_min_patch_and_selects_eight_min_structural_fix() {
    let src = r#"
swarm fix_test [budget: wall 30m, cpu 2]:
run check [cmd: "true", uses: store]:
    prior: from_history("rules_write_check")
    probe every 1m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.80
    at 10m => abort
fix "buckets_shape_drift":
    symptom: "Buckets offset drifted across sibling crates"
    five_whys: ["manual offset math duplicated", "no shared shape header"]
    sibling_sites: measured(2, from: "blaze query callers Buckets::offset")
    t_recur: guess(15m, because: "avg debug+retest cycle per sibling")
    gamma: 0.9
    option patch [kind: Patch, t_now: guess(2m, because: "1-file guard"), eliminates_class: false]
    option structural [kind: StructuralDry, t_now: guess(8m, because: "unify shared shape header"), eliminates_class: true]
"#;
    let parsed = plan(src);
    let decision = evaluate_fix(&parsed.fixes[0], &HistoryStore::new(), 0);
    assert_eq!(decision.selected_option, "structural");
    assert_eq!(decision.selected_kind, FixOptionKind::StructuralDry);
    assert!((decision.selected_j_s - 8.0 * 60.0).abs() < 1e-6, "J(structural)={}", decision.selected_j_s);
    assert_eq!(decision.runner_up_option.as_deref(), Some("patch"));
    assert!(
        (decision.runner_up_j_s.expect("runner up") - 29.0 * 60.0).abs() < 1e-6,
        "J(patch)={:?}",
        decision.runner_up_j_s
    );
    assert_eq!(decision.counterfactual.winner, CounterfactualWinner::Do);
}

#[test]
fn bocpd_detects_fifteen_percent_shift_with_low_false_positives() {
    let noise = [0.4, -0.8, 1.1, -0.5, 0.2, 0.9, -1.2, 0.3, -0.4, 0.7, -0.6, 0.5, -0.2, 0.8, -0.9, 0.1, -0.3, 0.6];
    // 1. Stationary noise: zero false alarms.
    let stationary: Vec<(String, f64)> = (0..26)
        .map(|i| (format!("r{i:02}"), 100.0 + noise[i % noise.len()] * 2.0))
        .collect();
    let stat_report = bocpd_detect(&stationary, KpiMetric::WarmMs);
    assert!(
        stat_report.changepoints.is_empty(),
        "false positive on stationary noise: {:?}",
        stat_report.changepoints
    );

    // 2. Planted +15% mean shift at index 16 (100.0 -> 115.0).
    let shifted: Vec<(String, f64)> = (0..26)
        .map(|i| {
            let base = if i < 16 { 100.0 } else { 115.0 };
            (format!("r{i:02}"), base + noise[i % noise.len()] * 2.0)
        })
        .collect();
    let shift_report = bocpd_detect(&shifted, KpiMetric::WarmMs);
    assert!(
        shift_report.changepoints.iter().any(|&cp| cp.abs_diff(16) <= 1),
        "BOCPD missed +15% shift at 16: {:?}",
        shift_report.changepoints
    );
}

#[test]
fn confounder_stratification_separates_cpu_load_from_regression() {
    let mk = |rev: &str, warm_ms: f64, load: u32| KpiSample {
        revision_id: rev.to_owned(),
        crate_name: String::from("hello_world"),
        cold_ms: 21_000.0,
        warm_ms,
        inc_ms: warm_ms,
        rss_mb: 110.0,
        binary_bytes: 3_400_000,
        fsyncs: 17,
        inlines: 1400,
        parallelism: 5.5,
        brier_score: 0.04,
        confounders: KpiConfounders {
            cores: 16,
            cpu_load_milli: load,
            warm_vs_cold: String::from("warm"),
            thermal: String::from("nominal"),
        },
        ts_epoch_s: 1_796_790_000,
    };
    // Rev A mostly idle (100ms), Rev B mostly heavy CPU load (145ms), matched strata differ by only +1ms!
    let confounded_samples = vec![
        mk("revA", 100.0, 100),
        mk("revA", 101.0, 110),
        mk("revA", 99.0, 120),
        mk("revA", 100.0, 105),
        mk("revA", 145.0, 900),
        mk("revB", 101.0, 115),
        mk("revB", 146.0, 880),
        mk("revB", 145.0, 910),
        mk("revB", 147.0, 920),
        mk("revB", 146.0, 905),
    ];
    let eff = stratify_and_compare(&confounded_samples, "revA", "revB", KpiMetric::WarmMs);
    assert!(eff.raw_diff > 20.0, "raw_diff={}", eff.raw_diff);
    assert!(eff.adjusted_diff.abs() < 3.0, "adjusted_diff={}", eff.adjusted_diff);
    assert!(eff.confounded, "must flag CPU-load confounder");

    // Genuine +20ms regression across matched strata is NOT confounded.
    let real_reg = vec![
        mk("revA", 100.0, 100),
        mk("revA", 145.0, 900),
        mk("revB", 120.0, 100),
        mk("revB", 165.0, 900),
    ];
    let real_eff = stratify_and_compare(&real_reg, "revA", "revB", KpiMetric::WarmMs);
    assert!(!real_eff.confounded);
    assert!((real_eff.adjusted_diff - 20.0).abs() < 1e-6);
}

#[test]
fn interventional_ab_bayes_factor_distinguishes_shift_from_identical() {
    let jitter = [-3.0, 2.5, -1.5, 4.0, -2.0, 1.0, -3.5, 2.5];
    // 1. Planted +50ms shift driven by +20 fsyncs -> BF10 > 10, CausalRegression, top attribution = fsyncs.
    let shifted_pairs: Vec<AbPairSample> = jitter
        .iter()
        .enumerate()
        .map(|(i, &j)| AbPairSample {
            pair_index: i,
            order: if i % 2 == 0 { PairOrder::AB } else { PairOrder::BA },
            a_wall_ms: 140.0 + j,
            b_wall_ms: 190.0 + j + (i as f64 - 3.5) * 0.5,
            a_metrics: IntermediateMetrics { fsyncs: 18.0, inlines: 1400.0, parallelism: 5.5, rss_mb: 110.0 },
            b_metrics: IntermediateMetrics {
                fsyncs: 38.0 + (i as f64 - 3.5) * 0.4,
                inlines: 1400.0,
                parallelism: 5.5,
                rss_mb: 110.0,
            },
        })
        .collect();
    let reg = analyze_interleaved_ab("revA", "revB", &shifted_pairs);
    assert!(reg.bayes_factor_10 > 10.0, "BF10={}", reg.bayes_factor_10);
    assert_eq!(reg.verdict, CausalVerdict::CausalRegression);
    assert!((reg.hodges_lehmann_ms - 50.0).abs() < 2.0, "HL={}", reg.hodges_lehmann_ms);
    assert_eq!(reg.attributions[0].metric, "fsyncs");

    // 2. Identical A/B -> BF10 < 1.0, Inconclusive.
    let identical_pairs: Vec<AbPairSample> = jitter
        .iter()
        .enumerate()
        .map(|(i, &j)| AbPairSample {
            pair_index: i,
            order: if i % 2 == 0 { PairOrder::AB } else { PairOrder::BA },
            a_wall_ms: 140.0 + j,
            b_wall_ms: 140.0 + j,
            a_metrics: IntermediateMetrics { fsyncs: 18.0, inlines: 1400.0, parallelism: 5.5, rss_mb: 110.0 },
            b_metrics: IntermediateMetrics { fsyncs: 18.0, inlines: 1400.0, parallelism: 5.5, rss_mb: 110.0 },
        })
        .collect();
    let same = analyze_interleaved_ab("revA", "revB", &identical_pairs);
    assert!(same.bayes_factor_10 < 1.0, "identical BF10 must be < 1, got {}", same.bayes_factor_10);
    assert_eq!(same.verdict, CausalVerdict::Inconclusive);
}

#[test]
fn amdahl_allocation_wspt_ordering_and_speedup_opportunity_alert() {
    // 1. Amdahl scaling + empirical fit.
    let t1 = 100.0;
    let t4 = amdahl_time_s(t1, 0.80, 4);
    assert!((t4 - 40.0).abs() < 1e-6);
    let fitted = fit_amdahl_p_par(4, 40.0, 100.0);
    assert!((fitted - 0.80).abs() < 1e-6, "fitted={fitted}");

    // 2. Convex core allocation favors high-p_par LTO over serial job.
    let jobs = vec![
        MoldableJob { id: String::from("lto"), t1_s: 1000.0, p_par: 0.90, weight: 1.0, min_cores: 1, max_cores: 16 },
        MoldableJob { id: String::from("serial"), t1_s: 1000.0, p_par: 0.10, weight: 1.0, min_cores: 1, max_cores: 16 },
    ];
    let alloc = allocate_cores_amdahl(&jobs, 8);
    assert_eq!(alloc["lto"] + alloc["serial"], 8);
    assert!(alloc["lto"] > alloc["serial"], "alloc={alloc:?}");

    // 3. Smith's Rule WSPT boosts critical & shorter/higher-impact jobs.
    let s_crit_fast = smith_wspt_score(1.0, true, 60.0, 0.7, 2);
    let s_noncrit_slow = smith_wspt_score(1.0, false, 600.0, 0.5, 2);
    assert!(s_crit_fast > s_noncrit_slow);

    // 4. >50% SpeedupOpportunity alert fires with 🚨 prefix for parallel job on 1 core, not for serial.
    let machines = vec![
        MachineSpec {
            machine_id: String::from("local-mac"),
            host: String::from("localhost"),
            cores: 16,
            ram_gb: 64,
            arch: String::from("aarch64"),
            speed_factor: 1.0,
            role: String::from("primary"),
        },
        MachineSpec {
            machine_id: String::from("ix-cpu-32"),
            host: String::from("ix-cpu-32.internal"),
            cores: 32,
            ram_gb: 128,
            arch: String::from("x86_64"),
            speed_factor: 1.15,
            role: String::from("remote_burst"),
        },
    ];
    let opp = detect_speedup_opportunity("blaze_cli_lto", 2726.0, 0.90, 1, &machines)
        .expect("must emit >50% speedup alert");
    assert!(opp.speedup_ratio > 1.5);
    assert!(opp.recommendation.starts_with('🚨'));

    let serial_opp = detect_speedup_opportunity("tiny_serial", 10.0, 0.05, 1, &machines);
    assert!(serial_opp.is_none(), "serial job should not trigger >50% speedup alert");
}

#[test]
fn stateful_bash_subscription_round_trip_permissions_and_persistence() {
    let tmp = TempDir::new("orc-sub-test-").expect("temp dir");
    let base = tmp.path().join("orc");
    let run_id = "ship_2ir-1796790000-42";

    // Path traversal refusal.
    assert!(RunStore::create(base.clone(), "../escape").is_err());
    assert!(read_updates(&base, run_id, "../sub", None).is_err());

    let mut store = RunStore::create(base.clone(), run_id).expect("create run store");
    for i in 1..=5_u64 {
        let seq = store
            .append_event(RunEvent {
                seq: 0,
                ts_ms: i * 1000,
                job: String::from("fix_frontend"),
                event: String::from("probe"),
                elapsed_s: i as f64,
                progress: (i * 10) as u8,
                p_hang_post: 0.05,
                e_rem_s: 400.0,
                action: String::from("observe"),
                detail: format!("step {i}"),
            })
            .expect("append event");
        assert_eq!(seq, i);
    }

    #[cfg(unix)]
    {
        let dir_mode = fs::metadata(&base).expect("dir meta").permissions().mode() & 0o777;
        let ev_mode =
            fs::metadata(store.events_path()).expect("events meta").permissions().mode() & 0o777;
        assert_eq!(dir_mode, 0o700, "orc dir must be 0700");
        assert_eq!(ev_mode, 0o600, "events file must be 0600");
    }

    // First turn: agent1 reads seq 1..=5 and advances cursor to 5.
    let batch1 = read_updates(&base, run_id, "agent1", None).expect("agent1 turn 1");
    assert_eq!(batch1.events.iter().map(|e| e.seq).collect::<Vec<_>>(), vec![1, 2, 3, 4, 5]);
    assert_eq!(batch1.cursor, 5);
    let tab_text = format_updates_tab(&batch1);
    assert!(tab_text.contains("[[seq ts job event elapsed_s progress p_hang_post e_rem_s action];"));

    // Append 2 more events, simulate restart by opening a fresh RunStore handle.
    let mut store_restarted = RunStore::create(base.clone(), run_id).expect("reopen run store");
    for i in 6..=7_u64 {
        let seq = store_restarted
            .append_event(RunEvent {
                seq: 0,
                ts_ms: i * 1000,
                job: String::from("fix_frontend"),
                event: String::from("probe"),
                elapsed_s: i as f64,
                progress: (i * 10) as u8,
                p_hang_post: 0.02,
                e_rem_s: 200.0,
                action: String::from("observe"),
                detail: format!("step {i}"),
            })
            .expect("append restarted event");
        assert_eq!(seq, i);
    }

    // Second turn: agent1 reads ONLY seq 6..=7 with zero duplicates!
    let batch2 = read_updates(&base, run_id, "agent1", None).expect("agent1 turn 2");
    assert_eq!(batch2.events.iter().map(|e| e.seq).collect::<Vec<_>>(), vec![6, 7]);
    assert_eq!(batch2.cursor, 7);

    // Independent subscriber agent2 gets ALL seq 1..=7!
    let agent2 = read_updates(&base, run_id, "agent2", None).expect("agent2 turn 1");
    assert_eq!(agent2.events.iter().map(|e| e.seq).collect::<Vec<_>>(), vec![1, 2, 3, 4, 5, 6, 7]);

    // Persistence round-trip for history.tab, priors export, kpis.tab, machines.tab, and fleet.state.
    append_history_record(
        &base,
        &HistoryRecord {
            job_key: String::from("custom_job"),
            tool: String::from("codex"),
            mode: String::from("cpu"),
            predicted_s: 100.0,
            actual_s: 150.0,
            predicted_p_pass: 0.85,
            passed: true,
            stalled: false,
            ts_epoch_s: 1_796_790_000,
        },
    )
    .expect("append history");
    let repo_priors = blaze_script::repo_root().join(DEFAULT_PRIORS_REL);
    let loaded_hist = load_history(&base, Some(&repo_priors));
    assert!(loaded_hist.fit_key("custom_job").is_some());
    assert!(loaded_hist.fit_key("hello_world_warm").is_some());

    let exported = tmp.path().join("exported_priors.tab");
    export_baselines_tab(&exported, &loaded_hist.calibrated_baselines()).expect("export priors");
    let re_parsed =
        parse_priors_tab(&fs::read_to_string(&exported).expect("read exported")).expect("reparse");
    assert!(re_parsed.iter().any(|b| b.job_key == "custom_job"));

    append_kpi_sample(
        &base,
        &KpiSample {
            revision_id: String::from("r-local-1"),
            crate_name: String::from("hello_world"),
            cold_ms: 20_500.0,
            warm_ms: 132.0,
            inc_ms: 128.0,
            rss_mb: 109.0,
            binary_bytes: 3_470_000,
            fsyncs: 16,
            inlines: 1440,
            parallelism: 5.8,
            brier_score: 0.03,
            confounders: KpiConfounders {
                cores: 16,
                cpu_load_milli: 120,
                warm_vs_cold: String::from("warm"),
                thermal: String::from("nominal"),
            },
            ts_epoch_s: 1_796_792_000,
        },
    )
    .expect("append kpi");
    let repo_kpis = blaze_script::repo_root().join(DEFAULT_KPIS_REL);
    let kpis = load_kpis(&base, Some(&repo_kpis));
    assert!(kpis.iter().any(|k| k.revision_id == "r-local-1"));

    let repo_machines = blaze_script::repo_root().join(DEFAULT_MACHINES_REL);
    let machines = load_machines(Some(&repo_machines));
    assert!(machines.iter().any(|m| m.machine_id == "local-mac"));

    update_fleet_lease(&base, run_id, "local-mac", 6).expect("lease fleet");
    let leases = read_fleet_leases(&base);
    assert_eq!(leases.len(), 1);
    assert_eq!(leases[0].cores, 6);
    update_fleet_lease(&base, run_id, "local-mac", 0).expect("release fleet");
    assert!(read_fleet_leases(&base).is_empty());
}

struct ChoiceTape(u64);

impl ChoiceTape {
    fn draw(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = self.0;
        let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (x ^ (x >> 31)) % bound
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Violation {
    CpuBudget,
    LeaseCoverage,
    LeaseConflict,
    TerminalLease,
    Dependency,
    Forbid,
    Race,
    Checkpoint,
    WallBudget,
    StallNotAborted,
    RelativeEvViolation,
    Reach(&'static str),
}

fn oracle(engine: &SwarmEngine, ticked: bool) -> Result<(), Violation> {
    use NodeStatus::{Running, Succeeded};

    let claimants: usize = engine
        .plan
        .nodes
        .iter()
        .filter(|spec| engine.nodes[&spec.id].status == Running && spec.uses == Some(Resource::Cpu))
        .map(|spec| {
            engine.nodes[&spec.id]
                .relative_ev
                .map_or(1, |ev| ev.cores.min(engine.plan.budget_cpu).max(1))
        })
        .sum();
    if claimants > engine.plan.budget_cpu {
        return Err(Violation::CpuBudget);
    }

    for (index, lease) in engine.board.leases.iter().enumerate() {
        if engine.nodes[&lease.holder].status != Running {
            return Err(Violation::TerminalLease);
        }
        if engine.board.leases[..index].iter().any(|other| {
            other.holder != lease.holder
                && other.worktree == lease.worktree
                && lang::globs_overlap(&other.pattern, &lease.pattern)
        }) {
            return Err(Violation::LeaseConflict);
        }
    }

    // Relative-EV invariant: good EV (delta < 0) must set run == true; bad EV (delta >= 0) must set run == false.
    if let Some(ev) = engine.nodes.get("stalled_side").and_then(|n| n.relative_ev)
        && !(ev.delta_e_done_s < 0.0 && ev.run)
    {
        return Err(Violation::RelativeEvViolation);
    }
    if let Some(ev) = engine.nodes.get("bad_ev_side").and_then(|n| n.relative_ev)
        && !(ev.delta_e_done_s >= 0.0 && !ev.run)
    {
        return Err(Violation::RelativeEvViolation);
    }

    for spec in &engine.plan.nodes {
        let state = &engine.nodes[&spec.id];
        if state.status == Running {
            if spec.write_patterns().any(|pattern| {
                !engine
                    .board
                    .leases
                    .iter()
                    .any(|lease| lease.holder == spec.id && lease.pattern == pattern)
            }) {
                return Err(Violation::LeaseCoverage);
            }
            if spec
                .after
                .as_ref()
                .is_some_and(|deps| !deps.satisfied(&|id| engine.nodes[id].status == Succeeded))
            {
                return Err(Violation::Dependency);
            }
            if spec.id.starts_with("legacy_") && !engine.board.forbids.is_empty() {
                return Err(Violation::Forbid);
            }
            if ticked && let Some(started) = state.started_ms {
                let elapsed = engine.now_ms - started;
                if spec.checkpoints.iter().zip(&state.checkpoints).any(|(point, status)| {
                    point.at_ms <= elapsed && *status == CheckpointStatus::Pending
                }) {
                    return Err(Violation::Checkpoint);
                }
            }
            if engine.now_ms >= 50 * MINUTE {
                return Err(Violation::WallBudget);
            }
        }
    }
    for (race, winner) in engine.plan.races.iter().zip(&engine.race_winners) {
        if let Some(winner) = winner {
            if engine.nodes[winner].status != Succeeded
                || race.members.iter().any(|member| {
                    member != winner && matches!(engine.nodes[member].status, Running | Succeeded)
                })
            {
                return Err(Violation::Race);
            }
        }
    }
    Ok(())
}

fn reach(condition: bool, label: &'static str) -> Result<(), Violation> {
    if condition { Ok(()) } else { Err(Violation::Reach(label)) }
}

fn progress(node_id: &str, rate: f64, progress_pct: u8) -> Event {
    Event::NodeProgress {
        node_id: node_id.to_owned(),
        progress_pct,
        rate,
        stage: "editing".to_owned(),
        output_line: Some("reviewing compiler diagnostics".to_owned()),
    }
}

enum ReachPoint {
    Fuzz,
    Parallel,
    Sample,
    StallAbort,
    Forbid,
    Escalate,
    Race,
    Spawn,
    Handoff,
    Abort,
    Deadline,
}

fn scenario(seed: u64, engine: &mut SwarmEngine) -> Result<(), (usize, Violation)> {
    use NodeStatus::{Aborted, Cancelled, Forbidden, Running, Standby, Succeeded};

    let mut tape = ChoiceTape(seed);
    let (winner, loser) = if tape.draw(2) == 0 { ("a", "b") } else { ("b", "a") };
    let mut events = vec![
        (0, ReachPoint::Parallel, Event::Start),
        (MINUTE, ReachPoint::Fuzz, progress("ladder", 1.0, 7)),
        // Healthy probes on ladder so it stays alive until its 45m time-ladder abort.
        (2 * MINUTE, ReachPoint::Sample, Event::Tick),
        (2 * MINUTE + 1, ReachPoint::Fuzz, Event::ProbeReading { node_id: "ladder".to_owned(), metric: 10.0 }),
        (2 * MINUTE + 2, ReachPoint::Fuzz, Event::ProbeReading { node_id: "a".to_owned(), metric: 10.0 }),
        (2 * MINUTE + 3, ReachPoint::Fuzz, Event::ProbeReading { node_id: "b".to_owned(), metric: 10.0 }),
        (2 * MINUTE + 4, ReachPoint::Fuzz, Event::ProbeReading { node_id: "serial_a".to_owned(), metric: 10.0 }),
        // Two consecutive zero-delta probes on `stalled_side` must trigger optimal-stopping abort!
        (2 * MINUTE + 5, ReachPoint::Fuzz, Event::ProbeReading { node_id: "stalled_side".to_owned(), metric: 0.0 }),
        (4 * MINUTE, ReachPoint::StallAbort, Event::ProbeReading { node_id: "stalled_side".to_owned(), metric: 0.0 }),
        (
            5 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Forbid,
            Event::FactPosted {
                author: winner.to_owned(),
                kind: "forbid".to_owned(),
                args: vec!["LEGACY".to_owned(), "AOT".to_owned()],
                summary: "Retire legacy AOT".to_owned(),
            },
        ),
        (10 * MINUTE, ReachPoint::Escalate, Event::Tick),
        (12 * MINUTE, ReachPoint::Fuzz, Event::ProbeReading { node_id: "ladder".to_owned(), metric: 25.0 }),
        (
            14 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Race,
            Event::NodeDoneCheck { node_id: winner.to_owned(), passed: true },
        ),
        (
            16 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Handoff,
            Event::NodeExited {
                node_id: "serial_a".to_owned(),
                exit_code: 0,
                summary: "Completed shared edit".to_owned(),
            },
        ),
        (
            18 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Spawn,
            Event::FactPosted {
                author: winner.to_owned(),
                kind: "need_diag".to_owned(),
                args: vec!["report".to_owned()],
                summary: "Capture diagnostics".to_owned(),
            },
        ),
        (25 * MINUTE, ReachPoint::Fuzz, Event::ProbeReading { node_id: "ladder".to_owned(), metric: 40.0 }),
        (35 * MINUTE, ReachPoint::Fuzz, Event::ProbeReading { node_id: "ladder".to_owned(), metric: 55.0 }),
        (45 * MINUTE, ReachPoint::Abort, Event::Tick),
        (50 * MINUTE, ReachPoint::Deadline, Event::Tick),
    ];
    for _ in 0..24 {
        let now = 1 + tape.draw(50 * MINUTE - 1);
        let step = match tape.draw(5) {
            0 => Event::Tick,
            1 => Event::NodeDoneCheck { node_id: loser.to_owned(), passed: false },
            2 => Event::HumanSteer {
                node_id: winner.to_owned(),
                message: "Trim extra work".to_owned(),
            },
            3 => progress(loser, 1.0, 25),
            _ => progress("ladder", 1.0, 31),
        };
        events.push((now, ReachPoint::Fuzz, step));
    }
    events.sort_by_key(|(now, _, _)| *now);

    let mut max_concurrent = 0;
    for (index, (now, mark, event)) in events.into_iter().enumerate() {
        let ticked = matches!(event, Event::Tick);
        let directives = engine.step(now, event);
        oracle(engine, ticked).map_err(|why| (index, why))?;
        let active = engine.nodes.values().filter(|state| state.status == Running).count();
        max_concurrent = max_concurrent.max(active);
        let a = &engine.nodes["a"];
        let b = &engine.nodes["b"];
        let ladder = &engine.nodes["ladder"];
        let reached = match mark {
            ReachPoint::Parallel => reach(
                a.status == Running
                    && b.status == Running
                    && ladder.status == Running
                    && engine.nodes["serial_a"].status == Running
                    && engine.nodes["serial_b"].status != Running
                    && engine.nodes["standby"].status == Standby
                    && engine.nodes["legacy_active"].status == Running
                    && engine.nodes["stalled_side"].status == Running
                    && engine.nodes["bad_ev_side"].status == NodeStatus::Pending,
                "parallel isolated race, disjoint work, good EV launched, bad EV deferred",
            ),
            ReachPoint::Sample => reach(
                ladder.status == Running
                    && ladder.checkpoints[0] == CheckpointStatus::FiredTriggered
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::SampleProfile { node_id } if node_id == "ladder"
                        )
                    }),
                "sample profile at 2m",
            ),
            ReachPoint::StallAbort => {
                if engine.nodes["stalled_side"].status != Aborted {
                    Err(Violation::StallNotAborted)
                } else {
                    reach(
                        directives.iter().any(|d| {
                            matches!(d, Directive::SampleProfile { node_id } if node_id == "stalled_side")
                        }),
                        "optimal stopping aborts stalled_side and captures profile",
                    )
                }
            }
            ReachPoint::Forbid => reach(
                engine.nodes["legacy_active"].status == Forbidden
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::CancelNode { node_id, .. } if node_id == "legacy_active"
                        )
                    }),
                "forbid cancelled running work",
            ),
            ReachPoint::Escalate => reach(
                ladder.status == Running
                    && ladder.checkpoints[1] == CheckpointStatus::FiredTriggered
                    && ladder.model == "large"
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::EscalateNode { node_id, new_model }
                            if node_id == "ladder" && new_model == "large"
                        )
                    }),
                "conditional escalation at 10m",
            ),
            ReachPoint::Race => reach(
                engine.nodes[winner].status == Succeeded
                    && engine.nodes[loser].status == Cancelled
                    && engine.nodes["report"].status == Running
                    && engine.nodes["legacy_future"].status == Forbidden
                    && engine.nodes["legacy_future"].started_ms.is_none(),
                "race resolution, forward dispatch, and forbid blocking future work",
            ),
            ReachPoint::Handoff => reach(
                engine.nodes["serial_b"].status == Running
                    && engine.board.leases.iter().any(|lease| lease.holder == "serial_b")
                    && !engine.board.leases.iter().any(|lease| lease.holder == "serial_a"),
                "conflicting lease passed to next node on completion",
            ),
            ReachPoint::Spawn => {
                reach(engine.nodes["standby"].status == Running, "fact activates standby")
            }
            ReachPoint::Abort => reach(
                ladder.status == Aborted
                    && ladder.checkpoints == vec![CheckpointStatus::FiredTriggered; 3]
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::CancelNode { node_id, .. } if node_id == "ladder"
                        )
                    }),
                "abort at 45m after sampling and escalation",
            ),
            ReachPoint::Deadline => reach(engine.is_finished(), "wall budget terminates work"),
            ReachPoint::Fuzz => Ok(()),
        };
        reached.map_err(|why| (index, why))?;
    }
    reach(max_concurrent > 1, "disjoint work ran in parallel").map_err(|why| (0, why))
}

/// The invariant: no active node violates a forbid, dependency, lease, budget, stall rule, or EV gate,
/// and each scheduled checkpoint, optimal-stopping abort, and race resolution is observed across 200 seeds.
#[test]
fn choice_tape_simulates_two_hundred_seeds_with_reach_points() {
    let fixture = plan(SCENARIO);
    for seed in 0..200 {
        let result = scenario(seed, &mut SwarmEngine::new(fixture.clone()));
        assert_eq!(result, Ok(()), "seed {seed}");
    }
}

fn catches(plant: Plant, expected: Violation) {
    let mut engine = SwarmEngine::with_plant(plan(SCENARIO), plant);
    let (_, failure) = scenario(3, &mut engine).expect_err("oracle missed a planted bug");
    assert_eq!(failure, expected);
}

#[test]
fn the_oracle_catches_ignore_forbid_constraint() {
    catches(Plant::IgnoreForbidConstraint, Violation::Forbid);
}

#[test]
fn the_oracle_catches_drop_time_ladder_checkpoint() {
    catches(Plant::DropTimeLadderCheckpoint, Violation::Checkpoint);
}

#[test]
fn the_oracle_catches_skip_race_loser_cancel() {
    catches(Plant::SkipRaceLoserCancel, Violation::Race);
}

#[test]
fn the_oracle_catches_leak_lease_on_abort() {
    catches(Plant::LeakLeaseOnAbort, Violation::TerminalLease);
}

#[test]
fn the_oracle_catches_ignore_zero_delta_stall() {
    catches(Plant::IgnoreZeroDeltaStall, Violation::StallNotAborted);
}

#[test]
fn the_oracle_catches_invert_ev_sign() {
    catches(Plant::InvertEvSign, Violation::RelativeEvViolation);
}

#[test]
fn human_overrides_steer_escalate_pivot_and_kill() {
    let mut engine = SwarmEngine::new(plan(SCENARIO));
    assert!(!engine.step(0, Event::Start).is_empty());
    let replies = engine.step(
        1,
        Event::HumanSteer {
            node_id: "ladder".to_owned(),
            message: "Review the failing diagnostic".to_owned(),
        },
    );
    assert!(replies.iter().any(|reply| matches!(reply, Directive::SteerNode { node_id, message }
        if node_id == "ladder" && message == "Review the failing diagnostic"
    )));
    assert!(engine.board.messages.iter().any(|message| message.to == "ladder"));

    let replies = engine.step(2, Event::HumanEscalate { node_id: "ladder".to_owned() });
    assert!(replies.iter().any(
        |reply| matches!(reply, Directive::EscalateNode { node_id, new_model }
            if node_id == "ladder" && new_model == "large"
        )
    ));
    assert_eq!(engine.nodes["ladder"].model, "large");

    let replies = engine.step(
        3,
        Event::HumanPivot { from_node: "ladder".to_owned(), to_node: "standby".to_owned() },
    );
    let cancellation = replies.iter().position(
        |reply| matches!(reply, Directive::CancelNode { node_id, .. } if node_id == "ladder"),
    );
    let replacement = replies.iter().position(
        |reply| matches!(reply, Directive::LaunchNode { node_id, .. } if node_id == "standby"),
    );
    assert!(matches!((cancellation, replacement), (Some(cancel), Some(launch)) if cancel < launch));
    assert_eq!(engine.nodes["standby"].status, NodeStatus::Running);

    let replies = engine.step(
        4,
        Event::HumanKill { node_id: "standby".to_owned(), reason: "Stop diagnostics".to_owned() },
    );
    assert!(replies.iter().any(
        |reply| matches!(reply, Directive::CancelNode { node_id, .. } if node_id == "standby")
    ));
    assert_ne!(engine.nodes["standby"].status, NodeStatus::Running);
    assert_eq!(oracle(&engine, false), Ok(()));
}

const HTTP_TIMEOUT: Duration = Duration::from_secs(20);

fn request(address: SocketAddr, method: &str, route: &str, body: &str) -> io::Result<TcpStream> {
    let mut stream = TcpStream::connect_timeout(&address, HTTP_TIMEOUT)?;
    stream.set_read_timeout(Some(HTTP_TIMEOUT))?;
    stream.set_write_timeout(Some(HTTP_TIMEOUT))?;
    write!(
        stream,
        "{method} {route} HTTP/1.1\r\nHost: {address}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )?;
    Ok(stream)
}

fn response(address: SocketAddr, method: &str, route: &str, body: &str) -> String {
    let mut stream = request(address, method, route, body).expect("send HTTP request");
    let mut result = String::new();
    stream.read_to_string(&mut result).expect("read complete HTTP response");
    result
}

fn json_response(response: &str) -> Value {
    let (headers, body) = response.split_once("\r\n\r\n").expect("HTTP framing");
    assert!(headers.starts_with("HTTP/1.1 200"), "{response}");
    json::parse(body).expect("JSON response body")
}

fn json_node<'a>(snapshot: &'a Value, node_id: &str) -> &'a Value {
    snapshot
        .get("nodes")
        .and_then(Value::as_list)
        .expect("nodes in snapshot")
        .iter()
        .find(|node| node.get("id").and_then(Value::as_str) == Some(node_id))
        .expect(node_id)
}

#[test]
fn demo_drives_the_shipping_plan_on_virtual_time() {
    let runtime = RuntimeHandle::new(EXAMPLE, plan(EXAMPLE), true, true);
    let started = runtime.state();
    for id in ["fix_frontend", "fix_lir_a", "fix_lir_b", "neon_bench", "legacy_aot_probe"] {
        assert_eq!(json_node(&started, id).get("status").and_then(Value::as_str), Some("running"));
    }

    let mut time = 0;
    for (minutes, node_id, expected) in [
        (5, "legacy_aot_probe", "forbidden"),
        (14, "fix_lir_b", "cancelled"),
        (17, "build_check", "running"),
        (22, "build_check", "succeeded"),
    ] {
        let tick = minutes * 4;
        for _ in time..tick {
            assert!(!runtime.tick(), "demo stopped before {minutes}m");
        }
        time = tick;
        let snapshot = runtime.state();
        let node = json_node(&snapshot, node_id);
        assert_eq!(
            node.get("status").and_then(Value::as_str),
            Some(expected),
            "{node_id} at {minutes}m"
        );
    }
    let snapshot = runtime.state();
    assert_eq!(
        json_node(&snapshot, "fix_frontend").get("model").and_then(Value::as_str),
        Some("gpt-6.2-sol:med")
    );
    assert!(snapshot.get("fixes").and_then(Value::as_list).is_some_and(|f| !f.is_empty()));
    assert!(snapshot.get("bocpd").is_some());
    assert!(snapshot.get("latest_ab").is_some());
}

fn next_state(stream: &mut BufReader<TcpStream>) -> Value {
    let mut line = String::new();
    for _ in 0..16 {
        line.clear();
        assert!(stream.read_line(&mut line).expect("read SSE snapshot") > 0);
        if let Some(data) = line.strip_prefix("data:") {
            return json::parse(data.trim()).expect("SSE snapshot JSON");
        }
    }
    panic!("expected state snapshot in SSE stream");
}

fn exercise_http(address: SocketAddr) {
    let html = response(address, "GET", "/", "");
    assert!(html.starts_with("HTTP/1.1 200"));
    assert!(html.contains("Swarm Control Plane"));
    assert!(html.contains("EventSource"));
    assert!(html.contains("kpi-chart"));
    let state = json_response(&response(address, "GET", "/api/state", ""));
    assert_eq!(state.get("demo").and_then(Value::as_bool), Some(true));

    let validate = |source| {
        let body = json::to_string(&json::object([("source", json::text(source))]));
        json_response(&response(address, "POST", "/api/validate", &body))
    };
    assert_eq!(validate(EXAMPLE).get("ok").and_then(Value::as_bool), Some(true));
    let invalid = validate("swarm test [budget: wall 2m, cpu 1]:\nrun a [cmd: \"true\"]:");
    assert_eq!(invalid.get("ok").and_then(Value::as_bool), Some(false));
    assert!(
        invalid.get("errors").and_then(Value::as_list).is_some_and(|errors| !errors.is_empty()),
        "invalid .orc must include structured diagnostics"
    );

    let mut events = BufReader::new(request(address, "GET", "/events", "").expect("open SSE"));
    assert_eq!(next_state(&mut events).get("demo").and_then(Value::as_bool), Some(true));
    let steer = response(
        address,
        "POST",
        "/api/steer",
        r#"{"node_id":"ladder","message":"review only typeck"}"#,
    );
    assert!(steer.starts_with("HTTP/1.1 200"), "{steer}");
    assert!(json::to_string(&next_state(&mut events)).contains("review only typeck"));

    let forbid = response(
        address,
        "POST",
        "/api/forbid",
        r#"{"key":"legacy","mode":"aot","reason":"disable the probe"}"#,
    );
    assert!(forbid.starts_with("HTTP/1.1 200"), "{forbid}");
    assert!(json::to_string(&next_state(&mut events)).contains("disable the probe"));
    let state = json_response(&response(address, "GET", "/api/state", ""));
    assert_eq!(
        json_node(&state, "legacy_active").get("status").and_then(Value::as_str),
        Some("forbidden")
    );
    assert_eq!(
        json_node(&state, "legacy_future").get("status").and_then(Value::as_str),
        Some("forbidden")
    );
}

#[test]
fn http_control_plane_serves_and_streams_live_mutations() {
    let handle = RuntimeHandle::new(SCENARIO, plan(SCENARIO), true, true);
    let shutdown = Arc::new(AtomicBool::new(false));
    let (address, thread) =
        ui::serve(handle, 0, Arc::clone(&shutdown)).expect("bind control plane");
    let result = std::panic::catch_unwind(|| exercise_http(address));
    shutdown.store(true, Ordering::Release);
    thread.join().expect("join the control plane");
    if let Err(failure) = result {
        std::panic::resume_unwind(failure);
    }
}

#[test]
fn open_cli_options_and_url_resolution() {
    let empty: Vec<String> = Vec::new();
    let defaults = parse_open_options(&empty).expect("default open options");
    assert_eq!(
        defaults,
        OpenOptions {
            file: None,
            port: DEFAULT_PORT,
            no_browser: false,
            demo: false,
            foreground: false,
            as_json: false,
        }
    );
    assert_eq!(dashboard_url(defaults.port), format!("http://127.0.0.1:{DEFAULT_PORT}/"));

    let args: Vec<String> = ["--port", "4173", "--no-browser", "--demo", "--json", "custom.orc"]
        .into_iter()
        .map(String::from)
        .collect();
    let parsed = parse_open_options(&args).expect("parse full open flags");
    assert_eq!(parsed.port, 4173);
    assert!(parsed.no_browser);
    assert!(parsed.demo);
    assert!(parsed.as_json);
    assert_eq!(parsed.file, Some("custom.orc"));
    assert_eq!(dashboard_url(parsed.port), "http://127.0.0.1:4173/");

    let bad_port: Vec<String> = ["--port", "not-a-number"].into_iter().map(String::from).collect();
    assert!(parse_open_options(&bad_port).is_err());

    let bad_flag: Vec<String> = ["--unknown"].into_iter().map(String::from).collect();
    assert!(parse_open_options(&bad_flag).is_err());

    let tab = format_open_tab("reused", "http://127.0.0.1:4173/", 4173, Some(42), "skipped");
    assert_eq!(
        tab,
        "{status: reused url: \"http://127.0.0.1:4173/\" port: 4173 pid: 42 browser: skipped}"
    );
    let json_val = format_open_json("started", "http://127.0.0.1:4173/", 4173, None, "opened");
    assert_eq!(json_val.get("status").and_then(Value::as_str), Some("started"));
    assert_eq!(json_val.get("url").and_then(Value::as_str), Some("http://127.0.0.1:4173/"));
    assert_eq!(json_val.get("port").and_then(Value::as_u64), Some(4173));
    assert_eq!(json_val.get("pid"), Some(&Value::Null));
    assert_eq!(json_val.get("browser").and_then(Value::as_str), Some("opened"));
}

#[test]
fn browser_open_command_selects_per_os_without_spawning() {
    let url = dashboard_url(4173);
    let mac = browser_open_command(HostOs::MacOs, &url);
    assert_eq!(mac.program, "open");
    assert_eq!(mac.args, vec![url.clone()]);

    let linux = browser_open_command(HostOs::Linux, &url);
    assert_eq!(linux.program, "xdg-open");
    assert_eq!(linux.args, vec![url.clone()]);

    let win = browser_open_command(HostOs::Windows, &url);
    assert_eq!(win.program, "cmd");
    assert_eq!(win.args, vec!["/c", "start", "", url.as_str()]);
}

#[test]
fn dashboard_html_renders_all_sections_without_external_cdns() {
    verify_dashboard_html(dashboard_html()).expect("clean zero-CDN dashboard HTML");
    assert!(verify_dashboard_html("<script src=\"https://cdn.example.com/a.js\"></script>").is_err());
}

#[test]
fn open_no_browser_reuses_live_dashboard_and_detects_foreign_port() {
    let handle = RuntimeHandle::new(EXAMPLE, plan(EXAMPLE), false, false);
    let shutdown = Arc::new(AtomicBool::new(false));
    let (address, server) =
        ui::serve(handle, 0, Arc::clone(&shutdown)).expect("bind ephemeral dashboard");
    let port = address.port();

    let probe = probe_dashboard(port);
    assert_eq!(
        probe,
        DashboardProbe::OrcRunning {
            url: dashboard_url(port),
            port,
            pid: Some(std::process::id()),
        }
    );

    let reused = open_command(&OpenOptions {
        file: None,
        port,
        no_browser: true,
        demo: false,
        foreground: false,
        as_json: false,
    })
    .expect("open --no-browser reuses running dashboard");
    assert!(reused);

    let state = json_response(&response(address, "GET", "/api/state", ""));
    assert!(state.get("kpis").and_then(Value::as_list).is_some_and(|k| !k.is_empty()));
    assert!(state.get("bocpd").is_some());
    assert!(state.get("calibration").is_some());
    assert!(state.get("board").and_then(|b| b.get("forbids")).is_some());
    assert!(state.get("recent_runs").and_then(Value::as_list).is_some());
    assert!(state.get("machines").and_then(Value::as_list).is_some_and(|m| !m.is_empty()));
    assert!(state.get("amdahl_scaling").and_then(Value::as_list).is_some_and(|a| !a.is_empty()));
    assert!(state.get("speedup_alerts").and_then(Value::as_list).is_some_and(|a| !a.is_empty()));

    shutdown.store(true, Ordering::Release);
    server.join().expect("join dashboard thread");

    // Foreign HTTP listener on loopback must be rejected instead of misidentified as `.orc`.
    let foreign = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("bind foreign listener");
    let foreign_port = foreign.local_addr().expect("foreign addr").port();
    let foreign_thread = thread::spawn(move || {
        if let Ok((mut sock, _)) = foreign.accept() {
            let mut buf = [0_u8; 512];
            drop(sock.read(&mut buf));
            drop(sock.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}"));
        }
    });
    let foreign_probe = probe_dashboard(foreign_port);
    drop(foreign_thread.join());
    assert!(matches!(foreign_probe, DashboardProbe::OccupiedByOther(_)), "{foreign_probe:?}");
}

#[test]
fn list_runs_reads_persisted_run_summaries_newest_first() {
    let dir = TempDir::new("orc-list-runs").expect("temp dir");
    let store_a = RunStore::create(dir.path().to_path_buf(), "run_done").expect("store_a");
    store_a
        .write_state(&json::object([
            ("name", json::text("plan_done")),
            ("active", Value::Bool(false)),
            ("finished", Value::Bool(true)),
            ("running", json::of(&0_u64)),
            ("elapsed_ms", json::of(&12_000_u64)),
            ("nodes", json::list([json::object([("id", json::text("n1"))])])),
        ]))
        .expect("write done state");

    let store_b = RunStore::create(dir.path().to_path_buf(), "run_active").expect("store_b");
    store_b.write_pid(std::process::id()).expect("write current pid");
    store_b
        .write_state(&json::object([
            ("name", json::text("plan_live")),
            ("active", Value::Bool(true)),
            ("finished", Value::Bool(false)),
            ("running", json::of(&1_u64)),
            ("elapsed_ms", json::of(&5_000_u64)),
            ("ui_url", json::text("http://127.0.0.1:8787/")),
            (
                "nodes",
                json::list([
                    json::object([("id", json::text("n1"))]),
                    json::object([("id", json::text("n2"))]),
                ]),
            ),
        ]))
        .expect("write active state");

    let runs = list_runs(dir.path());
    assert_eq!(runs.len(), 2);
    assert_eq!(runs[0].run_id, "run_active");
    assert!(runs[0].active);
    assert!(runs[0].alive);
    assert_eq!(runs[0].total_nodes, 2);
    assert_eq!(runs[0].ui_url.as_deref(), Some("http://127.0.0.1:8787/"));
    assert_eq!(runs[1].run_id, "run_done");
    assert!(!runs[1].active);
    assert!(runs[1].finished);
}
