//! Unit tests and `blaze-sim` deterministic simulation tests (with planted-bug controls) for
//! the 5-layer persistent ledger, leaf-first topological DAG scheduler, blast-radius ranker,
//! perf/fuel/RSS linear-envelope anomaly classifier, local mirror, and `ZIR`-aware Perses shrinker.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write as _},
    path::Path,
};

use blaze_sim::{Broken, Config, Point, Tape, check, controls, plants, points};

use super::{
    Args, CrateResult, Kind, Mode, RankRange, ReportMeta, Source, Status, TempDir,
    append_checkpoint, input, json, load_suite_specs, merge_report_files, parse_cli_flags,
    parse_merge_reports_flags, render_json_report, resolve_seed_blaze_home, seed_shard_from_home,
    ledger::{
        AnomalyBudgets, CorpusLedger, FailKind, IterationMode, LedgerEntry, PassLayer, crate_id,
        evaluate_envelope, parse_fuel_metrics, parse_profile_metrics,
    },
    mirror,
    perses::{
        OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkPolicy, ShrinkTarget,
        ShippedShrinkPolicy, format_minimized_repro, shrink_single_file,
        shrink_single_file_with_policy, zir_is_syntactically_valid, zir_top_level_item_count,
    },
    scheduler::{
        DepGraph, DirectFailure, SchedulerPolicy, ShippedSchedulerPolicy, TopoScheduler,
        compute_cluster_id, rank_clusters,
    },
};

// ---------------------------------------------------------------------------
// 1. Topological DAG + 5-Layer Persistent Ledger DST & Planted-Bug Control
// ---------------------------------------------------------------------------

struct SkipBlockedByPropagationPolicy;
impl SchedulerPolicy for SkipBlockedByPropagationPolicy {
    const SKIP_BLOCKED_BY_PROPAGATION: bool = true;
}

points! {
    enum DagPoint {
        BlockedShortCircuited,
        FrontierSkippedPassing,
        ClusterFixUnblocked,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum DagBroken {
    BlockedCrateExecutedOrMisranked {
        executed_blocked: usize,
        expected_blocked: usize,
        got_blocked: usize,
    },
    NonTopologicalOrder {
        crate_id: String,
        missing_dep: String,
    },
    ClusterRankIncorrect {
        top_radius: usize,
        max_radius: usize,
    },
    FrontierReranPassing {
        reran: String,
    },
    ClusterModeSelectionWrong {
        detail: String,
    },
    FixDidNotUnblock {
        still_blocked: usize,
    },
    LedgerRoundTripMismatch,
}

impl fmt::Display for DagBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DagBroken::BlockedCrateExecutedOrMisranked {
                executed_blocked,
                expected_blocked,
                got_blocked,
            } => write!(
                f,
                "blocked propagation broken: executed_blocked={executed_blocked}, expected_blocked={expected_blocked}, got_blocked={got_blocked}"
            ),
            DagBroken::NonTopologicalOrder { crate_id, missing_dep } => {
                write!(f, "crate {crate_id} ran before dependency {missing_dep} passed")
            }
            DagBroken::ClusterRankIncorrect { top_radius, max_radius } => {
                write!(f, "cluster #1 blast_radius={top_radius} < max_radius={max_radius}")
            }
            DagBroken::FrontierReranPassing { reran } => {
                write!(f, "--frontier re-ran already-passing crate {reran}")
            }
            DagBroken::ClusterModeSelectionWrong { detail } => {
                write!(f, "--cluster selection invariant violated: {detail}")
            }
            DagBroken::FixDidNotUnblock { still_blocked } => {
                write!(f, "fixing Cluster #1 left {still_blocked} dependents un-unblocked")
            }
            DagBroken::LedgerRoundTripMismatch => write!(f, "ledger JSONL round-trip mismatch"),
        }
    }
}

plants! {
    enum SchedulerPlant breaks DagBroken {
        None,
        SkipBlockedByPropagation => DagBroken::BlockedCrateExecutedOrMisranked { .. },
    }
}

fn build_synthetic_100_crate_dag(tape: &Tape) -> (DepGraph, Vec<String>, BTreeMap<String, DirectFailure>) {
    const N: usize = 100;
    let mut graph = DepGraph::new();
    let mut all_ids = Vec::with_capacity(N);

    // 4 tiers of 25 crates each:
    // - Tier 0 (0..25): 0-dep leaves (core ecosystem crates like libc/bitflags/serde)
    // - Tier 1 (25..50): depend on 1..=2 Tier-0 leaves
    // - Tier 2 (50..75): depend on 1..=2 Tier-0/1 crates
    // - Tier 3 (75..100): depend on 1..=2 Tier-1/2 crates
    for i in 0..N {
        let id = crate_id(&format!("c{i:03}"), "1.0.0");
        let weight = u64::from(tape.int_in(1..=100u32, "crate_weight"));
        let mut deps = Vec::new();
        if i >= 25 && i < 50 {
            let d1 = usize::try_from(tape.below(25, "t1_dep1")).unwrap_or(0);
            deps.push(crate_id(&format!("c{d1:03}"), "1.0.0"));
            if tape.below(2, "t1_extra") == 1 {
                let d2 = usize::try_from(tape.below(25, "t1_dep2")).unwrap_or(0);
                deps.push(crate_id(&format!("c{d2:03}"), "1.0.0"));
            }
        } else if i >= 50 && i < 75 {
            let d1 = usize::try_from(tape.below(50, "t2_dep1")).unwrap_or(0);
            deps.push(crate_id(&format!("c{d1:03}"), "1.0.0"));
            if tape.below(2, "t2_extra") == 1 {
                let d2 = usize::try_from(tape.below(50, "t2_dep2")).unwrap_or(0);
                deps.push(crate_id(&format!("c{d2:03}"), "1.0.0"));
            }
        } else if i >= 75 {
            let d1 = 25 + usize::try_from(tape.below(50, "t3_dep1")).unwrap_or(0);
            deps.push(crate_id(&format!("c{d1:03}"), "1.0.0"));
            if tape.below(2, "t3_extra") == 1 {
                let d2 = 25 + usize::try_from(tape.below(50, "t3_dep2")).unwrap_or(0);
                deps.push(crate_id(&format!("c{d2:03}"), "1.0.0"));
            }
        }
        graph.add_crate(id.clone(), weight, deps);
        all_ids.push(id);
    }
    graph.finalize();

    // Inject 2 distinct failing leaf crates + 1 failing mid-tier crate across 2 clusters,
    // ensuring at least one leaf has transitive dependents so blast radius > direct count!
    let mut root_failures = BTreeMap::new();
    let leaf_with_rdeps = (0..25)
        .map(|i| crate_id(&format!("c{i:03}"), "1.0.0"))
        .max_by_key(|id| graph.rdeps_of(id).len())
        .unwrap_or_else(|| all_ids[0].clone());

    let fk1 = FailKind::CompileError {
        code: Some("E0277".to_owned()),
        message_template: "trait bound `<id>: Send` not satisfied".to_owned(),
    };
    let cid1 = compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &fk1, "error[E0277]: trait bound");
    root_failures.insert(
        leaf_with_rdeps.clone(),
        DirectFailure {
            crate_id: leaf_with_rdeps.clone(),
            fail_layer: PassLayer::L2CheckTypeckBorrow,
            fail_kind: fk1,
            cluster_id: cid1,
            signature: "error[E0277]: trait bound".to_owned(),
            elapsed_ms: 45,
        },
    );

    let leaf2_idx = usize::try_from(tape.below(25, "second_fail_leaf")).unwrap_or(1);
    let leaf2 = crate_id(&format!("c{leaf2_idx:03}"), "1.0.0");
    if !root_failures.contains_key(&leaf2) {
        let fk2 = FailKind::PerfAnomaly {
            slowest_phase: "typeck".to_owned(),
            ms_per_kloc: 4_200,
            fuel_exhausted: false,
        };
        let cid2 = compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &fk2, "perf_anomaly:typeck");
        root_failures.insert(
            leaf2.clone(),
            DirectFailure {
                crate_id: leaf2,
                fail_layer: PassLayer::L2CheckTypeckBorrow,
                fail_kind: fk2,
                cluster_id: cid2,
                signature: "perf_anomaly:typeck".to_owned(),
                elapsed_ms: 4_200,
            },
        );
    }

    (graph, all_ids, root_failures)
}

fn compute_expected_transitive_blocked(
    graph: &DepGraph,
    direct_roots: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut blocked = BTreeSet::new();
    let mut stack: Vec<String> = direct_roots.iter().cloned().collect();
    while let Some(curr) = stack.pop() {
        for rdep in graph.rdeps_of(&curr) {
            if !direct_roots.contains(rdep) && blocked.insert(rdep.clone()) {
                stack.push(rdep.clone());
            }
        }
    }
    blocked
}

fn run_dag_wave<P: SchedulerPolicy>(
    graph: &DepGraph,
    selected: &[String],
    prior_passed: &BTreeSet<String>,
    injected_failures: &BTreeMap<String, DirectFailure>,
) -> Result<(TopoScheduler<P>, Vec<String>, CorpusLedger), Broken<DagBroken>> {
    let mut sched = TopoScheduler::<P>::new(graph.clone(), selected, prior_passed);
    let mut executed_order = Vec::new();
    let mut passed_so_far = prior_passed.clone();
    let mut ledger = CorpusLedger::new();

    for id in prior_passed {
        let (name, ver) = id.rsplit_once('@').unwrap_or((id.as_str(), "1.0.0"));
        ledger.upsert(LedgerEntry {
            crate_name: name.to_owned(),
            crate_version: ver.to_owned(),
            pass_layer: PassLayer::L2CheckTypeckBorrow,
            first_fail_layer: None,
            fail_kind: FailKind::None,
            cluster_id: None,
            blocked_by: None,
            repro_path: None,
            compiler_build_id: "sim-build-1".to_owned(),
            loc: 200,
            elapsed_ms: 20,
            peak_rss_kb: 16_384,
            fuel_used: 5_000,
            fuel_exhausted: false,
            slowest_phase: Some("typeck".to_owned()),
            first_error: String::new(),
            signature: "ok".to_owned(),
        });
    }

    while let Some(id) = sched.next_ready() {
        // Verify topological order: in shipped mode, every in-corpus dep must already be passed.
        if !P::SKIP_BLOCKED_BY_PROPAGATION
            && let Some(node) = graph.node(&id)
        {
            for dep in &node.deps {
                if !passed_so_far.contains(dep) {
                    return Err(Broken::Oracle(DagBroken::NonTopologicalOrder {
                        crate_id: id,
                        missing_dep: dep.clone(),
                    }));
                }
            }
        }
        executed_order.push(id.clone());
        let (name, ver) = id.rsplit_once('@').unwrap_or((id.as_str(), "1.0.0"));
        if let Some(fail_info) = injected_failures.get(&id) {
            let blocked_list = sched.mark_failed(fail_info.clone());
            ledger.upsert(LedgerEntry {
                crate_name: name.to_owned(),
                crate_version: ver.to_owned(),
                pass_layer: fail_info.fail_layer.prior_layer(),
                first_fail_layer: Some(fail_info.fail_layer),
                fail_kind: fail_info.fail_kind.clone(),
                cluster_id: Some(fail_info.cluster_id.clone()),
                blocked_by: None,
                repro_path: None,
                compiler_build_id: "sim-build-1".to_owned(),
                loc: 1_000,
                elapsed_ms: fail_info.elapsed_ms,
                peak_rss_kb: 32_768,
                fuel_used: 12_000,
                fuel_exhausted: false,
                slowest_phase: fail_info.fail_kind.slowest_phase().map(str::to_owned),
                first_error: fail_info.signature.clone(),
                signature: fail_info.signature.clone(),
            });
            for blk in blocked_list {
                let (bn, bv) = blk.crate_id.rsplit_once('@').unwrap_or((blk.crate_id.as_str(), "1.0.0"));
                ledger.upsert(LedgerEntry {
                    crate_name: bn.to_owned(),
                    crate_version: bv.to_owned(),
                    pass_layer: PassLayer::None,
                    first_fail_layer: Some(blk.root_fail_layer),
                    fail_kind: FailKind::BlockedBy { root_crate: blk.blocked_by.clone() },
                    cluster_id: Some(blk.root_cluster_id.clone()),
                    blocked_by: Some(blk.blocked_by),
                    repro_path: None,
                    compiler_build_id: "sim-build-1".to_owned(),
                    loc: 0,
                    elapsed_ms: 0,
                    peak_rss_kb: 0,
                    fuel_used: 0,
                    fuel_exhausted: false,
                    slowest_phase: None,
                    first_error: "blocked".to_owned(),
                    signature: "blocked".to_owned(),
                });
            }
        } else {
            sched.mark_passed(&id);
            ledger.upsert(LedgerEntry {
                crate_name: name.to_owned(),
                crate_version: ver.to_owned(),
                pass_layer: PassLayer::L2CheckTypeckBorrow,
                first_fail_layer: None,
                fail_kind: FailKind::None,
                cluster_id: None,
                blocked_by: None,
                repro_path: None,
                compiler_build_id: "sim-build-1".to_owned(),
                loc: 200,
                elapsed_ms: 15,
                peak_rss_kb: 16_384,
                fuel_used: 3_000,
                fuel_exhausted: false,
                slowest_phase: Some("typeck".to_owned()),
                first_error: String::new(),
                signature: "ok".to_owned(),
            });
            passed_so_far.insert(id);
        }
    }
    Ok((sched, executed_order, ledger))
}

fn dag_sim_case(tape: &Tape, plant: SchedulerPlant) -> Result<(), Broken<DagBroken>> {
    let (graph, all_ids, injected_failures) = build_synthetic_100_crate_dag(tape);
    let direct_roots: BTreeSet<String> = injected_failures.keys().cloned().collect();
    let expected_blocked = compute_expected_transitive_blocked(&graph, &direct_roots);

    let (executed_order, direct_map, blocked_map, ledger) = match plant {
        SchedulerPlant::None => {
            let (sched, exec, ledger) = run_dag_wave::<ShippedSchedulerPolicy>(
                &graph,
                &all_ids,
                &BTreeSet::new(),
                &injected_failures,
            )?;
            (exec, sched.direct_failures().clone(), sched.blocked_entries().clone(), ledger)
        }
        SchedulerPlant::SkipBlockedByPropagation => {
            let (sched, exec, ledger) = run_dag_wave::<SkipBlockedByPropagationPolicy>(
                &graph,
                &all_ids,
                &BTreeSet::new(),
                &injected_failures,
            )?;
            (exec, sched.direct_failures().clone(), sched.blocked_entries().clone(), ledger)
        }
    };

    // Invariant (a): Zero transitive dependents of failed roots were executed, and all are tagged blocked_by!
    let executed_set: BTreeSet<&str> = executed_order.iter().map(String::as_str).collect();
    let executed_blocked =
        expected_blocked.iter().filter(|id| executed_set.contains(id.as_str())).count();
    if executed_blocked > 0 || blocked_map.len() != expected_blocked.len() {
        return Err(Broken::Oracle(DagBroken::BlockedCrateExecutedOrMisranked {
            executed_blocked,
            expected_blocked: expected_blocked.len(),
            got_blocked: blocked_map.len(),
        }));
    }
    if !blocked_map.is_empty() {
        tape.reach(DagPoint::BlockedShortCircuited);
    }

    // Invariant (b): Cluster #1 has the highest `direct_failures + transitive_blocked` blast radius.
    let clusters = rank_clusters(&direct_map, &blocked_map, &BTreeMap::new());
    let max_radius = clusters.iter().map(|c| c.blast_radius).max().unwrap_or(0);
    let top_radius = clusters.first().map_or(0, |c| c.blast_radius);
    if top_radius != max_radius {
        return Err(Broken::Oracle(DagBroken::ClusterRankIncorrect { top_radius, max_radius }));
    }

    // Invariant (c): Ledger JSONL round-trip is exact.
    for entry in ledger.entries().values() {
        let line = entry.to_json_line();
        let decoded = LedgerEntry::from_json_line(&line)
            .map_err(|_| Broken::Oracle(DagBroken::LedgerRoundTripMismatch))?;
        if &decoded != entry {
            return Err(Broken::Oracle(DagBroken::LedgerRoundTripMismatch));
        }
    }

    // Invariant (d): `--frontier` skips 100% of already-passing crates (`skipped_passing > 0`),
    // and `--cluster <c1>` runs ONLY crates in `<c1>` + crates `blocked_by` them!
    let frontier_plan = ledger.plan_iteration(
        &all_ids,
        &IterationMode::Frontier,
        PassLayer::L2CheckTypeckBorrow,
        &graph,
        None,
    );
    if !frontier_plan.skipped_passing.is_empty() {
        tape.reach(DagPoint::FrontierSkippedPassing);
    }
    for id in &frontier_plan.to_run {
        if ledger.get(id).is_some_and(|e| e.passed_target(PassLayer::L2CheckTypeckBorrow)) {
            return Err(Broken::Oracle(DagBroken::FrontierReranPassing { reran: id.clone() }));
        }
    }

    if let Some(top_cluster) = clusters.first() {
        let cluster_plan = ledger.plan_iteration(
            &all_ids,
            &IterationMode::Cluster(top_cluster.cluster_id.clone()),
            PassLayer::L2CheckTypeckBorrow,
            &graph,
            None,
        );
        let expected_cluster_set: BTreeSet<String> = top_cluster
            .direct_failures
            .iter()
            .chain(top_cluster.transitive_blocked.iter())
            .cloned()
            .collect();
        let actual_cluster_set: BTreeSet<String> = cluster_plan.to_run.iter().cloned().collect();
        if !expected_cluster_set.is_subset(&actual_cluster_set) {
            return Err(Broken::Oracle(DagBroken::ClusterModeSelectionWrong {
                detail: format!(
                    "expected {:?} subset of {:?}",
                    expected_cluster_set, actual_cluster_set
                ),
            }));
        }

        // Invariant (e): Fixing Cluster #1 automatically unblocks its dependents on the next Frontier run!
        let mut remaining_failures = injected_failures.clone();
        for fixed_id in &top_cluster.direct_failures {
            remaining_failures.remove(fixed_id);
        }
        let prior_passed: BTreeSet<String> =
            frontier_plan.skipped_passing.iter().cloned().collect();
        let (sched2, _, _) = run_dag_wave::<ShippedSchedulerPolicy>(
            &graph,
            &frontier_plan.to_run,
            &prior_passed,
            &remaining_failures,
        )?;
        let expected_after_fix = compute_expected_transitive_blocked(
            &graph,
            &remaining_failures.keys().cloned().collect(),
        );
        if sched2.blocked_entries().len() != expected_after_fix.len() {
            return Err(Broken::Oracle(DagBroken::FixDidNotUnblock {
                still_blocked: sched2.blocked_entries().len(),
            }));
        }
        if sched2.blocked_entries().len() < blocked_map.len() {
            tape.reach(DagPoint::ClusterFixUnblocked);
        }
    }

    Ok(())
}

/// The invariant: leaf-first DAG scheduling never runs crates blocked by a failed dependency,
/// ranks Cluster #1 by true `direct + blocked` blast radius, skips 100% of passing crates in
/// Frontier mode, and automatically unblocks dependents when Cluster #1 is fixed.
#[test]
fn topological_dag_ledger_and_frontier_dst() {
    let cfg = Config::cases(32).must_reach_points(<DagPoint as Point>::IDS);
    check(cfg, |tape| dag_sim_case(tape, SchedulerPlant::None));
}

#[test]
fn the_oracle_catches_skip_blocked_by_propagation() {
    let cfg = Config::cases(32).must_reach_points(<DagPoint as Point>::IDS);
    controls(cfg, dag_sim_case);
}

// ---------------------------------------------------------------------------
// 2. Automated `ZIR`-Aware Perses Shrinker DST & Planted-Bug Control
// ---------------------------------------------------------------------------

struct AllowDifferentFingerprintPolicy;
impl ShrinkPolicy for AllowDifferentFingerprintPolicy {
    const ALLOW_DIFFERENT_FAILURE_FINGERPRINT: bool = true;
}

points! {
    enum PersesPoint {
        ShrankOver90Pct,
        HollowedBody,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PersesBroken {
    FingerprintDrifted {
        expected: String,
        got: Option<String>,
    },
    InvalidSyntaxProduced,
    InsufficientShrink {
        original_items: usize,
        minimized_items: usize,
    },
}

impl fmt::Display for PersesBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PersesBroken::FingerprintDrifted { expected, got } => {
                write!(f, "shrinker drifted from cluster {expected} to {got:?}")
            }
            PersesBroken::InvalidSyntaxProduced => {
                write!(f, "shrinker emitted syntactically invalid Rust")
            }
            PersesBroken::InsufficientShrink { original_items, minimized_items } => {
                write!(f, "shrinker left {minimized_items} of {original_items} items (expected <= 3)")
            }
        }
    }
}

plants! {
    enum PersesPlant breaks PersesBroken {
        None,
        AllowDifferentFailureFingerprint => PersesBroken::FingerprintDrifted { .. },
    }
}

/// Deterministic mock oracle modeling both a 2-item compiler bug trigger AND an unrelated
/// secondary error (missing dependency symbol / syntax error) so fingerprint drift is detectable!
struct SyntheticBugOracle {
    target_cluster: String,
    drift_cluster: String,
    alloc: blaze_own::Alloc<'static>,
}

impl ShrinkOracle for SyntheticBugOracle {
    type FailKind = FailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        _active_deps: &[String],
    ) -> OracleVerdict<FailKind> {
        let src = files.get("src/lib.rs").map_or("", String::as_str);
        if !zir_is_syntactically_valid(src, self.alloc) {
            return OracleVerdict {
                reproduced: true,
                cluster_id: Some("l0-syntax-deadbeef".to_owned()),
                fail_kind: FailKind::CompileError {
                    code: Some("syntax".to_owned()),
                    message_template: "syntax error".to_owned(),
                },
                valid_rust: Some(false),
                elapsed_ms: 1,
                fuel_used: 10,
                peak_rss_kb: 1_024,
            };
        }
        let has_trigger_struct = src.contains("struct TriggerSeed");
        let has_trigger_fn = src.contains("fn trigger_bug");
        if has_trigger_struct && has_trigger_fn {
            OracleVerdict {
                reproduced: true,
                cluster_id: Some(self.target_cluster.clone()),
                fail_kind: FailKind::CompileError {
                    code: Some("E0277".to_owned()),
                    message_template: "trait solver bug on TriggerSeed".to_owned(),
                },
                valid_rust: Some(true),
                elapsed_ms: 4,
                fuel_used: 500,
                peak_rss_kb: 4_096,
            }
        } else if has_trigger_fn && !has_trigger_struct {
            // Deleting `struct TriggerSeed` while keeping `fn trigger_bug` causes a DIFFERENT
            // compiler error (E0412 cannot find type `TriggerSeed`) — must NOT be accepted!
            OracleVerdict {
                reproduced: true,
                cluster_id: Some(self.drift_cluster.clone()),
                fail_kind: FailKind::CompileError {
                    code: Some("E0412".to_owned()),
                    message_template: "cannot find type `<id>`".to_owned(),
                },
                valid_rust: Some(false),
                elapsed_ms: 2,
                fuel_used: 200,
                peak_rss_kb: 2_048,
            }
        } else {
            OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust: Some(true),
                elapsed_ms: 1,
                fuel_used: 100,
                peak_rss_kb: 2_048,
            }
        }
    }
}

fn generate_50_item_noisy_rust(tape: &Tape) -> String {
    let trigger_pos_a = usize::try_from(tape.below(48, "trigger_struct_pos")).unwrap_or(5);
    let trigger_pos_b =
        (trigger_pos_a + 1 + usize::try_from(tape.below(48 - trigger_pos_a as u64, "trigger_fn_gap")).unwrap_or(1))
            .min(49);

    let mut out = String::new();
    for i in 0..50usize {
        if i == trigger_pos_a {
            let _ = writeln!(out, "/// Doc comment on trigger seed");
            let _ = writeln!(out, "#[derive(Clone, Copy)]");
            let _ = writeln!(out, "pub struct TriggerSeed {{ pub v: u32 }}\n");
        } else if i == trigger_pos_b {
            let _ = writeln!(out, "/// Doc comment on trigger fn");
            let _ = writeln!(out, "pub fn trigger_bug(s: TriggerSeed) -> u32 {{");
            let _ = writeln!(out, "    let a = s.v + 1;");
            let _ = writeln!(out, "    let b = a * 2;");
            let _ = writeln!(out, "    let c = b + 3;");
            let _ = writeln!(out, "    c");
            let _ = writeln!(out, "}}\n");
        } else {
            match i % 5 {
                0 => {
                    let _ = writeln!(out, "/// Noise helper {i}");
                    let _ = writeln!(out, "pub fn noise_fn_{i}(x: u32) -> u32 {{");
                    let _ = writeln!(out, "    let y = x.wrapping_add({i});");
                    let _ = writeln!(out, "    y.wrapping_mul(3)");
                    let _ = writeln!(out, "}}\n");
                }
                1 => {
                    let _ = writeln!(out, "#[derive(Debug)]");
                    let _ = writeln!(out, "pub struct NoiseStruct{i} {{ pub field: usize }}\n");
                }
                2 => {
                    let _ = writeln!(out, "pub enum NoiseEnum{i} {{ A, B(u8) }}\n");
                }
                3 => {
                    let _ = writeln!(out, "pub const NOISE_CONST_{i}: u64 = {};\n", i * 7);
                }
                _ => {
                    let _ = writeln!(out, "pub type NoiseAlias{i} = (u32, u64);\n");
                }
            }
        }
    }
    out
}

fn perses_sim_case(tape: &Tape, plant: PersesPlant) -> Result<(), Broken<PersesBroken>> {
    let alloc = blaze_own::testing::heap().alloc();
    let noisy_source = generate_50_item_noisy_rust(tape);
    let target_cluster = "l2-e0277-11223344".to_owned();
    let drift_cluster = "l1-e0412-99887766".to_owned();

    let mut oracle = SyntheticBugOracle {
        target_cluster: target_cluster.clone(),
        drift_cluster,
        alloc,
    };
    let target = ShrinkTarget::new(target_cluster.clone(), false);

    let report = match plant {
        PersesPlant::None => shrink_single_file_with_policy::<_, ShippedShrinkPolicy>(
            &noisy_source,
            &target,
            &mut oracle,
            alloc,
        ),
        PersesPlant::AllowDifferentFailureFingerprint => {
            shrink_single_file_with_policy::<_, AllowDifferentFingerprintPolicy>(
                &noisy_source,
                &target,
                &mut oracle,
                alloc,
            )
        }
    };

    if report.final_cluster_id.as_deref() != Some(target_cluster.as_str()) {
        return Err(Broken::Oracle(PersesBroken::FingerprintDrifted {
            expected: target_cluster,
            got: report.final_cluster_id,
        }));
    }
    if !zir_is_syntactically_valid(&report.source, alloc) {
        return Err(Broken::Oracle(PersesBroken::InvalidSyntaxProduced));
    }
    let items_after = zir_top_level_item_count(&report.source, alloc);
    if items_after > 3 || report.line_reduction_pct() < 90 {
        return Err(Broken::Oracle(PersesBroken::InsufficientShrink {
            original_items: report.original_items,
            minimized_items: items_after,
        }));
    }
    tape.reach(PersesPoint::ShrankOver90Pct);
    if report.source.contains("{ loop {} }") || report.source.contains("{ todo!() }") {
        tape.reach(PersesPoint::HollowedBody);
    }
    Ok(())
}

/// The invariant: `ZIR`-aware Perses shrinks a 50-item noisy Rust file to `<= 3` items (`>= 90%`
/// line reduction) while preserving syntax validity and the exact target `ClusterId`.
#[test]
fn perses_zir_shrinker_dst() {
    let cfg = Config::cases(16).must_reach_points(<PersesPoint as Point>::IDS);
    check(cfg, |tape| perses_sim_case(tape, PersesPlant::None));
}

#[test]
fn the_oracle_catches_allow_different_failure_fingerprint() {
    let cfg = Config::cases(16).must_reach_points(<PersesPoint as Point>::IDS);
    controls(cfg, perses_sim_case);
}

// ---------------------------------------------------------------------------
// 3. First-Class Perf / Fuel / RSS Anomaly Envelope + Perses Shrinker Test
// ---------------------------------------------------------------------------

struct PerfAnomalyMockOracle {
    budgets: AnomalyBudgets,
    alloc: blaze_own::Alloc<'static>,
}

impl ShrinkOracle for PerfAnomalyMockOracle {
    type FailKind = FailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        _active_deps: &[String],
    ) -> OracleVerdict<FailKind> {
        let src = files.get("src/lib.rs").map_or("", String::as_str);
        if !zir_is_syntactically_valid(src, self.alloc) {
            return OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust: Some(false),
                elapsed_ms: 1,
                fuel_used: 10,
                peak_rss_kb: 2_048,
            };
        }
        let loc = u64::try_from(src.lines().filter(|l| !l.trim().is_empty()).count()).unwrap_or(1);
        let has_exponential_trigger = src.contains("exponential_trait_blowup");
        let elapsed_ms = if has_exponential_trigger { 4_500 } else { 10 + loc / 10 };
        let peak_rss_kb = 24_576;
        let slowest_phase = "typeck";

        if let Some(fk) = evaluate_envelope(
            loc,
            elapsed_ms,
            peak_rss_kb,
            false,
            false,
            slowest_phase,
            self.budgets,
        ) {
            let cid = compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &fk, "perf_anomaly:typeck");
            OracleVerdict {
                reproduced: true,
                cluster_id: Some(cid),
                fail_kind: fk,
                valid_rust: Some(true),
                elapsed_ms,
                fuel_used: 950_000,
                peak_rss_kb,
            }
        } else {
            OracleVerdict {
                reproduced: false,
                cluster_id: None,
                fail_kind: FailKind::None,
                valid_rust: Some(true),
                elapsed_ms,
                fuel_used: 5_000,
                peak_rss_kb,
            }
        }
    }
}

#[test]
fn perf_rss_fuel_anomalies_classify_cluster_and_shrink_via_perses() {
    // 1. Parse realistic `.blaze/profile.txt` output for `slowest_phase` + `most resident`.
    let profile_sample = "\
phases       process start to runtime start 1200000 · runtime start to main 300000 · parse 15000000 · names 45000000 · typeck 4200000000 · in main 4260000000 (ns; done)
meter        accounted of the process's totals: instr 10 of 10 (100%) · most resident 512.0 MiB
";
    let metrics = parse_profile_metrics(profile_sample);
    assert_eq!(metrics.slowest_phase.as_deref(), Some("typeck"));
    assert_eq!(metrics.slowest_phase_ms, 4_200);
    assert_eq!(metrics.peak_rss_kb, 512 * 1024);

    let (fuel_used, fuel_exhausted) =
        parse_fuel_metrics("error: fuel exhausted after 1_000_000 operations (BLAZE_FUEL_LIMIT)");
    assert_eq!(fuel_used, 1_000_000);
    assert!(fuel_exhausted);

    // 2. Verify linear-envelope anomaly classification (PerfAnomaly, FuelBlowup, RssAnomaly, Timeout).
    let budgets = AnomalyBudgets::default();
    // Normal small crate: 20 LOC in 80ms -> well below min_anomaly_ms floor => None.
    assert_eq!(evaluate_envelope(20, 80, 32 * 1024, false, false, "typeck", budgets), None);
    // Slow crate: 2,000 LOC in 4,500ms (2,250 ms/kLOC > 500) => PerfAnomaly.
    let perf = evaluate_envelope(2_000, 4_500, 64 * 1024, false, false, "typeck", budgets);
    assert!(matches!(
        perf,
        Some(FailKind::PerfAnomaly { ref slowest_phase, ms_per_kloc: 2_250, fuel_exhausted: false })
        if slowest_phase == "typeck"
    ));
    // Fuel exhaustion => first-class PerfAnomaly with fuel_exhausted = true.
    let fuel = evaluate_envelope(200, 400, 32 * 1024, true, false, "borrowck", budgets);
    assert!(matches!(
        fuel,
        Some(FailKind::PerfAnomaly { ref slowest_phase, fuel_exhausted: true, .. })
        if slowest_phase == "borrowck"
    ));
    // RSS blowup: 1,000 LOC using 512 MiB (512 MiB/kLOC > 128) => RssAnomaly.
    let rss = evaluate_envelope(1_000, 300, 512 * 1024, false, false, "lto", budgets);
    assert!(matches!(
        rss,
        Some(FailKind::RssAnomaly { ref slowest_phase, rss_mb_per_kloc: 512, .. })
        if slowest_phase == "lto"
    ));
    // Timeout => Timeout clustered by slowest_phase.
    let to = evaluate_envelope(1_000, 60_000, 64 * 1024, false, true, "typeck", budgets);
    assert!(matches!(
        to,
        Some(FailKind::Timeout { ref slowest_phase, elapsed_ms: 60_000 })
        if slowest_phase == "typeck"
    ));

    // 3. Verify `ZIR` Perses shrinks a 50-item simulated slow crate down to <= 2 items while
    // preserving the exact `PerfAnomaly` ClusterId!
    let alloc = blaze_own::testing::heap().alloc();
    let mut slow_src = String::new();
    for i in 0..49usize {
        let _ = writeln!(slow_src, "pub fn benign_{i}(x: u64) -> u64 {{ x + {i} }}\n");
    }
    let _ = writeln!(
        slow_src,
        "pub fn slow_entry() -> usize {{\n    let harmless = 1;\n    let trigger = exponential_trait_blowup();\n    harmless + trigger\n}}\n"
    );
    let expected_fk = FailKind::PerfAnomaly {
        slowest_phase: "typeck".to_owned(),
        ms_per_kloc: 4_500,
        fuel_exhausted: false,
    };
    let target_cid =
        compute_cluster_id(PassLayer::L2CheckTypeckBorrow, &expected_fk, "perf_anomaly:typeck");
    let mut oracle = PerfAnomalyMockOracle { budgets, alloc };
    let target = ShrinkTarget::new(target_cid.clone(), true);
    let report = shrink_single_file(&slow_src, &target, &mut oracle, alloc);
    assert!(report.reproduced_originally);
    assert_eq!(report.final_cluster_id.as_deref(), Some(target_cid.as_str()));
    assert!(matches!(report.final_fail_kind, FailKind::PerfAnomaly { .. }));
    assert!(zir_is_syntactically_valid(&report.source, alloc));
    assert!(report.minimized_items <= 2, "got {} items:\n{}", report.minimized_items, report.source);
    assert!(report.source.contains("exponential_trait_blowup"));

    let header = format_minimized_repro(
        &report,
        &ReproHeaderMeta {
            original_crate: "slow-crate@0.1.0".to_owned(),
            cluster_id: target_cid.clone(),
            fail_layer: PassLayer::L2CheckTypeckBorrow.as_str().to_owned(),
            fail_kind_tag: "perf_anomaly".to_owned(),
            blast_radius: 17,
            direct_failures: 2,
            transitive_blocked: 15,
        },
    );
    assert!(header.contains(&format!("cluster_id: {target_cid}")));
    assert!(header.contains("blast_radius: 17 (direct=2, blocked=15)"));
}

// ---------------------------------------------------------------------------
// 4. CLI + Strict JSON Parity & Shared-CAS Local Mirror Unit Tests
// ---------------------------------------------------------------------------

#[test]
fn cli_and_json_parse_all_ledger_mirror_envelope_and_perses_options() {
    let cli = parse_cli_flags(&[
        "--frontier".to_owned(),
        "--top".to_owned(),
        "5000".to_owned(),
        "--sync-mirror".to_owned(),
        "mirror-cache".to_owned(),
        "--target-layer".to_owned(),
        "l3".to_owned(),
        "--max-ms-per-kloc".to_owned(),
        "400".to_owned(),
        "--min-anomaly-ms".to_owned(),
        "1200".to_owned(),
        "--max-rss-mb-per-kloc".to_owned(),
        "96".to_owned(),
        "--timeout-ms".to_owned(),
        "45000".to_owned(),
        "--shrink".to_owned(),
        "--shrink-top".to_owned(),
        "3".to_owned(),
        "--repro-dir".to_owned(),
        "tests/corpus_regressions".to_owned(),
    ])
    .expect("CLI flags should parse");
    assert_eq!(cli.source, Source::Top);
    assert_eq!(cli.limit, Some(5000));
    assert!(cli.shared_store, "5k ledger mode defaults to shared home store");
    assert_eq!(cli.harness.iteration, Some(IterationMode::Frontier));
    assert_eq!(cli.harness.target_layer, Some(PassLayer::L3Codegen));
    assert_eq!(cli.harness.budgets.max_ms_per_kloc, 400);
    assert_eq!(cli.harness.budgets.min_anomaly_ms, 1200);
    assert_eq!(cli.harness.budgets.max_rss_mb_per_kloc, 96);
    assert_eq!(cli.harness.budgets.timeout_ms, 45_000);
    assert!(cli.harness.shrink);
    assert_eq!(cli.harness.shrink_top, 3);
    assert_eq!(cli.harness.repro_dir, Path::new("tests/corpus_regressions"));

    let cluster_cli =
        parse_cli_flags(&["--cluster".to_owned(), "l2-e0277-deadbeef".to_owned()])
            .expect("cluster CLI");
    assert_eq!(
        cluster_cli.harness.iteration,
        Some(IterationMode::Cluster("l2-e0277-deadbeef".to_owned()))
    );

    let repros_cli = parse_cli_flags(&["--repros-only".to_owned()]).expect("repros-only CLI");
    assert_eq!(repros_cli.harness.iteration, Some(IterationMode::ReprosOnly));

    let sweep_cli = parse_cli_flags(&["--full-sweep".to_owned()]).expect("full-sweep CLI");
    assert_eq!(sweep_cli.harness.iteration, Some(IterationMode::FullSweep));

    let json_val = json::parse(
        r#"{
            "iteration": "cluster",
            "cluster": "perf-typeck-12345678",
            "top": 2500,
            "max_ms_per_kloc": 350,
            "min_anomaly_ms": 1000,
            "max_rss_mb_per_kloc": 64,
            "timeout_ms": 30000,
            "shrink": true,
            "shrink_top": 10
        }"#,
    )
    .expect("json parse");
    let parsed = input::of::<Args>(&json_val, "").expect("strict Args parse");
    assert_eq!(parsed.limit, Some(2500));
    assert_eq!(
        parsed.harness.iteration,
        Some(IterationMode::Cluster("perf-typeck-12345678".to_owned()))
    );
    assert_eq!(parsed.harness.budgets.max_ms_per_kloc, 350);
    assert!(parsed.harness.shrink);
    assert_eq!(parsed.harness.shrink_top, 10);
}

#[test]
fn local_mirror_serves_cached_tarballs_without_network() {
    let tmp = TempDir::new("blaze-corpus-mirror-unit-").expect("tempdir");
    let mirror_dir = tmp.path();
    let tarball = mirror_dir.join("serde-1.0.219.crate");
    std::fs::write(&tarball, b"dummy-tarball-bytes").expect("write tarball");
    assert_eq!(mirror::find_tarball(mirror_dir, "serde", "1.0.219"), Some(tarball));
    assert_eq!(mirror::find_tarball(mirror_dir, "missing", "0.1.0"), None);
    assert_eq!(mirror::find_tarball(mirror_dir, "../escape", "1.0.0"), None);
}

// ---------------------------------------------------------------------------
// 5. --rank-range Sharding, --seed-home Hardlink Isolation, and merge-reports
// ---------------------------------------------------------------------------

#[test]
fn rank_range_parses_slices_disjointly_and_sizes_effective_limit() {
    let first_half = RankRange::parse("1..501").expect("valid 1..501");
    let second_half = RankRange::parse("501..1001").expect("valid 501..1001");
    assert_eq!(first_half.format(), "1..501");
    assert_eq!(first_half.required_len(), 500);
    assert_eq!(second_half.required_len(), 1000);

    for bad in ["0..10", "10..10", "10..5", "1..=5", "1..", "..5", "abc", "1..2..3", "-1..5"] {
        assert!(RankRange::parse(bad).is_err(), "expected {bad:?} to be rejected");
    }

    // Verify exact disjoint half-open partition via CLI + load_suite_specs on a ranked list.
    let tmp = TempDir::new("blaze-corpus-rank-range-").expect("tempdir");
    let list_path = tmp.path().join("top6.txt");
    std::fs::write(
        &list_path,
        "alpha 1.0.0\nbeta 1.0.0\ngamma 1.0.0\ndelta 1.0.0\nepsilon 1.0.0\nzeta 1.0.0\n",
    )
    .expect("write list");

    let args_a = parse_cli_flags(&[
        "--list".to_owned(),
        list_path.display().to_string(),
        "--rank-range".to_owned(),
        "1..4".to_owned(),
    ])
    .expect("parse shard A");
    let args_b = parse_cli_flags(&[
        "--list".to_owned(),
        list_path.display().to_string(),
        "--rank-range".to_owned(),
        "4..7".to_owned(),
    ])
    .expect("parse shard B");

    let specs_a = load_suite_specs(&args_a, tmp.path(), &[]).expect("load shard A");
    let specs_b = load_suite_specs(&args_b, tmp.path(), &[]).expect("load shard B");
    let names_a: Vec<&str> = specs_a.iter().map(|s| s.name.as_str()).collect();
    let names_b: Vec<&str> = specs_b.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(names_a, vec!["alpha", "beta", "gamma"]);
    assert_eq!(names_b, vec!["delta", "epsilon", "zeta"]);

    // Verify `--source top --rank-range 501..1001` automatically sizes effective_limit to 1000.
    let top_args = parse_cli_flags(&[
        "--source".to_owned(),
        "top".to_owned(),
        "--rank-range".to_owned(),
        "501..1001".to_owned(),
    ])
    .expect("parse top rank-range");
    assert_eq!(top_args.effective_limit(), Some(1000));

    // Verify strict JSON parity for rank_range and seed_home.
    let seed_str = tmp.path().join("prewarmed-seed").display().to_string();
    let seed_json = json::to_string(&json::text(&seed_str));
    let json_text = format!(
        r#"{{
            "source": "top",
            "rank_range": "501..1001",
            "seed_home": {seed_json},
            "shared_store": false
        }}"#
    );
    let json_val = json::parse(&json_text).expect("json parse");
    let parsed = input::of::<Args>(&json_val, "").expect("Args parse");
    assert_eq!(parsed.rank_range, Some(second_half));
    assert_eq!(parsed.seed_home.as_deref(), Some(Path::new(&seed_str)));
    assert_eq!(parsed.effective_limit(), Some(1000));

    // --seed-home + --shared-store must fail loudly.
    let bad_shared = parse_cli_flags(&[
        "--shared-store".to_owned(),
        "--seed-home".to_owned(),
        seed_str,
    ]);
    assert!(bad_shared.is_err());
}

#[test]
fn seed_home_hardlinks_shelves_with_per_shard_write_isolation() {
    let tmp = TempDir::new("blaze-corpus-seed-home-").expect("tempdir");
    let seed_home = tmp.path().join("seed-bhome");
    let nc_v1 = seed_home.join("native-code-v1");
    let nc_v2_deps = seed_home.join("native-code-v2").join("deps");
    let sysroot = seed_home.join(blaze_paths::home::names::NATIVE_SYSROOT).join("k0");
    let tc_bin = seed_home.join(blaze_paths::home::names::TOOLCHAIN).join("bin");
    for d in [&nc_v1, &nc_v2_deps, &sysroot, &tc_bin] {
        std::fs::create_dir_all(d).expect("mkdir");
    }
    let seed_v1_file = nc_v1.join("std.bin");
    let seed_v2_file = nc_v2_deps.join("syn.bin");
    let seed_sysroot_file = sysroot.join("stage_names_exp.bin");
    let seed_tc_file = tc_bin.join("clang-23");
    std::fs::write(&seed_v1_file, b"prewarmed-std-v1").expect("write v1");
    std::fs::write(&seed_v2_file, b"prewarmed-syn-v2").expect("write v2");
    std::fs::write(&seed_sysroot_file, b"prewarmed-sysroot").expect("write sysroot");
    std::fs::write(&seed_tc_file, b"clang-binary").expect("write clang");
    #[cfg(unix)]
    std::os::unix::fs::symlink("clang-23", tc_bin.join("clang")).expect("relative symlink");

    // Also test resolve_seed_blaze_home on both direct BLAZE_HOME and parent-with-.blaze.
    assert_eq!(resolve_seed_blaze_home(&seed_home).expect("direct"), seed_home);
    let parent_home = tmp.path().join("parent-home");
    std::fs::create_dir_all(parent_home.join(".blaze").join("native-code-v1")).expect("nested");
    assert_eq!(
        resolve_seed_blaze_home(&parent_home).expect("nested"),
        parent_home.join(".blaze")
    );

    let shard0 = tmp.path().join("home-shard-0");
    let shard1 = tmp.path().join("home-shard-1");
    let n0 = seed_shard_from_home(&seed_home, &shard0).expect("seed shard 0");
    let n1 = seed_shard_from_home(&seed_home, &shard1).expect("seed shard 1");
    assert_eq!(n0, 4);
    assert_eq!(n1, 4);

    let s0_v1 = shard0.join(".blaze").join("native-code-v1").join("std.bin");
    let s1_v1 = shard1.join(".blaze").join("native-code-v1").join("std.bin");
    let s0_v2 = shard0.join(".blaze").join("native-code-v2").join("deps").join("syn.bin");
    let s1_tc = shard1.join(".blaze").join("toolchain").join("bin").join("clang-23");
    assert_eq!(std::fs::read(&s0_v1).expect("read s0"), b"prewarmed-std-v1");
    assert_eq!(std::fs::read(&s0_v2).expect("read s0 v2"), b"prewarmed-syn-v2");
    assert_eq!(std::fs::read(&s1_tc).expect("read s1 tc"), b"clang-binary");

    // Verify true hardlinks (shared inode, link count == 3) on Unix.
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let m_seed = std::fs::metadata(&seed_v1_file).expect("meta seed");
        let m_s0 = std::fs::metadata(&s0_v1).expect("meta s0");
        let m_s1 = std::fs::metadata(&s1_v1).expect("meta s1");
        assert_eq!(m_seed.ino(), m_s0.ino());
        assert_eq!(m_seed.ino(), m_s1.ino());
        assert_eq!(m_seed.nlink(), 3);
        let link_target =
            std::fs::read_link(shard0.join(".blaze").join("toolchain").join("bin").join("clang"))
                .expect("read_link");
        assert_eq!(link_target, Path::new("clang-23"));
    }

    // Per-shard write isolation:
    // (a) A newly created file in shard 0 must not leak into seed_home or shard 1.
    let s0_new = shard0.join(".blaze").join("native-code-v1").join("only-shard-0.bin");
    std::fs::write(&s0_new, b"shard-0-only").expect("write new file in shard 0");
    assert!(!seed_home.join("native-code-v1").join("only-shard-0.bin").exists());
    assert!(!shard1.join(".blaze").join("native-code-v1").join("only-shard-0.bin").exists());

    // (b) Atomic temp+rename replacement in shard 0 must leave seed_home and shard 1 untouched.
    let s0_tmp = shard0.join(".blaze").join("native-code-v1").join("std.bin.tmp");
    std::fs::write(&s0_tmp, b"shard-0-replaced").expect("write tmp");
    std::fs::rename(&s0_tmp, &s0_v1).expect("atomic rename");
    assert_eq!(std::fs::read(&s0_v1).expect("read replaced"), b"shard-0-replaced");
    assert_eq!(std::fs::read(&seed_v1_file).expect("seed intact"), b"prewarmed-std-v1");
    assert_eq!(std::fs::read(&s1_v1).expect("shard 1 intact"), b"prewarmed-std-v1");

    // (c) Deleting a file in shard 0 leaves seed_home and shard 1 intact.
    std::fs::remove_file(&s0_v2).expect("remove in shard 0");
    assert!(seed_v2_file.is_file());
    assert!(shard1.join(".blaze").join("native-code-v2").join("deps").join("syn.bin").is_file());
}

#[test]
fn merge_reports_combines_disjoint_shards_and_rejects_duplicates() {
    let tmp = TempDir::new("blaze-corpus-merge-").expect("tempdir");
    let row_a = CrateResult {
        name: "serde".to_owned(),
        version: "1.0.219".to_owned(),
        status: Status::Ok,
        exit_code: 0,
        wall_ms: 150,
        warm_ms: None,
        rss_bytes: 12_000_000,
        first_error: String::new(),
        signature: "ok".to_owned(),
    };
    let row_b = CrateResult {
        name: "tokio".to_owned(),
        version: "1.44.0".to_owned(),
        status: Status::CompileErr,
        exit_code: 1,
        wall_ms: 420,
        warm_ms: None,
        rss_bytes: 40_000_000,
        first_error: "error[E0277]: missing trait".to_owned(),
        signature: "error[E0277]: missing trait".to_owned(),
    };

    let meta_a = ReportMeta {
        blaze_version: "blaze 0.20261215".to_owned(),
        source: Source::Top,
        kind: Kind::Check,
        mode: Mode::Auto,
        jobs: 8,
        blaze_workers: 2,
        store_shards: 8,
        timeout_secs: 60,
        total_target: 1,
        resumed_count: 0,
        total_wall_ms: 12_000,
        peak_tmpfs_bytes: 2_000_000,
        gc_runs: 1,
        halted_reason: None,
    };
    let meta_b = ReportMeta {
        total_wall_ms: 15_500,
        peak_tmpfs_bytes: 3_500_000,
        gc_runs: 2,
        ..meta_a.clone()
    };
    let render_args = Args::default();
    let rep_a = tmp.path().join("shard-a.json");
    let rep_b = tmp.path().join("shard-b.json");
    std::fs::write(&rep_a, render_json_report(&[row_a.clone()], &meta_a, &render_args, None))
        .expect("write rep_a");
    std::fs::write(&rep_b, render_json_report(&[row_b.clone()], &meta_b, &render_args, None))
        .expect("write rep_b");

    let parsed_cli = parse_merge_reports_flags(&[
        rep_a.display().to_string(),
        rep_b.display().to_string(),
        "--report".to_owned(),
        tmp.path().join("merged.md").display().to_string(),
        "--json-report".to_owned(),
        tmp.path().join("merged.json").display().to_string(),
    ])
    .expect("parse merge-reports flags");
    assert_eq!(parsed_cli.inputs.len(), 2);

    let (merged, merged_meta) = merge_report_files(&parsed_cli.inputs).expect("merge JSON reports");
    assert_eq!(merged, vec![row_a.clone(), row_b.clone()]);
    assert_eq!(merged_meta.total_target, 2);
    assert_eq!(merged_meta.total_wall_ms, 15_500);
    assert_eq!(merged_meta.peak_tmpfs_bytes, 3_500_000);
    assert_eq!(merged_meta.gc_runs, 3);

    // Duplicate crate across overlapping shards must be refused loudly.
    assert!(merge_report_files(&[rep_a.clone(), rep_a]).is_err());

    // Pure JSONL checkpoint merge also works seamlessly.
    let ckpt_a = tmp.path().join("a.jsonl");
    let ckpt_b = tmp.path().join("b.jsonl");
    append_checkpoint(&ckpt_a, &row_a).expect("ckpt a");
    append_checkpoint(&ckpt_b, &row_b).expect("ckpt b");
    let (merged_jsonl, _) = merge_report_files(&[ckpt_a, ckpt_b]).expect("merge JSONL");
    assert_eq!(merged_jsonl, vec![row_a, row_b]);
}
