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
    Args, Source, TempDir, input, json, must_ok, parse_cli_flags,
    ledger::{
        AnomalyBudgets, CompilerLayer, CorpusLedger, FailKind, IterationMode, LedgerEntry, PassLayer, crate_id,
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
    LedgerDecode(String),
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
                write!(f, "cluster #1 blast_radius={top_radius}, expected max_radius={max_radius}")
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
            DagBroken::LedgerDecode(e) => write!(f, "ledger JSONL decode failed: {e}"),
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

    // Two independent leaves share a compiler bug. A third has a distinct error.
    // Prefer leaves with consumers so the oracle exercises overlapping closures.
    let mut leaves: Vec<_> = all_ids.iter().take(25).collect();
    leaves.sort_by_key(|id| std::cmp::Reverse(graph.rdeps_of(id).len()));
    let [first, second, third, ..] = leaves.as_slice() else {
        panic!("synthetic DAG needs at least three leaves");
    };
    let root_failures = [(*first, "E0277"), (*second, "E0308"), (*third, "E0277")]
        .into_iter()
        .map(|(id, code)| (id.clone(), synthetic_failure(id, code)))
        .collect();
    (graph, all_ids, root_failures)
}

fn synthetic_failure(id: &str, code: &str) -> DirectFailure {
    let fail_kind = FailKind::CompileError {
        code: Some(code.to_owned()),
        message_template: "synthetic type error".to_owned(),
    };
    let signature = format!("error[{code}]: synthetic type error");
    let fail_layer = PassLayer::L2CheckTypeckBorrow;
    DirectFailure {
        blocked_dependents: true,
        compiler_layer: CompilerLayer::L2TypeckBorrow,
        suspected_compiler_crate: "blaze-typeck".to_owned(),
        root_failing_crate: None,
        loc: 1_000,
        crate_id: id.to_owned(),
        fail_layer,
        cluster_id: compute_cluster_id(fail_layer, &fail_kind, &signature),
        fail_kind,
        signature,
        elapsed_ms: 45,
    }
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

    let sim_entry = |name: &str, ver: &str| LedgerEntry {
        crate_name: name.to_owned(),
        crate_version: ver.to_owned(),
        pass_layer: PassLayer::L2CheckTypeckBorrow,
        first_fail_layer: None,
        fail_kind: FailKind::None,
        cluster_id: None,
        blocked_by: None,
        repro_path: None,
        compiler_build_id: "sim-build-1".to_owned(),
        blaze_binary_digest: "digest-1".to_owned(),
        source_rev: None,
        execution_profile: "check".to_owned(),
        compiler_layer: CompilerLayer::L2TypeckBorrow,
        suspected_compiler_crate: "blaze-typeck".to_owned(),
        root_failing_crate: None,
        promotion_outcome: None,
        check_passed: true,
        build_passed: false,
        test_passed: false,
        loc: 200,
        elapsed_ms: 20,
        peak_rss_kb: 16_384,
        fuel_used: 5_000,
        fuel_exhausted: false,
        slowest_phase: Some("typeck".to_owned()),
        first_error: String::new(),
        signature: "ok".to_owned(),
    };

    for id in prior_passed {
        let (name, ver) = id.rsplit_once('@').unwrap_or((id.as_str(), "1.0.0"));
        ledger.upsert(sim_entry(name, ver));
    }

    while let Some(id) = sched.next_ready() {
        // Verify topological order: in shipped mode, every in-corpus dep must already be passed.
        if let Some(node) = graph.node(&id).filter(|_| !P::SKIP_BLOCKED_BY_PROPAGATION) {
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
            sched.mark_failed(fail_info.clone());
            ledger.upsert(LedgerEntry {
                pass_layer: fail_info.fail_layer.prior_layer(),
                first_fail_layer: Some(fail_info.fail_layer),
                fail_kind: fail_info.fail_kind.clone(),
                cluster_id: Some(fail_info.cluster_id.clone()),
                check_passed: false,
                loc: 1_000,
                elapsed_ms: fail_info.elapsed_ms,
                peak_rss_kb: 32_768,
                fuel_used: 12_000,
                fuel_exhausted: false,
                slowest_phase: fail_info.fail_kind.slowest_phase().map(str::to_owned),
                first_error: fail_info.signature.clone(),
                signature: fail_info.signature.clone(),
                ..sim_entry(name, ver)
            });
        } else {
            sched.mark_passed(&id);
            ledger.upsert(LedgerEntry { elapsed_ms: 15, fuel_used: 3_000, ..sim_entry(name, ver) });
            passed_so_far.insert(id);
        }
    }
    sched.reconcile_blockers();
    // Only the final map knows the canonical blocker after all completions.
    for blk in sched.blocked_entries().values() {
        let (bn, bv) = blk.crate_id.rsplit_once('@').unwrap_or((blk.crate_id.as_str(), "1.0.0"));
        ledger.upsert(LedgerEntry {
            pass_layer: PassLayer::None,
            first_fail_layer: Some(blk.root_fail_layer),
            fail_kind: FailKind::BlockedBy { root_crate: blk.blocked_by.clone() },
            cluster_id: Some(blk.root_cluster_id.clone()),
            blocked_by: Some(blk.blocked_by.clone()),
            root_failing_crate: Some(blk.blocked_by.clone()),
            check_passed: false,
            loc: 0,
            elapsed_ms: 0,
            peak_rss_kb: 0,
            fuel_used: 0,
            fuel_exhausted: false,
            slowest_phase: None,
            first_error: "blocked".to_owned(),
            signature: "blocked".to_owned(),
            ..sim_entry(bn, bv)
        });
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

    // Invariant (b): independently walk each injected root in lexical order. Shared
    // consumers belong to the first blocker even if the second finishes earlier.
    let mut claimed = BTreeSet::new();
    let mut impact = BTreeMap::<String, BTreeSet<String>>::new();
    for (root, failure) in &injected_failures {
        let members = impact.entry(failure.cluster_id.clone()).or_default();
        members.insert(root.clone());
        for dependent in compute_expected_transitive_blocked(&graph, &BTreeSet::from([root.clone()])) {
            if claimed.insert(dependent.clone()) {
                members.insert(dependent);
            }
        }
    }
    let max_radius = impact.values().map(BTreeSet::len).max().unwrap_or(0);
    let clusters = rank_clusters(&direct_map, &blocked_map, &BTreeMap::new());
    let top_radius = clusters.first().map_or(0, |c| c.blast_radius);
    if top_radius != max_radius {
        return Err(Broken::Oracle(DagBroken::ClusterRankIncorrect { top_radius, max_radius }));
    }
    let ranked_impact: BTreeMap<_, _> = clusters.iter().map(|cluster| {
        let members: BTreeSet<_> = cluster.direct_failures.iter()
            .chain(&cluster.transitive_blocked)
            .cloned()
            .collect();
        (cluster.cluster_id.clone(), members)
    }).collect();
    if ranked_impact != impact || clusters.len() != impact.len() || clusters.iter().any(|cluster| {
        cluster.unique_crates_unblocked != cluster.blast_radius
            || impact.get(&cluster.cluster_id).map(BTreeSet::len) != Some(cluster.blast_radius)
    }) {
        return Err(Broken::Oracle(DagBroken::ClusterModeSelectionWrong {
            detail: format!("expected impact {impact:?}, got {ranked_impact:?}"),
        }));
    }

    // Invariant (c): Ledger JSONL round-trip is exact.
    for entry in ledger.entries().values() {
        let line = entry.to_json_line();
        let decoded = LedgerEntry::from_json_line(&line)
            .map_err(|e| Broken::Oracle(DagBroken::LedgerDecode(e)))?;
        if &decoded != entry {
            return Err(Broken::Oracle(DagBroken::LedgerRoundTripMismatch));
        }
    }

    // Invariant (d): `--frontier` skips 100% of already-passing crates (`skipped_passing > 0`),
    // and `--cluster <c1>` runs ONLY crates in `<c1>` + crates `blocked_by` them!
    let profiles = all_ids.iter().map(|id| (id.clone(), "check".to_owned())).collect();
    let frontier_plan = ledger.plan_iteration(
        &all_ids,
        &IterationMode::Frontier,
        "digest-1",
        &profiles,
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
            "digest-1",
            &profiles,
            PassLayer::L2CheckTypeckBorrow,
            &graph,
            None,
        );
        // Selection follows all reverse edges, including consumers attributed to
        // another canonical blocker in the ranking.
        let fixed_roots: BTreeSet<_> = injected_failures.values()
            .filter(|failure| failure.cluster_id == top_cluster.cluster_id)
            .map(|failure| failure.crate_id.clone())
            .collect();
        let mut expected_cluster_set = compute_expected_transitive_blocked(&graph, &fixed_roots);
        expected_cluster_set.extend(fixed_roots.iter().cloned());
        let actual_cluster_set: BTreeSet<String> = cluster_plan.to_run.iter().cloned().collect();
        if actual_cluster_set != expected_cluster_set || cluster_plan.to_run.len() != expected_cluster_set.len() {
            return Err(Broken::Oracle(DagBroken::ClusterModeSelectionWrong {
                detail: format!("expected {expected_cluster_set:?}, got {actual_cluster_set:?}"),
            }));
        }

        // Invariant (e): Fixing Cluster #1 automatically unblocks its dependents on the next Frontier run!
        let mut remaining_failures = injected_failures.clone();
        for fixed_id in &fixed_roots {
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

#[test]
fn sparse_graph_resolves_host_and_default_feature_edges() -> Result<(), String> {
    let tmp = must_ok(TempDir::new("corpus-index-"), "offline sparse index");
    let index = super::SparseIndexCache::new(tmp.path().to_owned(), true);
    let specs = ["app", "enabled", "disabled", "win", "linux", "wasm", "dev"].map(|name| {
        super::CrateSpec::registry(name.to_owned(), "1.0.0".to_owned(), None)
    });
    for spec in &specs {
        let record = if spec.name == "app" {
            concat!(
                r#"{"name":"app","vers":"1.0.0","features":{"default":["extra"],"extra":["dep:alias","disabled?/weak"]},"deps":["#,
                r#"{"name":"alias","package":"enabled","optional":true},"#,
                r#"{"name":"disabled","optional":true},"#,
                r#"{"name":"win","target":"cfg(windows)"},"#,
                r#"{"name":"linux","target":"cfg(target_os = \"linux\")"},"#,
                r#"{"name":"wasm","target":"cfg(target_arch = \"wasm32\")"},"#,
                r#"{"name":"dev","kind":"dev"}]}"#,
            ).to_owned()
        } else {
            format!(r#"{{"name":"{}","vers":"1.0.0","deps":[]}}"#, spec.name)
        };
        let path = tmp.path().join(format!("{}.ndjson", spec.name));
        std::fs::write(&path, record).map_err(|error| format!("write {}: {error}", path.display()))?;
    }
    let graph = DepGraph::from_sparse_index(&specs, &index);
    let app = graph.node("app@1.0.0").ok_or("missing app node")?;
    let mut expected = BTreeSet::from(["enabled@1.0.0"]);
    if cfg!(windows) {
        expected.insert("win@1.0.0");
    }
    if cfg!(target_os = "linux") {
        expected.insert("linux@1.0.0");
    }
    if cfg!(target_arch = "wasm32") {
        expected.insert("wasm@1.0.0");
    }
    assert_eq!(app.deps.iter().map(String::as_str).collect::<BTreeSet<_>>(), expected);
    Ok(())
}

#[test]
fn concurrent_blockers_have_one_stable_owner_through_shared_descendants() {
    let mut graph = DepGraph::new();
    let selected = ["a", "b", "shared", "downstream"].map(str::to_owned);
    for id in ["a", "b"] {
        graph.add_crate(id.to_owned(), 1, vec![]);
    }
    graph.add_crate("shared".to_owned(), 1, vec!["a".to_owned(), "b".to_owned()]);
    graph.add_crate("downstream".to_owned(), 1, vec!["shared".to_owned()]);
    graph.finalize();

    let a = synthetic_failure("a", "E0277");
    let b = synthetic_failure("b", "E0308");
    let fetch = DirectFailure {
        fail_kind: FailKind::FetchError { reason: "offline".to_owned() },
        cluster_id: a.crate_id.clone(),
        ..a.clone()
    };
    for (expected, order) in [(&a, [&a, &b]), (&a, [&b, &a]), (&fetch, [&fetch, &b]), (&fetch, [&b, &fetch])] {
        let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new(
            graph.clone(), &selected, &BTreeSet::new(),
        );
        assert_eq!(sched.next_ready().as_deref(), Some("a"));
        assert_eq!(sched.next_ready().as_deref(), Some("b"));
        for failure in order {
            sched.mark_failed(failure.clone());
        }
        sched.reconcile_blockers();
        assert!(sched.is_done());
        assert_eq!(sched.blocked_entries().len(), 2);
        for id in ["shared", "downstream"] {
            assert_eq!(sched.blocking_failure(id), Some(expected));
            let entry = sched.blocked_entries().get(id);
            assert_eq!(entry.map(|e| &e.blocked_by), Some(&a.crate_id));
            assert_eq!(entry.map(|e| &e.root_cluster_id), Some(&expected.cluster_id));
        }
    }
}

#[test]
fn root_resolution_breaks_cycles_without_promoting_incoming_victims() {
    let failures = [("a", "c"), ("b", "c"), ("c", "b")].map(|(id, cause)| {
        let mut failure = synthetic_failure(id, "E0277");
        failure.root_failing_crate = Some(cause.to_owned());
        (id.to_owned(), failure)
    });
    let failures = BTreeMap::from(failures);
    for start in failures.keys() {
        assert_eq!(super::scheduler::resolve_root(start, &failures), "b");
    }
}

#[test]
fn resource_anomalies_preserve_the_dependency_decision() {
    let mut graph = DepGraph::new();
    let selected = ["lib", "app"].map(str::to_owned);
    graph.add_crate("lib".to_owned(), 1, vec![]);
    graph.add_crate("app".to_owned(), 1, vec!["lib".to_owned()]);
    graph.finalize();

    for fail_kind in [
        FailKind::TestFail { message_template: "assertion failed".to_owned() },
        FailKind::PerfAnomaly {
            slowest_phase: "typeck".to_owned(),
            ms_per_kloc: 4_200,
            fuel_exhausted: false,
        },
        FailKind::RssAnomaly {
            slowest_phase: "typeck".to_owned(),
            rss_mb_per_kloc: 512,
            peak_rss_kb: 524_288,
        },
    ] {
        let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new(
            graph.clone(), &selected, &BTreeSet::new(),
        );
        assert_eq!(sched.next_ready().as_deref(), Some("lib"));
        let mut failure = synthetic_failure("lib", "E0277");
        if matches!(fail_kind, FailKind::TestFail { .. }) {
            failure.fail_layer = PassLayer::L4TestParity;
            failure.compiler_layer = CompilerLayer::L6TestFail;
        }
        failure.signature = fail_kind.tag().to_owned();
        failure.cluster_id = compute_cluster_id(failure.fail_layer, &fail_kind, &failure.signature);
        failure.fail_kind = fail_kind;
        failure.blocked_dependents = false;
        sched.mark_failed_nonblocking(failure.clone());
        assert_eq!(sched.direct_failures().get("lib"), Some(&failure));
        assert!(sched.blocked_entries().is_empty());
        assert_eq!(sched.next_ready().as_deref(), Some("app"));
        sched.mark_passed("app");
        assert!(sched.is_done());
    }

    let mut sched = TopoScheduler::<ShippedSchedulerPolicy>::new(graph, &selected, &BTreeSet::new());
    assert_eq!(sched.next_ready().as_deref(), Some("lib"));
    sched.mark_failed(DirectFailure {
        fail_kind: FailKind::PerfAnomaly {
            slowest_phase: "check".to_owned(), ms_per_kloc: 0, fuel_exhausted: true,
        },
        ..synthetic_failure("lib", "fuel")
    });
    sched.reconcile_blockers();
    assert!(sched.blocking_failure("app").is_some_and(DirectFailure::can_block_build));
    let clusters = rank_clusters(sched.direct_failures(), sched.blocked_entries(), &BTreeMap::new());
    assert_eq!(clusters.first().map(|c| c.blast_radius), Some(2));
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
                // No reference compiler here. Only the fingerprint catches drift.
                valid_rust: None,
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
    let trigger_pos_a = tape.below(48, "trigger_struct_pos");
    let trigger_pos_b = trigger_pos_a + 1 + tape.below(48 - trigger_pos_a, "trigger_fn_gap");

    let mut out = String::new();
    for i in 0..50 {
        if i == trigger_pos_a {
            out.push_str(
                "/// Doc comment on trigger seed\n#[derive(Clone, Copy)]\npub struct TriggerSeed { pub v: u32 }\n\n",
            );
        } else if i == trigger_pos_b {
            out.push_str(
                "/// Doc comment on trigger fn\npub fn trigger_bug(s: TriggerSeed) -> u32 {\n    let a = s.v + 1;\n    let b = a * 2;\n    let c = b + 3;\n    c\n}\n\n",
            );
        } else {
            let written = match i % 5 {
                0 => writeln!(
                    out,
                    "/// Noise helper {i}\npub fn noise_fn_{i}(x: u32) -> u32 {{\n    let y = x.wrapping_add({i});\n    y.wrapping_mul(3)\n}}\n",
                ),
                1 => writeln!(
                    out,
                    "#[derive(Debug)]\npub struct NoiseStruct{i} {{ pub field: usize }}\n",
                ),
                2 => writeln!(out, "pub enum NoiseEnum{i} {{ A, B(u8) }}\n"),
                3 => writeln!(out, "pub const NOISE_CONST_{i}: u64 = {};\n", i * 7),
                _ => writeln!(out, "pub type NoiseAlias{i} = (u32, u64);\n"),
            };
            must_ok(written, "format synthetic item");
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
fn prereleases_require_an_explicit_comparator_for_the_same_release() -> Result<(), &'static str> {
    let ver = super::SemVer::parse("1.2.3-beta.2").ok_or("invalid prerelease fixture")?;
    for req in ["*", "^1.2.2-alpha", ">=1.2.2, <1.2.4-alpha", ">=1.2.2+build-tag"] {
        assert!(!super::semver_matches(req, &ver), "{req}");
    }
    for req in ["=1.2.3-beta.2", ">=1.2.3-alpha, <2", ">=1.0.0, <1.2.3-rc"] {
        assert!(super::semver_matches(req, &ver), "{req}");
    }
    assert!(!super::semver_matches(">=1.2.3-rc, <2", &ver));
    Ok(())
}

#[test]
fn platform_diagnostics_must_name_a_foreign_target() {
    for message in [
        "error: unsupported platform macos",
        "error: unsupported target aarch64-apple-darwin",
        "error: only supported on windows or macos",
        "error: unsupported target_arch",
        "error: windows-sys: unsupported target",
    ] {
        assert!(!super::is_platform_skip(message, "macos"), "{message}");
    }
    assert!(super::is_platform_skip("error: only supported on windows", "macos"));
}

#[test]
fn confirmed_test_failures_outrank_backend_names() {
    use super::{Kind, Status, ledger::{PromotionStage, classify_compiler_layer}};
    let failure = FailKind::CompileError { code: None, message_template: String::new() };
    for output in [
        "test linker ... FAILED\ntest result: FAILED. 1 failed",
        "failures:\nthread 'linker' panicked at src/lib.rs:5: ld: wrong output",
    ] {
        for stage in [None, Some(PromotionStage::L3Test)] {
            assert_eq!(
                classify_compiler_layer(stage, Kind::Test, Status::CompileErr, &failure, output, ""),
                CompilerLayer::L6TestFail,
            );
        }
        assert!(super::ledger::has_test_failure_evidence(output, ""));
    }
}

#[test]
fn test_network_failures_reach_environment_classification() {
    use super::{Ended, Status, child::Measured, classify_status, extract_first_error, ledger};
    let ended = Ended::Exited(Measured { status: 1, wall_ns: 0, rss_bytes: 0, cpu_ns: 0 });
    for reason in [
        "connection refused", "dns error", "network unreachable", "could not resolve host",
        "connection refused to github.com/test", "registry: connection refused",
    ] {
        for output in [
            reason.to_owned(),
            format!("test client ... FAILED\n{reason}\ntest result: FAILED"),
            format!("thread 'client' panicked at src/lib.rs:1:1\n{reason}"),
        ] {
            let first = extract_first_error(&output);
            assert_ne!(classify_status(ended, &output, &first).0, Status::FetchErr);
            assert!(ledger::classify_upstream_env_failure(&output, &first, "linux", false).is_some());
        }
    }
    let fetch = "error: failed to fetch crates.io index: connection refused";
    assert_eq!(classify_status(ended, fetch, fetch).0, Status::FetchErr);
}

#[test]
fn fuel_warnings_do_not_hide_a_crash_or_fail_a_successful_run() {
    let ended = |status| super::Ended::Exited(super::child::Measured {
        status, wall_ns: 0, rss_bytes: 0, cpu_ns: 0,
    });
    let warnings = "  warning: out of fuel\n\x1b[33mwarning[W1]: fuel exhausted after 77\x1b[0m";
    assert_eq!(parse_fuel_metrics(warnings, 0), (0, false));
    let first = super::extract_first_error(warnings);
    assert_eq!(super::classify_status(ended(0), warnings, &first).0, super::Status::Ok);
    let crash = format!("{warnings}\nthread 'worker' panicked at src/main.rs:1:1");
    let first = super::extract_first_error(&crash);
    assert_eq!(super::evaluate_glacier_outcome(ended(1), &crash, &first).0, super::Status::CrashSignal);
    let failure = format!("{warnings}\nerror: fuel exhausted after 42");
    assert_eq!(parse_fuel_metrics(&failure, 0), (42, true));
    assert_eq!(super::classify_status(ended(0), &failure, &failure).0, super::Status::CompileErr);
    let stdout = "note: running tests\nout of fuel\ntest result: ok";
    assert_eq!(super::classify_status(ended(0), stdout, "out of fuel").0, super::Status::Ok);
    assert_eq!(parse_fuel_metrics(stdout, 0), (0, false));
    assert_eq!(
        super::classify_status(ended(-9), &failure, &failure),
        (super::Status::CrashSignal, -9),
    );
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
        parse_fuel_metrics("error: fuel exhausted after 1_000_000 operations (BLAZE_FUEL_LIMIT)", 1);
    assert_eq!(fuel_used, 1_000_000);
    assert!(fuel_exhausted);
    assert_eq!(parse_fuel_metrics("BLAZE_FUEL_LIMIT=1000000", 0), (0, false));
    assert_eq!(parse_fuel_metrics("fuel used: 42, BLAZE_FUEL_LIMIT=1000000", 0), (42, false));
    assert_eq!(parse_fuel_metrics("fuel=11 fuel: 53 elapsed=999", 0), (53, false));
    for reason in ["out of fuel", "exceeded fuel limit", "fuel limit exceeded"] {
        assert_eq!(parse_fuel_metrics(reason, 1), (0, true));
    }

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
        must_ok(
            writeln!(slow_src, "pub fn benign_{i}(x: u64) -> u64 {{ x + {i} }}\n"),
            "format benign item",
        );
    }
    slow_src.push_str(
        "pub fn slow_entry() -> usize {\n    let harmless = 1;\n    let trigger = exponential_trait_blowup();\n    harmless + trigger\n}\n\n",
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
    let flags = [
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
    ];
    let cli = must_ok(parse_cli_flags(&flags), "CLI flags should parse");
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

    let cluster_cli = must_ok(
        parse_cli_flags(&["--cluster".to_owned(), "l2-e0277-deadbeef".to_owned()]),
        "cluster CLI",
    );
    assert_eq!(
        cluster_cli.harness.iteration,
        Some(IterationMode::Cluster("l2-e0277-deadbeef".to_owned()))
    );

    let repros_cli = must_ok(parse_cli_flags(&["--repros-only".to_owned()]), "repros-only CLI");
    assert_eq!(repros_cli.harness.iteration, Some(IterationMode::ReprosOnly));

    let sweep_cli = must_ok(parse_cli_flags(&["--full-sweep".to_owned()]), "full-sweep CLI");
    assert_eq!(sweep_cli.harness.iteration, Some(IterationMode::FullSweep));

    let json_val = must_ok(
        json::parse(r#"{
            "iteration": "cluster",
            "cluster": "perf-typeck-12345678",
            "top": 2500,
            "max_ms_per_kloc": 350,
            "min_anomaly_ms": 1000,
            "max_rss_mb_per_kloc": 64,
            "timeout_ms": 30000,
            "shrink": true,
            "shrink_top": 10
        }"#),
        "json parse",
    );
    let parsed = must_ok(input::of::<Args>(&json_val, ""), "strict Args parse");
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
fn offline_exact_selector_reads_nested_registry_cache() {
    let tmp = must_ok(TempDir::new("corpus-selector-"), "tempdir");
    let registry = tmp.path().join("index.crates.io-1949cf8c6b5b557f");
    must_ok(std::fs::create_dir(&registry), "create cache");
    let archive = registry.join("serde-1.0.219.crate");
    must_ok(std::fs::write(&archive, b"archive"), "write archive");
    let args = Args {
        source: Source::Top,
        offline: true,
        only: vec!["serde@1.0.219".to_owned()],
        local_cache: tmp.path().to_owned(),
        ..Args::default()
    };
    let specs = must_ok(super::load_suite_specs(&args, tmp.path(), &[]), "exact selector");
    assert_eq!(specs.len(), 1, "expected one exact selector result");
    assert_eq!(specs.first().and_then(|spec| spec.tarball.as_ref()), Some(&archive));
}

#[test]
fn local_mirror_serves_cached_tarballs_without_network() {
    let tmp = must_ok(TempDir::new("blaze-corpus-mirror-unit-"), "tempdir");
    let mirror_dir = tmp.path();
    let tarball = mirror_dir.join("serde-1.0.219.crate");
    must_ok(std::fs::write(&tarball, b"dummy-tarball-bytes"), "write tarball");
    assert_eq!(mirror::find_tarball(mirror_dir, "serde", "1.0.219"), Ok(Some(tarball)));
    assert_eq!(mirror::find_tarball(mirror_dir, "missing", "0.1.0"), Ok(None));
    assert!(mirror::find_tarball(mirror_dir, "../escape", "1.0.0").is_err());
    must_ok(std::fs::create_dir(mirror_dir.join("bad-1.0.0.crate")), "fake archive directory");
    assert!(mirror::find_tarball(mirror_dir, "bad", "1.0.0").is_err());
}

#[test]
fn ladder_defaults_and_switch_parity() -> Result<(), String> {
    super::ladder_cases::options()
}

#[test]
fn ladder_orders_and_dependency_cycles() -> Result<(), String> {
    super::ladder_cases::schedule()
}

#[test]
fn ladder_normalizes_and_ranks_cascades() -> Result<(), String> {
    super::ladder_cases::clusters()
}

#[test]
fn ladder_attributes_all_nine_layers() -> Result<(), String> {
    super::ladder_cases::layers()
}

#[test]
fn ladder_legacy_rows_and_eligible_pass_rate() -> Result<(), String> {
    super::ladder_cases::environment()
}

#[test]
fn ladder_promotion_and_hermetic_test_arguments() -> Result<(), String> {
    super::ladder_cases::promotion()
}

#[test]
fn ladder_progress_stall_and_ceiling() -> Result<(), String> {
    super::ladder_cases::watchdog()
}

#[test]
fn smart_rerun_and_regression_reports() -> Result<(), String> {
    super::ladder_cases::rerun_and_ratchet()
}
