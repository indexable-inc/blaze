//! Comprehensive unit tests for `blaze-declarative-synth` (`src/tests.rs`).

use crate::cache::{
    ProvenImplCache, ProvenImplKey, ProvenImplRecord, SiliconCostSummary, SynthStrategy,
};
use crate::decl::{
    AssocOp, FixedStr, ParamDecl, QttUsage, SpecOnlyFn, SpecProp, SpecTy, SynthObjective,
    TargetChip, ValueRef,
};
use crate::rel_plan::{
    ColumnSchema, FilterPred, PhysicalPlan, RelOp, RelPlanner, RelQuery, TableDescriptor,
    TableStats,
};
use crate::synth::{
    AnalyticalBenchGate, BenchAbGate, CandidateKernel, CandidatePool, ExternalLlmSynthesizer,
    LeanObligation, LeanProofDischarger, StructuralLeanDischarger, SynthCandidate, SynthError,
    SynthOrchestrator, SynthRequest, SynthStage, SynthStatus, compute_candidate_ir_hash,
};
use crate::underspec::{
    CheaterKind, EvalVal, SeqBuf, SuggestedInvariant, UnderSpecAuditor, UnderSpecError,
};

fn build_sort_spec(with_permutation: bool, chip: TargetChip, obj: SynthObjective) -> SpecOnlyFn {
    let mut spec = SpecOnlyFn::new("sort_i64", SpecTy::SliceI64, obj, chip);
    spec.add_param(ParamDecl::new("input", SpecTy::SliceI64)).expect("param");
    spec.add_ensures(SpecProp::IsSorted { target: ValueRef::Output, ascending: true })
        .expect("ensures IsSorted");
    if with_permutation {
        spec.add_ensures(SpecProp::IsPermutation {
            lhs: ValueRef::Param(0),
            rhs: ValueRef::Output,
        })
        .expect("ensures IsPermutation");
    }
    spec
}

fn build_lookup_spec(chip: TargetChip, with_erased_proof: bool) -> SpecOnlyFn {
    let mut spec = SpecOnlyFn::new(
        "lookup_key",
        SpecTy::OptionUsize,
        SynthObjective::Latency,
        chip,
    );
    spec.add_param(ParamDecl::new("keys", SpecTy::SliceI64)).expect("keys param");
    spec.add_param(ParamDecl::new("needle", SpecTy::I64)).expect("needle param");
    if with_erased_proof {
        spec.add_param(ParamDecl::with_qtt("sorted_pf", SpecTy::Bool, QttUsage::Erased))
            .expect("ghost param");
    }
    spec.add_requires(SpecProp::IsSorted { target: ValueRef::Param(0), ascending: true })
        .expect("requires IsSorted");
    spec.add_ensures(SpecProp::FoundMatchesKey {
        seq: ValueRef::Param(0),
        key: ValueRef::Param(1),
        found_idx: ValueRef::Output,
    })
    .expect("ensures FoundMatchesKey");
    spec
}

fn build_lookup_query(sorted_in_stats: bool, attach_sorted_prop: bool) -> RelQuery {
    let mut q = RelQuery::new();
    let mut tbl = TableDescriptor::new(
        1,
        TableStats {
            table_name: "orders",
            row_count: 1_048_576,
            key_unique: true,
            is_sorted_on_key: sorted_in_stats,
            sorted_column_id: if sorted_in_stats { Some(0) } else { None },
            row_width_bytes: 64,
            key_width_bytes: 8,
            soa_aligned: true,
            selectivity_bps: 1,
        },
    );
    tbl.add_column(ColumnSchema::new(0, "order_id", 8, true)).expect("col0");
    tbl.add_column(ColumnSchema::new(1, "amount", 8, false)).expect("col1");
    q.add_table(&tbl).expect("table");

    let scan = q.add_op(RelOp::Scan { table_id: 1 }).expect("scan");
    let filt = q
        .add_op(RelOp::Filter {
            input: scan,
            column_id: 0,
            pred: FilterPred::PointLookupKey,
        })
        .expect("filter");
    q.set_root(filt);

    if attach_sorted_prop {
        q.add_invariant(SpecProp::IsSorted { target: ValueRef::Param(0), ascending: true })
            .expect("invariant");
    }
    q
}

#[test]
fn underspec_catches_is_sorted_alone_via_all_zeros_and_passes_with_is_permutation() {
    let underspec = build_sort_spec(false, TargetChip::AppleM5Max, SynthObjective::Latency);
    let report = UnderSpecAuditor::audit(&underspec).expect("audit succeeds");

    assert!(!report.is_sound(), "IsSorted alone must be flagged as under-specified");
    assert!(report.valid_witness_count > 0);
    assert!(
        report.flagged_cheater(CheaterKind::ReturnAllZerosSameLen),
        "ReturnAllZerosSameLen must slip past IsSorted alone"
    );

    let all_zeros_warning = report
        .warnings
        .iter()
        .find(|w| w.cheater == CheaterKind::ReturnAllZerosSameLen)
        .expect("warning for ReturnAllZerosSameLen");
    assert_eq!(all_zeros_warning.suggested_missing_invariant, SuggestedInvariant::AddIsPermutation);
    assert!(
        all_zeros_warning.message.as_str().contains("returning all zeros satisfies IsSorted"),
        "unexpected message: {}",
        all_zeros_warning.message.as_str()
    );
    assert!(
        all_zeros_warning.message.as_str().contains("add IsPermutation(input, output)"),
        "message must suggest IsPermutation: {}",
        all_zeros_warning.message.as_str()
    );

    // Confirm concrete witness and all-zeros cheater output have identical non-zero length.
    let in_seq = all_zeros_warning
        .witness_input
        .args
        .get(0)
        .and_then(EvalVal::as_seq)
        .expect("input witness seq");
    let out_seq = all_zeros_warning.cheater_output.as_seq().expect("cheater output seq");
    assert_eq!(in_seq.len(), out_seq.len());
    assert!(out_seq.as_slice().iter().all(|&x| x == 0));

    // Now add IsPermutation(Param(0), Output): all cheaters must be defeated!
    let sound_spec = build_sort_spec(true, TargetChip::AppleM5Max, SynthObjective::Latency);
    let sound_report = UnderSpecAuditor::audit(&sound_spec).expect("sound audit succeeds");
    assert!(sound_report.is_sound(), "IsSorted + IsPermutation must defeat all trivial cheaters");
    assert!(sound_report.warnings.is_empty());
}

#[test]
fn underspec_detects_vacuous_precondition_and_weak_range_specs() {
    // Contradictory requires -> VacuousPrecondition error.
    let mut vacuous = SpecOnlyFn::new(
        "impossible",
        SpecTy::I64,
        SynthObjective::Latency,
        TargetChip::AppleM5Max,
    );
    vacuous.add_param(ParamDecl::new("x", SpecTy::I64)).expect("x");
    vacuous
        .add_requires(SpecProp::InRange { target: ValueRef::Param(0), min: 0, max: 5 })
        .expect("req1");
    vacuous
        .add_requires(SpecProp::InRange { target: ValueRef::Param(0), min: 10, max: 20 })
        .expect("req2");
    vacuous
        .add_ensures(SpecProp::InRange { target: ValueRef::Output, min: 0, max: 100 })
        .expect("ens");
    assert_eq!(UnderSpecAuditor::audit(&vacuous), Err(UnderSpecError::VacuousPrecondition));

    // Weak scalar range contract -> ReturnZero slips through.
    let mut weak_sum = SpecOnlyFn::new(
        "weak_sum",
        SpecTy::I64,
        SynthObjective::Latency,
        TargetChip::AppleM5Max,
    );
    weak_sum.add_param(ParamDecl::new("xs", SpecTy::SliceI64)).expect("xs");
    weak_sum
        .add_ensures(SpecProp::InRange { target: ValueRef::Output, min: -10_000, max: 10_000 })
        .expect("ens");
    let weak_report = UnderSpecAuditor::audit(&weak_sum).expect("audit");
    assert!(!weak_report.is_sound());
    assert!(weak_report.flagged_cheater(CheaterKind::ReturnZero));

    // Adding Associative(Add, Param(0), Output) closes the loophole.
    weak_sum
        .add_ensures(SpecProp::Associative {
            op: AssocOp::Add,
            input: ValueRef::Param(0),
            output: ValueRef::Output,
        })
        .expect("assoc");
    let strong_report = UnderSpecAuditor::audit(&weak_sum).expect("audit");
    assert!(strong_report.is_sound());
}

#[test]
fn rel_plan_chooses_binary_search_with_is_sorted_vs_simd_soa_scan_without() {
    // Unsorted table without IsSorted invariant -> SimdColumnarScanSoa.
    let unsorted_query = build_lookup_query(false, false);
    let unsorted_plan = RelPlanner::synthesize(
        &unsorted_query,
        TargetChip::AppleM5Max,
        SynthObjective::Latency,
    )
    .expect("unsorted plan");
    assert!(matches!(unsorted_plan.chosen, PhysicalPlan::SimdColumnarScanSoa { .. }));
    assert!(!unsorted_plan.used_sorted_invariant);

    // Same query with IsSorted attached via SpecProp -> BinarySearchPointLookup.
    let sorted_via_prop = build_lookup_query(false, true);
    let sorted_plan = RelPlanner::synthesize(
        &sorted_via_prop,
        TargetChip::AppleM5Max,
        SynthObjective::Latency,
    )
    .expect("sorted plan");
    assert!(
        matches!(
            sorted_plan.chosen,
            PhysicalPlan::BinarySearchPointLookup { table_id: 1, key_col: 0, max_probes: 21 }
        ),
        "expected BinarySearchPointLookup with 21 worst-case probes for 2^20 rows, got {:?}",
        sorted_plan.chosen
    );
    assert!(sorted_plan.used_sorted_invariant);
    assert!(
        sorted_plan.chosen_cost.estimated_cycles < unsorted_plan.chosen_cost.estimated_cycles,
        "O(log N) binary search must strictly beat linear SIMD scan on 1M rows"
    );
}

#[test]
fn rel_plan_turns_associative_fold_into_parallel_tree_reduce() {
    let build_fold_query = |mark_associative: bool, attach_prop: bool| {
        let mut q = RelQuery::new();
        let mut tbl = TableDescriptor::new(
            2,
            TableStats {
                table_name: "metrics",
                row_count: 2_000_000,
                key_unique: false,
                is_sorted_on_key: false,
                sorted_column_id: None,
                row_width_bytes: 16,
                key_width_bytes: 8,
                soa_aligned: true,
                selectivity_bps: 10_000,
            },
        );
        tbl.add_column(ColumnSchema::new(0, "value", 8, false)).expect("col");
        q.add_table(&tbl).expect("table");

        let scan = q.add_op(RelOp::Scan { table_id: 2 }).expect("scan");
        let agg = q
            .add_op(RelOp::GroupAggregate {
                input: scan,
                group_col: None,
                agg_col: 0,
                op: AssocOp::Add,
                is_associative: mark_associative,
            })
            .expect("agg");
        q.set_root(agg);
        if attach_prop {
            q.add_invariant(SpecProp::Associative {
                op: AssocOp::Add,
                input: ValueRef::Param(0),
                output: ValueRef::Output,
            })
            .expect("inv");
        }
        q
    };

    // Without associativity -> sequential scan fallback.
    let seq_q = build_fold_query(false, false);
    let seq_plan =
        RelPlanner::synthesize(&seq_q, TargetChip::AmdZen5Avx512, SynthObjective::Throughput)
            .expect("seq plan");
    assert!(matches!(seq_plan.chosen, PhysicalPlan::SimdColumnarScanSoa { .. }));
    assert!(!seq_plan.used_associative_invariant);

    // With SpecProp::Associative -> ParallelTreeReduce across cores + SIMD lanes.
    let par_q = build_fold_query(false, true);
    let par_plan =
        RelPlanner::synthesize(&par_q, TargetChip::AmdZen5Avx512, SynthObjective::Throughput)
            .expect("par plan");
    match par_plan.chosen {
        PhysicalPlan::ParallelTreeReduce { op, worker_lanes, tree_depth, .. } => {
            assert_eq!(op, AssocOp::Add);
            assert!(worker_lanes >= 64);
            assert!(tree_depth >= 6);
        }
        other => panic!("expected ParallelTreeReduce, got {other:?}"),
    }
    assert!(par_plan.used_associative_invariant);
    assert!(par_plan.chosen_cost.estimated_cycles < seq_plan.chosen_cost.estimated_cycles);
}

#[test]
fn rel_plan_selects_merge_join_when_sorted_hash_join_when_unsorted_and_top_k_heap() {
    let build_join = |both_sorted: bool| {
        let mut q = RelQuery::new();
        let mut left_tbl = TableDescriptor::new(
            10,
            TableStats {
                table_name: "users",
                row_count: 50_000,
                key_unique: true,
                is_sorted_on_key: both_sorted,
                sorted_column_id: if both_sorted { Some(0) } else { None },
                row_width_bytes: 32,
                key_width_bytes: 8,
                soa_aligned: true,
                selectivity_bps: 10_000,
            },
        );
        left_tbl.add_column(ColumnSchema::new(0, "id", 8, true)).expect("c0");
        q.add_table(&left_tbl).expect("t10");

        let mut right_tbl = TableDescriptor::new(
            20,
            TableStats {
                table_name: "events",
                row_count: 500_000,
                key_unique: false,
                is_sorted_on_key: both_sorted,
                sorted_column_id: if both_sorted { Some(0) } else { None },
                row_width_bytes: 48,
                key_width_bytes: 8,
                soa_aligned: true,
                selectivity_bps: 10_000,
            },
        );
        right_tbl.add_column(ColumnSchema::new(0, "user_id", 8, false)).expect("c0");
        q.add_table(&right_tbl).expect("t20");

        let s_l = q.add_op(RelOp::Scan { table_id: 10 }).expect("sl");
        let s_r = q.add_op(RelOp::Scan { table_id: 20 }).expect("sr");
        let join = q
            .add_op(RelOp::HashJoin {
                left: s_l,
                right: s_r,
                left_key_col: 0,
                right_key_col: 0,
            })
            .expect("join");
        q.set_root(join);
        q
    };

    let unsorted_join = build_join(false);
    let hj = RelPlanner::synthesize(
        &unsorted_join,
        TargetChip::AppleM5Max,
        SynthObjective::Balanced,
    )
    .expect("hash join");
    assert!(matches!(
        hj.chosen,
        PhysicalPlan::HashJoinBuildProbe { build_table_id: 10, probe_table_id: 20, .. }
    ));

    let sorted_join = build_join(true);
    let mj = RelPlanner::synthesize(
        &sorted_join,
        TargetChip::AppleM5Max,
        SynthObjective::Balanced,
    )
    .expect("merge join");
    assert!(matches!(mj.chosen, PhysicalPlan::MergeJoinSorted { .. }));
    assert!(mj.used_sorted_invariant);
    assert_eq!(mj.chosen_cost.memory_bytes_footprint, 0);

    // Limit(SortBy(Scan)) -> TopKHeap.
    let mut topk_q = RelQuery::new();
    let tbl = TableDescriptor::new(
        30,
        TableStats {
            table_name: "scores",
            row_count: 100_000,
            key_unique: false,
            is_sorted_on_key: false,
            sorted_column_id: None,
            row_width_bytes: 16,
            key_width_bytes: 8,
            soa_aligned: true,
            selectivity_bps: 10_000,
        },
    );
    topk_q.add_table(&tbl).expect("t30");
    let scan = topk_q.add_op(RelOp::Scan { table_id: 30 }).expect("scan");
    let sort = topk_q
        .add_op(RelOp::SortBy { input: scan, key_col: 0, ascending: false })
        .expect("sort");
    let lim = topk_q.add_op(RelOp::Limit { input: sort, k: 16 }).expect("limit");
    topk_q.set_root(lim);
    let topk_plan =
        RelPlanner::synthesize(&topk_q, TargetChip::AppleM5Max, SynthObjective::Latency)
            .expect("topk");
    assert!(matches!(
        topk_plan.chosen,
        PhysicalPlan::TopKHeap { table_id: 30, k: 16, ascending: false, .. }
    ));
}

#[test]
fn proven_impl_cache_hits_in_o1_and_misses_on_spec_or_chip_change() {
    let mut cache: ProvenImplCache<32> = ProvenImplCache::new();
    let spec_m5 = build_sort_spec(true, TargetChip::AppleM5Max, SynthObjective::Latency);
    let key_m5 = ProvenImplKey::compute(&spec_m5);

    let record = ProvenImplRecord {
        key: key_m5,
        strategy: SynthStrategy::Enumerative,
        impl_ir_hash: [0xABu8; 32],
        lean_proof_digest: [0xCDu8; 32],
        bench_speedup_bps: 3_400,
        silicon_cost: SiliconCostSummary {
            cycles_est: 100,
            cache_lines: 4,
            code_bytes: 384,
            simd_lanes: 4,
        },
        physical_plan: None,
    };
    cache.insert(record).expect("insert");
    assert_eq!(cache.len(), 1);

    // Identical spec + chip -> O(1) cache hit!
    let hit = cache.lookup(key_m5).expect("expected O(1) cache hit");
    assert_eq!(hit.impl_ir_hash, [0xABu8; 32]);
    assert_eq!(hit.lean_proof_digest, [0xCDu8; 32]);
    assert_eq!(hit.bench_speedup_bps, 3_400);
    assert_eq!(cache.hits(), 1);
    assert_eq!(cache.misses(), 0);

    // Changing a spec invariant -> distinct key -> clean cache miss.
    let mut spec_mutated_inv = spec_m5;
    spec_mutated_inv
        .add_ensures(SpecProp::InRange { target: ValueRef::Output, min: -1000, max: 1000 })
        .expect("add invariant");
    let key_mutated_inv = ProvenImplKey::compute(&spec_mutated_inv);
    assert_ne!(key_m5, key_mutated_inv);
    assert!(cache.lookup(key_mutated_inv).is_none());
    assert_eq!(cache.misses(), 1);

    // Changing target chip -> distinct key -> clean cache miss.
    let spec_zen5 = build_sort_spec(true, TargetChip::AmdZen5Avx512, SynthObjective::Latency);
    let key_zen5 = ProvenImplKey::compute(&spec_zen5);
    assert_ne!(key_m5, key_zen5);
    assert!(cache.lookup(key_zen5).is_none());
    assert_eq!(cache.misses(), 2);

    // Changing optimization objective -> distinct key -> clean cache miss.
    let spec_energy = build_sort_spec(true, TargetChip::AppleM5Max, SynthObjective::Energy);
    let key_energy = ProvenImplKey::compute(&spec_energy);
    assert_ne!(key_m5, key_energy);
    assert!(cache.lookup(key_energy).is_none());
    assert_eq!(cache.misses(), 3);

    // Backward-shift deletion preserves colliding probe chains cleanly.
    let mut small_cache: ProvenImplCache<4> = ProvenImplCache::new();
    let k1 = ProvenImplKey([0x01u8; 32]);
    let k2 = ProvenImplKey([0x05u8; 32]); // same bucket mod 4 (1 == 5 % 4)
    let mut r1 = record;
    r1.key = k1;
    let mut r2 = record;
    r2.key = k2;
    r2.bench_speedup_bps = 5_000;
    small_cache.insert(r1).expect("insert k1");
    small_cache.insert(r2).expect("insert k2");
    assert!(small_cache.invalidate(k1));
    assert_eq!(small_cache.len(), 1);
    assert!(small_cache.lookup(k1).is_none());
    let still_there = small_cache.lookup(k2).expect("k2 survives backward-shift delete of k1");
    assert_eq!(still_there.bench_speedup_bps, 5_000);
}

#[test]
fn orchestrator_end_to_end_rejects_underspec_then_synthesizes_proves_and_caches() {
    let mut orch: SynthOrchestrator<32> = SynthOrchestrator::new();

    // 1. Under-specified sort is rejected at AuditUnderSpec before any synthesis.
    let bad_spec = build_sort_spec(false, TargetChip::AppleM5Max, SynthObjective::Latency);
    let bad_req = SynthRequest { spec: &bad_spec, rel_query: None };
    let bad_res = orch.synthesize_default(&bad_req).expect("report");
    assert!(bad_res.is_rejected_underspec());
    assert_eq!(bad_res.status, SynthStatus::RejectedUnderSpec);
    assert!(bad_res.record.is_none());
    assert_eq!(
        bad_res.trace.stages_slice(),
        &[SynthStage::AuditUnderSpec, SynthStage::Completed]
    );
    assert!(orch.cache().is_empty());

    // 2. Complete sort spec runs the full 8-stage pipeline and stores proven impl in cache.
    let good_spec = build_sort_spec(true, TargetChip::AppleM5Max, SynthObjective::Latency);
    let good_req = SynthRequest { spec: &good_spec, rel_query: None };
    let first = orch.synthesize_default(&good_req).expect("synthesized");
    assert!(first.is_synthesized());
    assert_eq!(
        first.trace.stages_slice(),
        &[
            SynthStage::AuditUnderSpec,
            SynthStage::LookupProvenCache,
            SynthStage::SynthesizeCandidates,
            SynthStage::VerifyAgainstEnsuresAndQtt,
            SynthStage::EmitLeanObligation,
            SynthStage::BenchmarkAB,
            SynthStage::StoreProvenImpl,
            SynthStage::Completed,
        ]
    );
    let lean = first.lean_summary.expect("lean summary");
    assert!(lean.banned_token_free);
    assert!(lean.source_bytes > 0);
    let rec = first.record.expect("proven record");
    assert!(rec.bench_speedup_bps >= 0);
    assert_eq!(orch.cache().len(), 1);
    assert_eq!(orch.cache().misses(), 1);
    assert_eq!(orch.cache().hits(), 0);

    // 3. Second call with identical spec+chip hits cache in O(1) skipping synthesis & proving.
    let second = orch.synthesize_default(&good_req).expect("cache hit");
    assert!(second.is_cache_hit());
    assert_eq!(
        second.trace.stages_slice(),
        &[SynthStage::AuditUnderSpec, SynthStage::LookupProvenCache, SynthStage::Completed]
    );
    assert_eq!(second.record, first.record);
    assert_eq!(orch.cache().hits(), 1);
}

struct MockLlmHook;

impl ExternalLlmSynthesizer for MockLlmHook {
    fn propose_candidates(&self, spec: &SpecOnlyFn, out: &mut CandidatePool) {
        // Proposal 1: violates QTT by reading erased param 2 (bit 0b100).
        let qtt_violator = SynthCandidate {
            name: "llm_reads_erased_proof",
            strategy: SynthStrategy::ExternalLlmHook,
            kernel: CandidateKernel::BinarySearchLookup,
            param_read_mask: 0b0000_0111,
            ir_hash: compute_candidate_ir_hash(
                "llm_reads_erased_proof",
                SynthStrategy::ExternalLlmHook,
                CandidateKernel::BinarySearchLookup,
                None,
            ),
            silicon_cost: SiliconCostSummary {
                cycles_est: 10,
                cache_lines: 1,
                code_bytes: 64,
                simd_lanes: 4,
            },
            physical_plan: None,
        };
        out.push_saturating(qtt_violator);

        // Proposal 2: decoy returning all zeros / constant 0 -> fails ensures.
        let decoy = SynthCandidate {
            name: "llm_decoy_zeros",
            strategy: SynthStrategy::ExternalLlmHook,
            kernel: CandidateKernel::ReturnAllZeros,
            param_read_mask: 0b0000_0011,
            ir_hash: compute_candidate_ir_hash(
                "llm_decoy_zeros",
                SynthStrategy::ExternalLlmHook,
                CandidateKernel::ReturnAllZeros,
                None,
            ),
            silicon_cost: SiliconCostSummary {
                cycles_est: 5,
                cache_lines: 1,
                code_bytes: 32,
                simd_lanes: spec.target_chip.simd_lanes_i64(),
            },
            physical_plan: None,
        };
        out.push_saturating(decoy);

        // Proposal 3: QTT-clean ultra-fast branchless Eytzinger binary search.
        let valid_fast = SynthCandidate {
            name: "llm_eytzinger_bsearch",
            strategy: SynthStrategy::ExternalLlmHook,
            kernel: CandidateKernel::BinarySearchLookup,
            param_read_mask: 0b0000_0011,
            ir_hash: compute_candidate_ir_hash(
                "llm_eytzinger_bsearch",
                SynthStrategy::ExternalLlmHook,
                CandidateKernel::BinarySearchLookup,
                None,
            ),
            silicon_cost: SiliconCostSummary {
                cycles_est: 24,
                cache_lines: 2,
                code_bytes: 128,
                simd_lanes: 1,
            },
            physical_plan: None,
        };
        out.push_saturating(valid_fast);
    }
}

#[test]
fn orchestrator_enforces_qtt_erased_params_and_integrates_relational_planner() {
    let mut orch: SynthOrchestrator<32> = SynthOrchestrator::new();
    let spec = build_lookup_spec(TargetChip::AppleM5Max, true);
    let query = build_lookup_query(true, false);
    let req = SynthRequest { spec: &spec, rel_query: Some(&query) };

    let prover = StructuralLeanDischarger;
    let bench = AnalyticalBenchGate;
    let report = orch.synthesize(&req, &MockLlmHook, &prover, &bench).expect("synth");

    assert!(report.is_synthesized());
    assert!(report.trace.qtt_rejections >= 1, "QTT-violating LLM proposal must be rejected");
    assert!(report.trace.ensures_rejections >= 1, "decoy LLM proposal must be rejected");
    let rec = report.record.expect("record");
    assert_eq!(rec.strategy, SynthStrategy::ExternalLlmHook);
    assert_eq!(rec.silicon_cost.cycles_est, 24);

    // Without external LLM hook on a fresh chip, RelationalPlanner wins with BinarySearchPointLookup.
    let spec_zen5 = build_lookup_spec(TargetChip::AmdZen5Avx512, false);
    let req_zen5 = SynthRequest { spec: &spec_zen5, rel_query: Some(&query) };
    let rel_report = orch.synthesize_default(&req_zen5).expect("rel synth");
    assert!(rel_report.is_synthesized());
    let rel_rec = rel_report.record.expect("rel record");
    assert_eq!(rel_rec.strategy, SynthStrategy::RelationalPlanner);
    assert!(matches!(
        rel_rec.physical_plan,
        Some(PhysicalPlan::BinarySearchPointLookup { table_id: 1, key_col: 0, max_probes: 21 })
    ));
    assert!(rel_rec.bench_speedup_bps >= 0);
}

#[test]
fn lean_discharger_rejects_banned_tokens_and_tampered_digest() {
    let prover = StructuralLeanDischarger;
    let mut bad_src = FixedStr::new();
    bad_src
        .push_str(
            "namespace BlazeDeclarativeSynth\ntheorem cheat : RefinesContract {} := by sorry\nend BlazeDeclarativeSynth\n",
        )
        .expect("src");
    let bad_obligation = LeanObligation {
        spec_key: ProvenImplKey([1u8; 32]),
        candidate_ir_hash: [2u8; 32],
        obligation_digest: blaze_blake3::hash(bad_src.as_bytes()),
        source: bad_src,
    };
    assert!(bad_obligation.contains_banned_token());
    assert_eq!(prover.discharge(&bad_obligation), Err(SynthError::LeanProofBannedToken));

    let mut clean_src = FixedStr::new();
    clean_src
        .push_str(
            "namespace BlazeDeclarativeSynth\ntheorem ok : RefinesContract {} := by decide\nend BlazeDeclarativeSynth\n",
        )
        .expect("src");
    let tampered = LeanObligation {
        spec_key: ProvenImplKey([1u8; 32]),
        candidate_ir_hash: [2u8; 32],
        obligation_digest: [0xFFu8; 32],
        source: clean_src,
    };
    assert_eq!(prover.discharge(&tampered), Err(SynthError::LeanProofRejected));

    // Confirm AnalyticalBenchGate rejects regressed candidates cleanly.
    let gate = AnalyticalBenchGate;
    let base = SiliconCostSummary { cycles_est: 100, cache_lines: 4, code_bytes: 128, simd_lanes: 1 };
    let slower = SiliconCostSummary { cycles_est: 250, cache_lines: 8, code_bytes: 256, simd_lanes: 1 };
    let res = gate.evaluate(&base, &slower, SynthObjective::Latency).expect("eval");
    assert!(!res.promoted);
    assert!(res.speedup_bps < 0);

    // Confirm SeqBuf helpers work deterministically.
    let mut s = SeqBuf::from_slice(&[5, 1, 4, 2, 3]);
    assert!(!s.is_sorted(true));
    s.sort_in_place(true);
    assert_eq!(s.as_slice(), &[1, 2, 3, 4, 5]);
    assert!(s.is_sorted(true));
    assert!(s.has_unique_elements());
}
