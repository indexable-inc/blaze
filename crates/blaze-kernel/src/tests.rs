//! Comprehensive `#![no_std]` unit, property, and adversarial falsification tests for
//! `blaze-kernel`.
//!
//! Every test runs under `blaze_own::testing::Counting` and asserts `counting.assert_empty()` to
//! guarantee zero leaks, zero double-frees, and zero layout mismatches.

#![blaze::sans_io]

use blaze_own::testing::{Counting, every_failure, heap};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, Erased, FixedVec, LinearGuard, cap::CompactVec,
};

use crate::arith::{ArithError, ArithOracle, ArithQuery, Interval};
use crate::egglog::{EgglogEngine, EgglogError, EgglogQuery, FuelBudget};
use crate::games::{
    BorrowGame, BorrowProgram, FrameSplitSpec, GameError, RegionGame, RegionProgram,
    RustTraitGame, SepLogicGame, SepLogicProgram, TraitQuery,
};
use crate::graph::{DefHash, GraphError, KernelGraph, NodeInput, NodeKind};
use crate::kernel::{
    AccessMode, ArgPattern, ArithClaim, ArithProof, Atom, BoundaryContract, CallBinding,
    CalleeInvocation, DisjointClass, EqStep, EqTermNode, EqualityProof, Fact, HornClause,
    KernelError, KernelProof, LoanId, MemSafetyProof, ProofKernel, ProofProducer, ProofStep,
    ProofTree, QttBindingDecl, QttCheckOp, QttTermCert, Qty, RelationId, ResourceId, ResourceOp,
    ResourceProof, ResourceSlot, RuleId, SafetyGameKind, ScopeId, StepDerivation, TermOp,
    compute_arith_proof_digest, compute_eq_proof_digest, compute_mem_safety_digest,
    compute_proof_tree_digest, compute_resource_proof_digest,
};
use crate::resource::{ResourceError, ResourceQuery, ResourceSolver};

// ---------------------------------------------------------------------------
// 1. 5-Kind Content-Addressed SoA Graph Tests
// ---------------------------------------------------------------------------

#[test]
fn graph_allocation_failure_leaves_the_same_row_available_for_retry() {
    let base = heap().alloc();
    let events = every_failure(&base, |failing| {
        BrandedAlloc::scope(failing, |alloc| -> Result<(), GraphError> {
            let mut graph = LinearGuard::new(KernelGraph::new(), |g| g.free(alloc));
            let mut previous = None;
            for tag in 0_u32..16 {
                let payload = tag.to_le_bytes();
                let children = match &previous {
                    Some(idx) => core::slice::from_ref(idx),
                    None => &[],
                };
                let input = NodeInput {
                    kind: NodeKind::Term,
                    qty: Qty::Many,
                    op_tag: tag,
                    aux: 0,
                    payload: &payload,
                    children,
                };
                let hash = graph.compute_hash(&input)?;
                let len = graph.len();
                match graph.intern(alloc, input) {
                    Ok(node) => previous = Some(node.idx),
                    Err(error) => {
                        assert_eq!(error, GraphError::AllocFailed);
                        assert_eq!(graph.len(), len);
                        assert_eq!(graph.lookup(&hash), None);
                        // Change both slices so a stale prefix cannot pass the retry.
                        let bytes: &[u8] = b"retry";
                        let retry = graph.intern(alloc, NodeInput { payload: bytes, children: &[], ..input })
                            .expect("only one allocation refused");
                        assert_eq!(retry.idx.index(), len);
                        assert_eq!(graph.payload_of(retry.idx), Some(bytes));
                        assert!(graph.children_of(retry.idx).expect("committed row").is_empty());
                        return Err(error);
                    }
                }
            }
            Ok(())
        })
    }).expect("graph must propagate every refusal and free its slabs");
    assert!(events > 0);
}

#[test]
fn graph_5_kinds_dedup_soa_and_insertion_order_invariance() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut g1 = LinearGuard::new(KernelGraph::new(), |g| g.free(alloc));

        let data_u32 = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Data,
                    qty: Qty::Many,
                    op_tag: 1,
                    aux: 4,
                    payload: b"u32",
                    children: &[],
                },
            )
            .expect("intern Data");
        assert!(data_u32.inserted);

        // Exact duplicate must deduplicate in O(1) without growing the SoA slab.
        let data_u32_dup = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Data,
                    qty: Qty::Many,
                    op_tag: 1,
                    aux: 4,
                    payload: b"u32",
                    children: &[],
                },
            )
            .expect("dedup Data");
        assert!(!data_u32_dup.inserted);
        assert_eq!(data_u32.idx, data_u32_dup.idx);
        assert_eq!(data_u32.hash, data_u32_dup.hash);
        assert_eq!(g1.len(), 1);

        // Same payload with different `Qty` must yield a distinct content hash.
        let data_u32_linear = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Data,
                    qty: Qty::One,
                    op_tag: 1,
                    aux: 4,
                    payload: b"u32",
                    children: &[],
                },
            )
            .expect("intern linear Data");
        assert!(data_u32_linear.inserted);
        assert_ne!(data_u32.hash, data_u32_linear.hash);

        let term_node = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Term,
                    qty: Qty::One,
                    op_tag: 10,
                    aux: 1,
                    payload: b"add",
                    children: &[data_u32.idx],
                },
            )
            .expect("intern Term");
        let spec_node = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Spec,
                    qty: Qty::Zero,
                    op_tag: 20,
                    aux: 0,
                    payload: b"i < len",
                    children: &[term_node.idx],
                },
            )
            .expect("intern Spec");
        let rule_node = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Rule,
                    qty: Qty::Zero,
                    op_tag: 30,
                    aux: 2,
                    payload: b"trans",
                    children: &[spec_node.idx],
                },
            )
            .expect("intern Rule");
        let lower_node = g1
            .intern(
                alloc,
                NodeInput {
                    kind: NodeKind::Lowering,
                    qty: Qty::Many,
                    op_tag: 40,
                    aux: 64,
                    payload: b"aarch64",
                    children: &[term_node.idx, spec_node.idx],
                },
            )
            .expect("intern Lowering");

        assert_eq!(g1.len(), 6);
        assert_eq!(g1.count_by_kind(NodeKind::Data), 2);
        assert_eq!(g1.count_by_kind(NodeKind::Term), 1);
        assert_eq!(g1.count_by_kind(NodeKind::Spec), 1);
        assert_eq!(g1.count_by_kind(NodeKind::Rule), 1);
        assert_eq!(g1.count_by_kind(NodeKind::Lowering), 1);
        assert_eq!(g1.count_erased_nodes(), 2);
        assert_eq!(g1.lookup(&lower_node.hash), Some(lower_node.idx));
        assert_eq!(g1.children_of(lower_node.idx), Some(&[term_node.idx, spec_node.idx][..]));
        assert_eq!(g1.payload_of(rule_node.idx), Some(&b"trans"[..]));

        // Insertion-order invariance (Rule 25): build the same DAG in a second graph inside its
        // own allocator scope with extra unrelated nodes inserted first and verify
        // byte-identical `DefHash`.
        let mut g2_lower_hash = DefHash::ZERO;
        let mut g2_lower_raw = 0u32;
        BrandedAlloc::scope(&counting, |alloc2| {
            let mut g2 = LinearGuard::new(KernelGraph::new(), |g| g.free(alloc2));
            let _noise = g2
                .intern(
                    alloc2,
                    NodeInput {
                        kind: NodeKind::Data,
                        qty: Qty::Many,
                        op_tag: 999,
                        aux: 0,
                        payload: b"noise",
                        children: &[],
                    },
                )
                .expect("noise");
            let g2_u32 = g2
                .intern(
                    alloc2,
                    NodeInput {
                        kind: NodeKind::Data,
                        qty: Qty::Many,
                        op_tag: 1,
                        aux: 4,
                        payload: b"u32",
                        children: &[],
                    },
                )
                .expect("g2 u32");
            let g2_term = g2
                .intern(
                    alloc2,
                    NodeInput {
                        kind: NodeKind::Term,
                        qty: Qty::One,
                        op_tag: 10,
                        aux: 1,
                        payload: b"add",
                        children: &[g2_u32.idx],
                    },
                )
                .expect("g2 term");
            let g2_spec = g2
                .intern(
                    alloc2,
                    NodeInput {
                        kind: NodeKind::Spec,
                        qty: Qty::Zero,
                        op_tag: 20,
                        aux: 0,
                        payload: b"i < len",
                        children: &[g2_term.idx],
                    },
                )
                .expect("g2 spec");
            let g2_lower = g2
                .intern(
                    alloc2,
                    NodeInput {
                        kind: NodeKind::Lowering,
                        qty: Qty::Many,
                        op_tag: 40,
                        aux: 64,
                        payload: b"aarch64",
                        children: &[g2_term.idx, g2_spec.idx],
                    },
                )
                .expect("g2 lower");
            g2_lower_raw = g2_lower.idx.raw();
            g2_lower_hash = g2_lower.hash;
        });
        assert_ne!(g2_lower_raw, lower_node.idx.raw());
        assert_eq!(g2_lower_hash, lower_node.hash);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 2. Egglog Seminaive Indexed Hash-Joins, Provenance, Congruence & Tampering
// ---------------------------------------------------------------------------

#[test]
fn egglog_seminaive_fixpoint_provenance_fuel_and_tampering_rejection() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(handle));

        let edge = RelationId(1);
        let reach = RelationId(2);
        let oversized = Fact { arity: u8::MAX, ..Fact::new2(edge, 0, 1) };
        assert_eq!(engine.add_base_fact(oversized), Err(EgglogError::InvalidArity(u8::MAX)));
        assert!(engine.facts().is_empty());

        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);

        engine
            .add_rule(
                HornClause::rule1(RuleId(1), Atom::new2(reach, v0, v1), Atom::new2(edge, v0, v1)),
            )
            .expect("rule1");
        engine
            .add_rule(
                HornClause::rule2(
                    RuleId(2),
                    Atom::new2(reach, v0, v2),
                    Atom::new2(reach, v0, v1),
                    Atom::new2(edge, v1, v2),
                ),
            )
            .expect("rule2");

        let mut base = LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(handle));
        for i in 0u32..10 {
            let f = Fact::new2(edge, i, i + 1);
            let _ = engine.add_base_fact(f).expect("base fact");
            base.try_push(f).expect("push base");
        }

        let stats = engine.saturate(FuelBudget::DEFAULT).expect("saturate");
        assert!(stats.facts_derived >= 55);
        assert!(stats.iterations <= 12);

        let goal = Fact::new2(reach, 0, 10);
        assert!(engine.contains_fact(&goal));
        let mut tree = LinearGuard::new(
            engine.extract_proof(goal).expect("extract").expect("present"),
            |t| t.drop_with(handle),
        );
        let verified =
            ProofKernel::verify_proof_tree(engine.rules(), base.as_slice(), &tree).expect("valid");
        assert_eq!(verified.goal, goal);
        assert!(verified.steps_checked >= 11);

        // Adversarial tampering #1: corrupt digest must fail.
        let saved_digest = tree.digest;
        tree.digest = DefHash([0xFF; 32]);
        assert_eq!(
            ProofKernel::verify_proof_tree(engine.rules(), base.as_slice(), &tree),
            Err(KernelError::DigestMismatch)
        );
        tree.digest = saved_digest;

        // Adversarial tampering #2: forged base fact (not in declared base set) must fail.
        let forged_goal = Fact::new2(reach, 0, 999);
        let mut forged_steps =
            LinearGuard::new(CompactVec::<ProofStep>::new(), |v| v.drop_with(handle));
        forged_steps
            .try_push(ProofStep { fact: forged_goal, derivation: StepDerivation::Base })
            .expect("push");
        let forged_digest = compute_proof_tree_digest(forged_goal, forged_steps.as_slice());
        let forged_tree = LinearGuard::new(
            ProofTree {
                goal: forged_goal,
                steps: LinearGuard::dismiss(forged_steps),
                digest: forged_digest,
            },
            |t| t.drop_with(handle),
        );
        assert_eq!(
            ProofKernel::verify_proof_tree(engine.rules(), base.as_slice(), &forged_tree),
            Err(KernelError::UntrustedBaseFact(forged_goal))
        );

        // Adversarial tampering #3: tight fuel cap must reject deterministically without hanging.
        let mut tight = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(handle));
        tight
            .add_rule(
                HornClause::rule1(RuleId(1), Atom::new2(reach, v0, v1), Atom::new2(edge, v0, v1)),
            )
            .expect("r1");
        tight
            .add_rule(
                HornClause::rule2(
                    RuleId(2),
                    Atom::new2(reach, v0, v2),
                    Atom::new2(reach, v0, v1),
                    Atom::new2(edge, v1, v2),
                ),
            )
            .expect("r2");
        for i in 0u32..8 {
            let _ = tight.add_base_fact(Fact::new2(edge, i, i + 1)).expect("e");
        }
        let tiny_budget = FuelBudget {
            max_iterations: 2,
            max_facts: 100,
            max_merges: 10,
            max_join_steps: 1000,
        };
        assert!(matches!(
            tight.saturate(tiny_budget),
            Err(EgglogError::FuelExhausted { .. })
        ));
        // Interrupt a join mid-round, then retry with the same engine.
        assert!(matches!(
            tight.saturate(FuelBudget { max_join_steps: 1, ..tiny_budget }),
            Err(EgglogError::FuelExhausted { .. })
        ));
        let _ = tight.saturate(FuelBudget::DEFAULT).expect("resume");
        assert!(tight.contains_fact(&Fact::new2(reach, 0, 8)));
        let inverse = RelationId(3);
        tight
            .add_rule(HornClause::rule1(
                RuleId(3),
                Atom::new2(inverse, v1, v0),
                Atom::new2(reach, v0, v1),
            ))
            .expect("late rule");
        let _ = tight.saturate(FuelBudget::DEFAULT).expect("revisit old facts");
        assert!(tight.contains_fact(&Fact::new2(inverse, 8, 0)));
    }
    counting.assert_empty();
}

#[test]
fn egglog_congruence_closure_and_forged_equality_rejection() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(handle));

        // Associated type normalization: `<VecU32 as Iter>::Item == u32` implies
        // `Pair<Slice<<VecU32 as Iter>::Item>, Slice<<VecU32 as Iter>::Item>>
        //   == Pair<Slice<u32>, Slice<u32>>` via nested congruence closure!
        let op_vec_u32 = TermOp(1);
        let op_iter_item = TermOp(2);
        let op_u32 = TermOp(3);
        let op_slice = TermOp(4);
        let op_pair = TermOp(5);

        let vec_u32 = engine.egraph_mut().add_term(op_vec_u32, &[]).expect("t");
        let assoc_proj = engine.egraph_mut().add_term(op_iter_item, &[vec_u32]).expect("t");
        let u32_ty = engine.egraph_mut().add_term(op_u32, &[]).expect("t");
        let slice_proj = engine.egraph_mut().add_term(op_slice, &[assoc_proj]).expect("t");
        let slice_u32 = engine.egraph_mut().add_term(op_slice, &[u32_ty]).expect("t");
        let pair_proj =
            engine.egraph_mut().add_term(op_pair, &[slice_proj, slice_proj]).expect("t");
        let pair_u32 =
            engine.egraph_mut().add_term(op_pair, &[slice_u32, slice_u32]).expect("t");

        assert!(!engine.egraph().are_equal(pair_proj, pair_u32));

        let _ax = engine
            .add_eq_axiom(assoc_proj, u32_ty, RuleId(77))
            .expect("axiom");
        let merges = engine.egraph_mut().rebuild(64).expect("rebuild");
        assert!(merges >= 2);
        assert!(engine.egraph().are_equal(pair_proj, pair_u32));

        let eq_proof = LinearGuard::new(
            engine.egraph().explain_eq(pair_proj, pair_u32).expect("explain").expect("eq"),
            |p| p.drop_with(handle),
        );
        let verified = ProofKernel::verify_equality(engine.declared_axioms(), &eq_proof)
            .expect("kernel verifies congruence proof");
        assert!(verified.steps_checked >= 3);

        // Test non-root proof-tree rerooting: union `c == d` then `e == f` then attach through
        // non-root `d == f`, verifying `explain_eq(c, e)` passes `ProofKernel::verify_equality`.
        let c = engine.egraph_mut().add_term(TermOp(100), &[]).expect("c");
        let d = engine.egraph_mut().add_term(TermOp(101), &[]).expect("d");
        let e = engine.egraph_mut().add_term(TermOp(102), &[]).expect("e");
        let f = engine.egraph_mut().add_term(TermOp(103), &[]).expect("f");
        let _ = engine.add_eq_axiom(c, d, RuleId(100)).expect("c==d");
        let _ = engine.add_eq_axiom(e, f, RuleId(101)).expect("e==f");
        let _ = engine.add_eq_axiom(d, f, RuleId(102)).expect("d==f");
        let reroot_eq = LinearGuard::new(
            engine.egraph().explain_eq(c, e).expect("explain").expect("eq"),
            |p| p.drop_with(handle),
        );
        let _ = ProofKernel::verify_equality(engine.declared_axioms(), &reroot_eq)
            .expect("kernel verifies rerooted equality chain");

        // Adversarial falsification: forged axiom without declaring it must be rejected.
        let mut forged_terms =
            LinearGuard::new(CompactVec::<EqTermNode>::new(), |v| v.drop_with(handle));
        forged_terms.try_push(EqTermNode::leaf(op_vec_u32)).expect("t0");
        forged_terms.try_push(EqTermNode::leaf(op_u32)).expect("t1");
        let mut forged_steps =
            LinearGuard::new(CompactVec::<EqStep>::new(), |v| v.drop_with(handle));
        forged_steps
            .try_push(EqStep::Axiom { rule_id: RuleId(999), lhs: 0, rhs: 1 })
            .expect("s0");
        let digest = compute_eq_proof_digest(0, 1, forged_terms.as_slice(), forged_steps.as_slice());
        let forged = LinearGuard::new(
            EqualityProof {
                lhs_term: 0,
                rhs_term: 1,
                terms: LinearGuard::dismiss(forged_terms),
                steps: LinearGuard::dismiss(forged_steps),
                digest,
            },
            |p| p.drop_with(handle),
        );
        assert_eq!(
            ProofKernel::verify_equality(engine.declared_axioms(), &forged),
            Err(KernelError::InvalidEqStep { step: 0 })
        );
    }
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 3. QTT `{Zero, One, Many}` Enforcement & Ghost Erasure Tests
// ---------------------------------------------------------------------------

#[test]
fn qtt_branch_stack_limits() {
    for op in [QttCheckOp::BranchAlt, QttCheckOp::BranchEnd] {
        let mut cert = QttTermCert::new();
        cert.ops.push(op).expect("orphan branch operation");
        assert_eq!(ProofKernel::verify_qtt(&cert), Err(KernelError::InvalidQttCert));
    }

    // Balance both certificates so only the nesting limit distinguishes them.
    for depth in [crate::MAX_QTT_CERT_DEPTH, crate::MAX_QTT_CERT_DEPTH + 1] {
        let mut cert = QttTermCert::new();
        for _ in 0..depth {
            cert.ops.push(QttCheckOp::BranchBegin).expect("begin");
        }
        for _ in 0..depth {
            cert.ops.push(QttCheckOp::BranchAlt).expect("alternate");
            cert.ops.push(QttCheckOp::BranchEnd).expect("end");
        }
        let result = ProofKernel::verify_qtt(&cert);
        if depth == crate::MAX_QTT_CERT_DEPTH {
            assert!(result.is_ok());
        } else {
            assert_eq!(result, Err(KernelError::InvalidQttCert));
        }
    }
}

#[test]
fn qtt_zero_one_many_enforcement_and_branch_agreement() {
    let h = DefHash::hash_domain(b"test", b"qtt");

    // 1. Valid: `Zero` ghost erased, `One` observed in `Zero` proof (`0 * 1 = 0`) and consumed
    //    once across both arms of a branch, `Many` used multiple times.
    let mut ok = QttTermCert::new();
    ok.bindings.push(QttBindingDecl { id: 0, qty: Qty::Zero, node: h })
        .expect("bindings capacity");
    ok.bindings.push(QttBindingDecl { id: 1, qty: Qty::One, node: h }).expect("bindings capacity");
    ok.bindings.push(QttBindingDecl { id: 2, qty: Qty::Many, node: h })
        .expect("bindings capacity");
    // Inspect `One` inside `Zero` proof context (0 * 1 = 0, does not consume!)
    ok.ops.push(QttCheckOp::Use { binding: 1, ctx_qty: Qty::Zero, sink_is_runtime: false })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::EraseGhost { binding: 0 }).expect("ops capacity");
    ok.ops.push(QttCheckOp::BranchBegin).expect("ops capacity");
    ok.ops.push(QttCheckOp::Use { binding: 1, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::Use { binding: 2, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::BranchAlt).expect("ops capacity");
    ok.ops.push(QttCheckOp::Use { binding: 1, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::Use { binding: 2, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::Use { binding: 2, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    ok.ops.push(QttCheckOp::BranchEnd).expect("ops capacity");

    let verified = ProofKernel::verify_qtt(&ok).expect("valid QTT");
    assert_eq!(verified.erased_ghosts, 1);
    assert_eq!(verified.linear_consumed, 1);
    assert_eq!(verified.ghost_nodes_remaining, 0);

    // 2. Double-use of `Qty::One` rejected.
    let mut dup = QttTermCert::new();
    dup.bindings.push(QttBindingDecl { id: 1, qty: Qty::One, node: h })
        .expect("bindings capacity");
    dup.ops.push(QttCheckOp::Use { binding: 1, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    dup.ops.push(QttCheckOp::Use { binding: 1, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    assert_eq!(ProofKernel::verify_qtt(&dup), Err(KernelError::LinearDuplicated { binding: 1 }));

    // 3. Dropped `Qty::One` rejected.
    let mut dropped = QttTermCert::new();
    dropped.bindings.push(QttBindingDecl { id: 7, qty: Qty::One, node: h })
        .expect("bindings capacity");
    assert_eq!(ProofKernel::verify_qtt(&dropped), Err(KernelError::LinearDropped { binding: 7 }));

    // 4. Asymmetric branch consumption of `Qty::One` rejected.
    let mut mismatch = QttTermCert::new();
    mismatch.bindings.push(QttBindingDecl { id: 3, qty: Qty::One, node: h })
        .expect("bindings capacity");
    mismatch.ops.push(QttCheckOp::BranchBegin).expect("ops capacity");
    mismatch.ops.push(QttCheckOp::Use {
        binding: 3,
        ctx_qty: Qty::One,
        sink_is_runtime: true,
    }).expect("ops capacity");
    mismatch.ops.push(QttCheckOp::BranchAlt).expect("ops capacity");
    mismatch.ops.push(QttCheckOp::BranchEnd).expect("ops capacity");
    assert_eq!(
        ProofKernel::verify_qtt(&mismatch),
        Err(KernelError::LinearBranchMismatch { binding: 3 })
    );

    // 5. `Qty::Zero` ghost leaking into runtime sink rejected.
    let mut leak = QttTermCert::new();
    leak.bindings.push(QttBindingDecl { id: 9, qty: Qty::Zero, node: h })
        .expect("bindings capacity");
    leak.ops.push(QttCheckOp::Use { binding: 9, ctx_qty: Qty::One, sink_is_runtime: true })
        .expect("ops capacity");
    assert_eq!(
        ProofKernel::verify_qtt(&leak),
        Err(KernelError::GhostLeakToRuntime { binding: 9 })
    );

    // A runtime use cannot evade linear counting by claiming an erased context.
    let mut hidden = QttTermCert::new();
    hidden.bindings.push(QttBindingDecl { id: 2, qty: Qty::One, node: h }).expect("binding");
    for ctx_qty in [Qty::Zero, Qty::One] {
        hidden.ops.push(QttCheckOp::Use { binding: 2, ctx_qty, sink_is_runtime: true })
            .expect("use");
    }
    assert_eq!(ProofKernel::verify_qtt(&hidden), Err(KernelError::InvalidQttCert));

    // 6. Ghost erased in only one branch arm MUST still leave 1 ghost remaining.
    let mut half_ghost = QttTermCert::new();
    half_ghost.bindings.push(QttBindingDecl { id: 12, qty: Qty::Zero, node: h })
        .expect("bindings capacity");
    half_ghost.ops.push(QttCheckOp::BranchBegin).expect("ops capacity");
    half_ghost.ops.push(QttCheckOp::EraseGhost { binding: 12 }).expect("ops capacity");
    half_ghost.ops.push(QttCheckOp::BranchAlt).expect("ops capacity");
    half_ghost.ops.push(QttCheckOp::BranchEnd).expect("ops capacity");
    let half_res = ProofKernel::verify_qtt(&half_ghost).expect("checks cleanly");
    assert_eq!(half_res.erased_ghosts, 0);
    assert_eq!(half_res.ghost_nodes_remaining, 1);
}

// ---------------------------------------------------------------------------
// 4. Non-Monotonic Resource Solver & Interval Arithmetic Oracle Tests
// ---------------------------------------------------------------------------

#[test]
fn resource_solver_non_monotonic_transitions_and_rejection() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut solver = LinearGuard::new(ResourceSolver::new(), |s| s.drop_with(handle));

        let outer = ScopeId(1);
        let inner = ScopeId(2);
        solver
            .alloc_resource(
                ResourceId(10),
                AccessMode::ExclusiveWrite,
                Qty::One,
                outer,
                DisjointClass(1),
                0,
                128,
            )
            .expect("alloc");

        // A single live linear frame cannot back two exported obligations.
        let mut duplicate = solver.current_boundary().expect("live frame");
        let live = LinearGuard::new(solver.emit_proof(&duplicate).expect("emit"), |p| {
            p.drop_with(handle)
        });
        let slot = duplicate.slots.as_slice()[0];
        duplicate.slots.push(slot).expect("duplicate slot");
        assert!(ProofKernel::verify_resource(&live, &duplicate).is_err());
        match solver.emit_proof(&duplicate) {
            Err(error) => assert_eq!(error, ResourceError::BoundaryMismatch(slot.res)),
            Ok(proof) => {
                proof.drop_with(handle);
                panic!("duplicate linear export accepted");
            }
        }

        // Non-monotonic borrow & release cycle: `&mut` -> release -> two `&` -> release!
        solver.borrow_mut(ResourceId(10), LoanId(1), inner).expect("mut loan");
        // Simultaneous `&` while `&mut` active MUST fail.
        assert_eq!(
            solver.borrow_shared(ResourceId(10), LoanId(2), inner),
            Err(ResourceError::AliasConflict { res: ResourceId(10) })
        );
        solver.release_loan(LoanId(1)).expect("release mut");

        solver.borrow_shared(ResourceId(10), LoanId(2), inner).expect("shared 1");
        solver.borrow_shared(ResourceId(10), LoanId(3), inner).expect("shared 2");
        // Simultaneous `&mut` while `&` active MUST fail.
        assert_eq!(
            solver.borrow_mut(ResourceId(10), LoanId(4), inner),
            Err(ResourceError::AliasConflict { res: ResourceId(10) })
        );
        solver.release_loan(LoanId(2)).expect("release s1");
        solver.release_loan(LoanId(3)).expect("release s2");

        // Separating conjunction `SplitFrame` -> `JoinFrame` -> `Consume`.
        solver
            .split_frame(
                ResourceId(10),
                ResourceId(11),
                ResourceId(12),
                DisjointClass(11),
                DisjointClass(12),
                64,
            )
            .expect("split");
        solver
            .join_frame(ResourceId(11), ResourceId(12), ResourceId(13), DisjointClass(13))
            .expect("join");
        solver.consume(ResourceId(13)).expect("consume");
        // Double-consume MUST fail.
        assert_eq!(
            solver.consume(ResourceId(13)),
            Err(ResourceError::UnknownResource(ResourceId(13)))
        );
        solver.end_scope(inner).expect("end inner");

        let boundary = BoundaryContract::new();
        let res_proof =
            LinearGuard::new(solver.emit_proof(&boundary).expect("emit"), |p| p.drop_with(handle));
        let verified = ProofKernel::verify_resource(&res_proof, &boundary).expect("kernel ok");
        assert_eq!(verified.ops_checked, 11);

        // Forged raw ResourceProof with overlapping exclusive allocations MUST be rejected by kernel.
        let mut forged_ops =
            LinearGuard::new(CompactVec::<ResourceOp>::new(), |v| v.drop_with(handle));
        forged_ops
            .try_push(
                ResourceOp::Alloc {
                    res: ResourceId(1),
                    mode: AccessMode::ExclusiveWrite,
                    qty: Qty::Many,
                    scope: outer,
                    disjoint_group: DisjointClass(1),
                    byte_lo: 0,
                    byte_hi: 64,
                },
            )
            .expect("op0");
        forged_ops
            .try_push(
                ResourceOp::Alloc {
                    res: ResourceId(2),
                    mode: AccessMode::ExclusiveWrite,
                    qty: Qty::Many,
                    scope: outer,
                    disjoint_group: DisjointClass(2),
                    byte_lo: 32,
                    byte_hi: 96,
                },
            )
            .expect("op1");
        let forged_digest = compute_resource_proof_digest(forged_ops.as_slice());
        let forged = LinearGuard::new(
            ResourceProof { ops: LinearGuard::dismiss(forged_ops), digest: forged_digest },
            |p| p.drop_with(handle),
        );
        assert_eq!(
            ProofKernel::verify_resource(&forged, &boundary),
            Err(KernelError::ResourceViolation { op_index: 1 })
        );
    }
    counting.assert_empty();
}

#[test]
fn arith_oracle_bounds_disjoint_slices_diff_chains_and_rejection() {
    let mut oracle = ArithOracle::new();
    oracle.set_bound(0, Interval::new(0, 15).expect("iv")).expect("idx");
    oracle.set_bound(1, Interval::new(16, 64).expect("iv")).expect("len");

    let ib = oracle.prove_in_bounds(0, 1).expect("in bounds");
    let _ = ProofKernel::verify_arith(&ib).expect("kernel verifies bounds");

    // Disjoint byte slices: [100, 100+32) and [132, 132+64).
    oracle.set_bound(2, Interval::const_val(100)).expect("a_base");
    oracle.set_bound(3, Interval::new(0, 32).expect("iv")).expect("a_len");
    oracle.set_bound(4, Interval::const_val(132)).expect("b_base");
    oracle.set_bound(5, Interval::new(0, 64).expect("iv")).expect("b_len");
    let disj = oracle.prove_disjoint_slices(2, 3, 4, 5).expect("disjoint");
    let _ = ProofKernel::verify_arith(&disj).expect("kernel verifies disjoint");

    // Overlapping slices rejected: [100, 140) vs [132, 196).
    oracle.set_bound(6, Interval::const_val(40)).expect("overlap_len");
    assert_eq!(oracle.prove_disjoint_slices(2, 6, 4, 5), Err(ArithError::NotProvable));
    oracle.set_bound(7, Interval::const_val(0)).expect("empty length");
    let empty = oracle.prove_disjoint_slices(2, 6, 4, 7).expect("empty interior slice");
    let _ = ProofKernel::verify_arith(&empty).expect("kernel verifies empty slice");

    // Difference-logic chain: v10 - v11 <= 2, v11 - v12 <= 3 => v10 - v12 <= 5.
    oracle.add_diff(10, 11, 2).expect("e1");
    oracle.add_diff(11, 12, 3).expect("e2");
    let diff = oracle.prove_difference_bound(10, 12, 5).expect("diff bound");
    assert_eq!(diff.diff_chain.len(), 2);
    let _ = ProofKernel::verify_arith_with_edges(&diff, oracle.edges())
        .expect("kernel verifies diff chain against trusted edges");
    // Unbacked difference edges MUST be rejected by kernel.
    assert_eq!(ProofKernel::verify_arith(&diff), Err(KernelError::InvalidArithProof));
    assert_eq!(oracle.prove_difference_bound(10, 12, 4), Err(ArithError::NotProvable));

    // Forged ArithProof claiming overlapping ranges are disjoint MUST be rejected by kernel.
    let bad_claim = ArithClaim::DisjointByteRanges { a_lo: 0, a_hi: 20, b_lo: 10, b_hi: 30 };
    let bad_chain = FixedVec::new();
    let bad_proof = ArithProof {
        claim: bad_claim,
        diff_chain: bad_chain,
        digest: compute_arith_proof_digest(bad_claim, &[]),
    };
    assert_eq!(ProofKernel::verify_arith(&bad_proof), Err(KernelError::InvalidArithProof));
}

// ---------------------------------------------------------------------------
// 5. All 4 Pluggable Games (Positive Proofs + Planted-Bug Rejection)
// ---------------------------------------------------------------------------

#[test]
fn four_games_positive_and_planted_bug_rejection() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {

        // --- Game 1: RustTraitGame (supertraits + blankets + coherence + assoc type eq) ---
        let trait_ok = RustTraitGame::solve_and_verify(
            &TraitQuery {
                impls: &[(1, 10, 100)],              // MyType: Ord (crate 100)
                supertraits: &[(10, 11), (11, 12)],  // Ord: PartialOrd: Eq
                blankets: &[(20, 12)],               // impl<T: Eq> HashKey for T
                target_ty: 1,
                target_trait: 20,
            },
        )
        .expect("trait resolved via supertrait + blanket");
        assert!(trait_ok.steps_checked >= 4);

        // Planted coherence overlap: two crates (100, 200) implement (1, 10).
        assert_eq!(
            RustTraitGame::solve_and_verify(
                &TraitQuery {
                    impls: &[(1, 10, 100), (1, 10, 200)],
                    supertraits: &[],
                    blankets: &[],
                    target_ty: 1,
                    target_trait: 10,
                },
            ),
            Err(GameError::TraitCoherenceOverlap { ty: 1, trait_id: 10 })
        );

        // Associated-type congruence proof via Egglog e-graph!
        let assoc_eq = RustTraitGame::prove_assoc_type_congruence(
            TermOp(50), // Vec<_>
            TermOp(51), // <_ as Iter>::Item
            TermOp(52), // MyIter
            TermOp(53), // u32
        )
        .expect("assoc type congruence verified");
        assert!(assoc_eq.steps_checked >= 2);

        // --- Game 2: BorrowGame ---
        let borrow_slots = [ResourceSlot {
            res: ResourceId(1),
            mode: AccessMode::ExclusiveWrite,
            qty: Qty::One,
            scope: ScopeId(1),
            disjoint_group: DisjointClass(1),
        }];
        let borrow_ok = BorrowGame::check_and_certify(
            &BorrowProgram {
                fn_id: 1,
                fn_hash: DefHash::hash_domain(b"fn", b"borrow_ok"),
                scope: ScopeId(1),
                cfg_edges: &[(0, 1), (1, 2), (2, 3)],
                shared_loans: &[(10, 1, 0, 1)],
                mut_loans: &[(11, 1, 2, 3)],
                moves: &[],
                uses: &[(1, 0), (1, 2)],
                boundary_slots: &borrow_slots,
            },
        )
        .expect("valid borrow program");
        assert_eq!(borrow_ok.game(), SafetyGameKind::Borrow);
        assert_eq!(borrow_ok.proof().runtime_tag_bytes, 0);

        // Planted bug #1: `&mut` + `&` active simultaneously at point 1.
        assert_eq!(
            BorrowGame::check_and_certify(
                &BorrowProgram {
                    fn_id: 2,
                    fn_hash: DefHash::hash_domain(b"fn", b"borrow_alias"),
                    scope: ScopeId(1),
                    cfg_edges: &[(0, 1), (1, 2)],
                    shared_loans: &[(10, 1, 0, 2)],
                    mut_loans: &[(11, 1, 1, 2)],
                    moves: &[],
                    uses: &[],
                    boundary_slots: &borrow_slots,
                },
            ),
            Err(GameError::BorrowAliasConflict)
        );

        // Planted bug #2: use-after-move along CFG.
        assert_eq!(
            BorrowGame::check_and_certify(
                &BorrowProgram {
                    fn_id: 3,
                    fn_hash: DefHash::hash_domain(b"fn", b"borrow_uam"),
                    scope: ScopeId(1),
                    cfg_edges: &[(0, 1), (1, 2)],
                    shared_loans: &[],
                    mut_loans: &[],
                    moves: &[(1, 0)],
                    uses: &[(1, 2)],
                    boundary_slots: &borrow_slots,
                },
            ),
            Err(GameError::BorrowUseAfterMove)
        );

        // A loan is itself a use. Only the two CFG points matter across this wide span.
        assert_eq!(
            BorrowGame::check_and_certify(&BorrowProgram {
                fn_id: 4,
                fn_hash: DefHash::hash_domain(b"fn", b"loan_after_move"),
                scope: ScopeId(1),
                cfg_edges: &[(0, 1), (1, u32::MAX - 1)],
                shared_loans: &[(10, 1, 1, u32::MAX)],
                mut_loans: &[],
                moves: &[(1, 0)],
                uses: &[],
                boundary_slots: &[],
            }),
            Err(GameError::BorrowUseAfterMove)
        );

        // --- Game 3: RegionGame ---
        let r_outer = ScopeId(10);
        let r_inner = ScopeId(11);
        let region_slots = [ResourceSlot {
            res: ResourceId(20),
            mode: AccessMode::SharedRead,
            qty: Qty::Many,
            scope: r_outer,
            disjoint_group: DisjointClass(20),
        }];
        let region_ok = RegionGame::check_and_certify(
            &RegionProgram {
                fn_id: 10,
                fn_hash: DefHash::hash_domain(b"fn", b"region_ok"),
                regions: &[r_outer, r_inner],
                parents: &[(r_outer, r_inner)],
                allocs: &[(1, r_outer), (2, r_inner)],
                uses_in_region: &[(1, r_inner), (2, r_inner)],
                region_ends: &[(r_inner, 5)],
                uses_at_pt: &[],
                closed_scopes: &[r_inner],
                boundary_slots: &region_slots,
            },
        )
        .expect("valid region program");
        assert_eq!(region_ok.game(), SafetyGameKind::Region);

        // Planted bug #1: inner allocation escapes into outer region.
        assert_eq!(
            RegionGame::check_and_certify(
                &RegionProgram {
                    fn_id: 11,
                    fn_hash: DefHash::hash_domain(b"fn", b"region_escape"),
                    regions: &[r_outer, r_inner],
                    parents: &[(r_outer, r_inner)],
                    allocs: &[(2, r_inner)],
                    uses_in_region: &[(2, r_outer)],
                    region_ends: &[],
                    uses_at_pt: &[],
                    closed_scopes: &[r_inner],
                    boundary_slots: &region_slots,
                },
            ),
            Err(GameError::RegionEscapeViolation)
        );

        // Planted bug #2: use-after-region-end (`use_pt = 6 > end_pt = 5`).
        assert_eq!(
            RegionGame::check_and_certify(
                &RegionProgram {
                    fn_id: 12,
                    fn_hash: DefHash::hash_domain(b"fn", b"region_uaf"),
                    regions: &[r_outer, r_inner],
                    parents: &[(r_outer, r_inner)],
                    allocs: &[(2, r_inner)],
                    uses_in_region: &[(2, r_inner)],
                    region_ends: &[(r_inner, 5)],
                    uses_at_pt: &[(2, 6)],
                    closed_scopes: &[r_inner],
                    boundary_slots: &region_slots,
                },
            ),
            Err(GameError::RegionEscapeViolation)
        );

        // --- Game 4: SepLogicGame ---
        let sep_slots = [
            ResourceSlot {
                res: ResourceId(101),
                mode: AccessMode::ExclusiveWrite,
                qty: Qty::One,
                scope: ScopeId(1),
                disjoint_group: DisjointClass(101),
            },
            ResourceSlot {
                res: ResourceId(102),
                mode: AccessMode::ExclusiveWrite,
                qty: Qty::One,
                scope: ScopeId(1),
                disjoint_group: DisjointClass(102),
            },
        ];
        let sep_ok = SepLogicGame::check_and_certify(
            &SepLogicProgram {
                fn_id: 20,
                fn_hash: DefHash::hash_domain(b"fn", b"sep_ok"),
                owned_cells: &[(1, 0), (1, 1), (2, 2), (2, 3)],
                sep_conjs: &[(3, 1, 2)],
                frame_split: Some(FrameSplitSpec {
                    whole: ResourceId(100),
                    left: ResourceId(101),
                    right: ResourceId(102),
                    mode: AccessMode::ExclusiveWrite,
                    left_group: DisjointClass(101),
                    right_group: DisjointClass(102),
                    base: 0,
                    len: 256,
                    mid: 128,
                    scope: ScopeId(1),
                }),
                boundary_slots: &sep_slots,
            },
        )
        .expect("valid sep logic program");
        assert_eq!(sep_ok.game(), SafetyGameKind::SepLogic);

        // Planted bug: overlapping cell `2` owned by BOTH `left (1)` and `right (2)` in `P * Q`.
        assert_eq!(
            SepLogicGame::check_and_certify(
                &SepLogicProgram {
                    fn_id: 21,
                    fn_hash: DefHash::hash_domain(b"fn", b"sep_overlap"),
                    owned_cells: &[(1, 0), (1, 2), (2, 2), (2, 3)],
                    sep_conjs: &[(3, 1, 2)],
                    frame_split: None,
                    boundary_slots: &sep_slots,
                },
            ),
            Err(GameError::SepLogicFrameOverlap)
        );
    }
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 6. Cross-Game Composition Proof + Adversarial Forgery Falsification
// ---------------------------------------------------------------------------

#[test]
fn cross_game_composition_and_adversarial_falsification() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {

        let outer = ScopeId(1);
        let helper_inner = ScopeId(2);
        let longer_scope = ScopeId(99);

        // 1. Caller checked by `BorrowGame`: holds shared `cfg`, owned linear `buf_a`,
        //    owned linear `buf_b`, erased ghost token `ghost_tok`, and `&mut` `scratch_mut`.
        let caller_slots = [
            ResourceSlot {
                res: ResourceId(1),
                mode: AccessMode::SharedRead,
                qty: Qty::Many,
                scope: outer,
                disjoint_group: DisjointClass(1),
            },
            ResourceSlot {
                res: ResourceId(2),
                mode: AccessMode::OwnedConsume,
                qty: Qty::One,
                scope: outer,
                disjoint_group: DisjointClass(2),
            },
            ResourceSlot {
                res: ResourceId(3),
                mode: AccessMode::OwnedConsume,
                qty: Qty::One,
                scope: outer,
                disjoint_group: DisjointClass(3),
            },
            ResourceSlot {
                res: ResourceId(4),
                mode: AccessMode::SharedRead,
                qty: Qty::Zero,
                scope: outer,
                disjoint_group: DisjointClass(4),
            },
            ResourceSlot {
                res: ResourceId(5),
                mode: AccessMode::ExclusiveWrite,
                qty: Qty::One,
                scope: outer,
                disjoint_group: DisjointClass(5),
            },
        ];
        let caller = BorrowGame::check_and_certify(
            &BorrowProgram {
                fn_id: 500,
                fn_hash: DefHash::hash_domain(b"fn", b"pipeline_borrow_caller"),
                scope: outer,
                cfg_edges: &[(0, 1), (1, 2)],
                shared_loans: &[(1, 1, 0, 2)],
                mut_loans: &[(2, 2, 0, 1), (3, 3, 1, 2)],
                moves: &[],
                uses: &[(1, 0), (2, 0), (3, 1)],
                boundary_slots: &caller_slots,
            },
        )
        .expect("caller certified by BorrowGame");

        // 2. Helper checked by `RegionGame`: reads `cfg` (&) and uses local arena `helper_inner`.
        let helper_slots = [ResourceSlot {
            res: ResourceId(50),
            mode: AccessMode::SharedRead,
            qty: Qty::Many,
            scope: outer,
            disjoint_group: DisjointClass(50),
        }];
        let region_helper = RegionGame::check_and_certify(
            &RegionProgram {
                fn_id: 501,
                fn_hash: DefHash::hash_domain(b"fn", b"arena_parse_region_helper"),
                regions: &[outer, helper_inner],
                parents: &[(outer, helper_inner)],
                allocs: &[(1, helper_inner)],
                uses_in_region: &[(1, helper_inner)],
                region_ends: &[(helper_inner, 10)],
                uses_at_pt: &[],
                closed_scopes: &[helper_inner],
                boundary_slots: &helper_slots,
            },
        )
        .expect("helper certified by RegionGame");

        // 2b. A region helper demanding `longer_scope` (not outlived by `outer`).
        let long_helper_slots = [ResourceSlot {
            res: ResourceId(51),
            mode: AccessMode::SharedRead,
            qty: Qty::Many,
            scope: longer_scope,
            disjoint_group: DisjointClass(51),
        }];
        let long_region_helper = RegionGame::check_and_certify(
            &RegionProgram {
                fn_id: 503,
                fn_hash: DefHash::hash_domain(b"fn", b"long_scope_region_helper"),
                regions: &[longer_scope],
                parents: &[],
                allocs: &[],
                uses_in_region: &[],
                region_ends: &[],
                uses_at_pt: &[],
                closed_scopes: &[],
                boundary_slots: &long_helper_slots,
            },
        )
        .expect("long helper certified");

        // 3. Kernel checked by `SepLogicGame`: linearly consumes two disjoint owned buffers!
        let sep_slots = [
            ResourceSlot {
                res: ResourceId(60),
                mode: AccessMode::OwnedConsume,
                qty: Qty::One,
                scope: outer,
                disjoint_group: DisjointClass(60),
            },
            ResourceSlot {
                res: ResourceId(61),
                mode: AccessMode::OwnedConsume,
                qty: Qty::One,
                scope: outer,
                disjoint_group: DisjointClass(61),
            },
        ];
        let sep_kernel = SepLogicGame::check_and_certify(
            &SepLogicProgram {
                fn_id: 502,
                fn_hash: DefHash::hash_domain(b"fn", b"disjoint_copy_sep_kernel"),
                owned_cells: &[(10, 100), (20, 200)],
                sep_conjs: &[(30, 10, 20)],
                frame_split: Some(FrameSplitSpec {
                    whole: ResourceId(59),
                    left: ResourceId(60),
                    right: ResourceId(61),
                    mode: AccessMode::OwnedConsume,
                    left_group: DisjointClass(60),
                    right_group: DisjointClass(61),
                    base: 0,
                    len: 512,
                    mid: 256,
                    scope: outer,
                }),
                boundary_slots: &sep_slots,
            },
        )
        .expect("kernel certified by SepLogicGame");

        // --- Valid 3-Game Composition: Borrow -> (Region + SepLogic) ---
        let comp = ProofKernel::verify_composition(
            &caller,
            &[
                CalleeInvocation {
                    callee: &region_helper,
                    bindings: &[CallBinding { caller_slot: 0, callee_slot: 0 }],
                },
                CalleeInvocation {
                    callee: &sep_kernel,
                    bindings: &[
                        CallBinding { caller_slot: 1, callee_slot: 0 },
                        CallBinding { caller_slot: 2, callee_slot: 1 },
                    ],
                },
            ],
            &[],
        )
        .expect("cross-game composition verified");
        assert_eq!(comp.callee_count, 2);
        assert_eq!(comp.checked_bindings, 3);
        assert_eq!(comp.wrapper_allocations, 0);
        assert_eq!(comp.runtime_tag_bytes, 0);

        // --- Adversarial Falsification #1: Aliasing same caller slot into both SepLogic slots ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &sep_kernel,
                    bindings: &[
                        CallBinding { caller_slot: 1, callee_slot: 0 },
                        CallBinding { caller_slot: 1, callee_slot: 1 },
                    ],
                }],
                &[],
            ),
            Err(KernelError::CrossGameAliasViolation { res: ResourceId(2) })
        );

        // --- Adversarial Falsification #2: Mode escalation SharedRead / ExclusiveWrite -> OwnedConsume ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &sep_kernel,
                    bindings: &[
                        CallBinding { caller_slot: 0, callee_slot: 0 },
                        CallBinding { caller_slot: 2, callee_slot: 1 },
                    ],
                }],
                &[],
            ),
            Err(KernelError::AccessModeEscalation { caller_slot: 0, callee_slot: 0 })
        );
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &sep_kernel,
                    bindings: &[
                        CallBinding { caller_slot: 4, callee_slot: 0 },
                        CallBinding { caller_slot: 2, callee_slot: 1 },
                    ],
                }],
                &[],
            ),
            Err(KernelError::AccessModeEscalation { caller_slot: 4, callee_slot: 0 })
        );

        // --- Adversarial Falsification #3: Linear double-consume across two calls ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[
                    CalleeInvocation {
                        callee: &sep_kernel,
                        bindings: &[
                            CallBinding { caller_slot: 1, callee_slot: 0 },
                            CallBinding { caller_slot: 2, callee_slot: 1 },
                        ],
                    },
                    CalleeInvocation {
                        callee: &sep_kernel,
                        bindings: &[
                            CallBinding { caller_slot: 1, callee_slot: 0 },
                            CallBinding { caller_slot: 2, callee_slot: 1 },
                        ],
                    },
                ],
                &[],
            ),
            Err(KernelError::LinearDuplicated { binding: 1 })
        );

        // --- Adversarial Falsification #4: Scope outlives violation (no verified outlives edge) ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &long_region_helper,
                    bindings: &[CallBinding { caller_slot: 0, callee_slot: 0 }],
                }],
                &[],
            ),
            Err(KernelError::ScopeOutlivesViolation {
                caller_scope: outer,
                callee_scope: longer_scope,
            })
        );

        // --- Adversarial Falsification #4b: Missing callee slot rejected ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &sep_kernel,
                    bindings: &[CallBinding { caller_slot: 1, callee_slot: 0 }],
                }],
                &[],
            ),
            Err(KernelError::InvalidCallSlot { caller_slot: u8::MAX, callee_slot: 1 })
        );

        // --- Adversarial Falsification #5: Ghost Qty::Zero passed into runtime callee slot ---
        assert_eq!(
            ProofKernel::verify_composition(
                &caller,
                &[CalleeInvocation {
                    callee: &region_helper,
                    bindings: &[CallBinding { caller_slot: 3, callee_slot: 0 }],
                }],
                &[],
            ),
            Err(KernelError::GhostLeakToRuntime { binding: 3 })
        );

        // --- Adversarial Falsification #6: Forged MemSafetyProof directly at kernel waist ---
        let dummy_goal = Fact::new1(RelationId(999), 1);
        let mut dummy_steps =
            LinearGuard::new(CompactVec::<ProofStep>::new(), |v| v.drop_with(handle));
        dummy_steps
            .try_push(ProofStep { fact: dummy_goal, derivation: StepDerivation::Base })
            .expect("step");
        let dummy_tree_digest = compute_proof_tree_digest(dummy_goal, dummy_steps.as_slice());
        let dummy_tree = LinearGuard::new(
            ProofTree {
                goal: dummy_goal,
                steps: LinearGuard::dismiss(dummy_steps),
                digest: dummy_tree_digest,
            },
            |t| t.drop_with(handle),
        );
        let dummy_res = LinearGuard::new(
            ResourceProof { ops: CompactVec::new(), digest: compute_resource_proof_digest(&[]) },
            |r| r.drop_with(handle),
        );
        let dummy_qtt = QttTermCert::new();

        // 6a: Non-zero runtime_tag_bytes rejected.
        let mut forged_tag = MemSafetyProof {
            fn_hash: DefHash::ZERO,
            game: SafetyGameKind::StaticCap,
            abi_boundary: BoundaryContract::new(),
            derivation_goal: dummy_goal,
            derivation_digest: dummy_tree.digest,
            resource_digest: dummy_res.digest,
            arith_digest: None,
            qtt_erased_ghosts: 0,
            qtt_linear_consumed: 0,
            runtime_tag_bytes: 8,
            proof_digest: DefHash::ZERO,
        };
        forged_tag.proof_digest = compute_mem_safety_digest(&forged_tag);
        assert_eq!(
            ProofKernel::certify_mem_safety(
                forged_tag,
                &dummy_qtt,
                &[],
                &[dummy_goal],
                &dummy_tree,
                &dummy_res,
                None,
            ),
            Err(KernelError::NonZeroRuntimeOverhead { tag_bytes: 8 })
        );

        // 6b: Corrupted digest rejected.
        let forged_digest = MemSafetyProof {
            fn_hash: DefHash::ZERO,
            game: SafetyGameKind::StaticCap,
            abi_boundary: BoundaryContract::new(),
            derivation_goal: dummy_goal,
            derivation_digest: dummy_tree.digest,
            resource_digest: dummy_res.digest,
            arith_digest: None,
            qtt_erased_ghosts: 0,
            qtt_linear_consumed: 0,
            runtime_tag_bytes: 0,
            proof_digest: DefHash([0xAB; 32]),
        };
        assert_eq!(
            ProofKernel::certify_mem_safety(
                forged_digest,
                &dummy_qtt,
                &[],
                &[dummy_goal],
                &dummy_tree,
                &dummy_res,
                None,
            ),
            Err(KernelError::DigestMismatch)
        );

        // 6c: Boundary contract with colliding exclusive DisjointClass rejected.
        let mut bad_boundary = BoundaryContract::new();
        bad_boundary.slots.push(ResourceSlot {
            res: ResourceId(1),
            mode: AccessMode::ExclusiveWrite,
            qty: Qty::Many,
            scope: outer,
            disjoint_group: DisjointClass(7),
        }).expect("slots capacity");
        bad_boundary.slots.push(ResourceSlot {
            res: ResourceId(2),
            mode: AccessMode::ExclusiveWrite,
            qty: Qty::Many,
            scope: outer,
            disjoint_group: DisjointClass(7),
        }).expect("slots capacity");
        let mut forged_alias = MemSafetyProof {
            fn_hash: DefHash::ZERO,
            game: SafetyGameKind::StaticCap,
            abi_boundary: bad_boundary,
            derivation_goal: dummy_goal,
            derivation_digest: dummy_tree.digest,
            resource_digest: dummy_res.digest,
            arith_digest: None,
            qtt_erased_ghosts: 0,
            qtt_linear_consumed: 0,
            runtime_tag_bytes: 0,
            proof_digest: DefHash::ZERO,
        };
        forged_alias.proof_digest = compute_mem_safety_digest(&forged_alias);
        assert_eq!(
            ProofKernel::certify_mem_safety(
                forged_alias,
                &dummy_qtt,
                &[],
                &[dummy_goal],
                &dummy_tree,
                &dummy_res,
                None,
            ),
            Err(KernelError::InvalidBoundaryContract)
        );
    }
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 7. Polymorphic `ProofProducer` Seam + Deterministic Property Fuzz
// ---------------------------------------------------------------------------

fn invoke_producer<#[blaze::linear] P: ProofProducer>(
    producer: &mut P,
    query: &P::Query,
) -> Result<KernelProof, P::Error> using alloc: Alloc<'_> {
    producer.produce(query)
}

#[test]
fn proof_producer_polymorphic_dispatch_across_all_three_solvers() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {

        // 1. EgglogEngine via ProofProducer
        let mut egg = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(handle));
        let a = egg.egraph_mut().add_term(TermOp(1), &[]).expect("a");
        let b = egg.egraph_mut().add_term(TermOp(2), &[]).expect("b");
        let _ = egg.add_eq_axiom(a, b, RuleId(5)).expect("ax");
        let eq_kp = invoke_producer(&mut *egg, &EgglogQuery::Equality { lhs: a, rhs: b })
            .expect("produce eq");
        match eq_kp {
            KernelProof::Equality(p) => {
                let g = LinearGuard::new(p, |x| x.drop_with(handle));
                let _ = ProofKernel::verify_equality(egg.declared_axioms(), &g).expect("ok");
            }
            KernelProof::Derivation(t) => {
                t.drop_with(handle);
                panic!("expected Equality");
            }
            KernelProof::Arithmetic(_) => panic!("expected Equality"),
            KernelProof::Resource(r) => {
                r.drop_with(handle);
                panic!("expected Equality");
            }
        }

        // 2. ResourceSolver via ProofProducer
        let mut res = LinearGuard::new(ResourceSolver::new(), |s| s.drop_with(handle));
        res.alloc_resource(
            ResourceId(1),
            AccessMode::ExclusiveWrite,
            Qty::One,
            ScopeId(1),
            DisjointClass(1),
            0,
            64,
        )
        .expect("alloc");
        res.consume(ResourceId(1)).expect("consume");
        let boundary = BoundaryContract::new();
        let res_kp = invoke_producer(&mut *res, &ResourceQuery { boundary: boundary.clone() })
            .expect("produce resource");
        match res_kp {
            KernelProof::Resource(p) => {
                let g = LinearGuard::new(p, |x| x.drop_with(handle));
                let _ = ProofKernel::verify_resource(&g, &boundary).expect("ok");
            }
            KernelProof::Derivation(t) => {
                t.drop_with(handle);
                panic!("expected Resource");
            }
            KernelProof::Equality(e) => {
                e.drop_with(handle);
                panic!("expected Resource");
            }
            KernelProof::Arithmetic(_) => panic!("expected Resource"),
        }

        // 3. ArithOracle via ProofProducer
        let mut arith = ArithOracle::new();
        let arith_kp = invoke_producer(
            &mut arith,
            &ArithQuery::SlicePartition { base: 1024, len: 256, mid: 64 },
        )
        .expect("produce arith");
        match arith_kp {
            KernelProof::Arithmetic(p) => {
                let _ = ProofKernel::verify_arith(&p).expect("ok");
            }
            KernelProof::Derivation(t) => {
                t.drop_with(handle);
                panic!("expected Arithmetic");
            }
            KernelProof::Equality(e) => {
                e.drop_with(handle);
                panic!("expected Arithmetic");
            }
            KernelProof::Resource(r) => {
                r.drop_with(handle);
                panic!("expected Arithmetic");
            }
        }
    }
    counting.assert_empty();
}

#[test]
fn deterministic_property_fuzz_reachability_and_kernel_verification() {
    let counting = Counting::new(heap().alloc());
    let mut rng_state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u32 = || -> u32 {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        u32::try_from(rng_state & 0xFFFF_FFFF).unwrap_or(0)
    };

    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let edge = RelationId(1);
        let reach = RelationId(2);
        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);

        for _seed in 0..24u32 {
            let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(handle));
            engine
                .add_rule(
                    HornClause::rule1(
                        RuleId(1),
                        Atom::new2(reach, v0, v1),
                        Atom::new2(edge, v0, v1),
                    ),
                )
                .expect("r1");
            engine
                .add_rule(
                    HornClause::rule2(
                        RuleId(2),
                        Atom::new2(reach, v0, v2),
                        Atom::new2(reach, v0, v1),
                        Atom::new2(edge, v1, v2),
                    ),
                )
                .expect("r2");

            // Random 8-node directed graph compared against an exact adjacency-matrix oracle.
            let mut adj = [[false; 8]; 8];
            let mut base = LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(handle));
            for _ in 0..12 {
                let u = next_u32() % 8;
                let v = next_u32() % 8;
                let ui = usize::try_from(u).unwrap_or(0);
                let vi = usize::try_from(v).unwrap_or(0);
                adj[ui][vi] = true;
                let f = Fact::new2(edge, u, v);
                if engine.add_base_fact(f).expect("base") {
                    base.try_push(f).expect("push");
                }
            }
            let _ = engine.saturate(FuelBudget::DEFAULT).expect("saturate");

            // Exact Floyd-Warshall oracle.
            for k in 0..8 {
                for i in 0..8 {
                    for j in 0..8 {
                        if adj[i][k] && adj[k][j] {
                            adj[i][j] = true;
                        }
                    }
                }
            }

            // Every reachable pair MUST be derived and verified by ProofKernel; every unreachable
            // pair MUST be absent!
            for i in 0u32..8 {
                for j in 0u32..8 {
                    let expected = adj[usize::try_from(i).unwrap_or(0)][usize::try_from(j).unwrap_or(0)];
                    let goal = Fact::new2(reach, i, j);
                    assert_eq!(engine.contains_fact(&goal), expected);
                    if expected {
                        let tree = LinearGuard::new(
                            engine.extract_proof(goal).expect("extract").expect("some"),
                            |t| t.drop_with(handle),
                        );
                        let _ =
                            ProofKernel::verify_proof_tree(engine.rules(), base.as_slice(), &tree)
                                .expect("kernel accepts derived proof");
                    }
                }
            }
        }
    }
    counting.assert_empty();
}
