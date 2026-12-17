//! Deterministic `#![no_std]` unit tests for `blaze-qtt`.
//!
//! Covers:
//! 1. QTT `{0, 1, ω}` semiring & lattice laws, `GhostLeakToRuntime` across all runtime sinks,
//!    ghost erasure (`ghost_nodes_remaining == 0`) with runtime semantic-preservation check,
//!    and `One` linear drop/duplicate/branch-mismatch enforcement.
//! 2. Automatic refinement discharge (`n + 0 == 0 + n`, transitive slice bounds, no-overflow
//!    intervals, power-of-two/alignment/modular preservation), verified counterexample refutation,
//!    and nonlinear fallback to `BlazeSemantics`-compatible Lean 4 proof obligations.
//! 3. Opt-in termination checking (Ackermann lexicographic `(m, n)`, mutual recursion, structural
//!    subterms, non-decreasing cycle rejection, unguarded `Nat` rejection, and `Runtime` `loop {}`
//!    exemption), plus end-to-end `derive_nat_measure_rel` integration.

use crate::qtt::{
    BindingId, LeakSite, QttBinOp, QttError, QttIr, QttParam, QttRhs, QttStmt, Qty, check_qtt,
    erase_ghost, eval_erased_runtime, eval_qtt_runtime,
};
use crate::refine::{
    DischargeResult, LeanReason, LinExpr, PredArena, PredId, ProofStep, RefPred, RefineError,
    VarId, VarNames, discharge, discharge_simple, verify_counterexample,
};
use crate::termination::{
    CallEdgeSpec, FnMode, FuncId, FuncTermDecl, MeasureDomain, MeasureRel, MeasureSpec, TermGraph,
    TerminationError, check_termination, derive_nat_measure_rel,
};

// ---------------------------------------------------------------------------
// 1. QTT Semiring, Ghost Erasure, and Linearity Tests
// ---------------------------------------------------------------------------

#[test]
fn qtt_semiring_and_lattice_laws_hold_exhaustively() {
    let all = [Qty::Zero, Qty::One, Qty::Many];

    for a in all {
        // Additive & multiplicative identities + absorbing zero.
        assert_eq!(a.add(Qty::Zero), a);
        assert_eq!(Qty::Zero.add(a), a);
        assert_eq!(a.mul(Qty::One), a);
        assert_eq!(Qty::One.mul(a), a);
        assert_eq!(a.mul(Qty::Zero), Qty::Zero);
        assert_eq!(Qty::Zero.mul(a), Qty::Zero);

        // Reflexivity of lattice partial order & self-compatibility.
        assert!(a.leq(a));
        assert!(a.sub_compatible(a));
        assert_eq!(a.join(a), a);
        assert_eq!(a.meet(a), Some(a));

        for b in all {
            // Commutativity of add & mul.
            assert_eq!(a.add(b), b.add(a));
            assert_eq!(a.mul(b), b.mul(a));

            // Antisymmetry of lattice order.
            if a.leq(b) && b.leq(a) {
                assert_eq!(a, b);
            }
            // Compatibility is dual to usage order.
            assert_eq!(a.sub_compatible(b), b.leq(a));

            for c in all {
                // Associativity of add & mul.
                assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                // Left & right distributivity.
                assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
                assert_eq!(b.add(c).mul(a), b.mul(a).add(c.mul(a)));
                // Transitivity of lattice order.
                if a.leq(b) && b.leq(c) {
                    assert!(a.leq(c));
                }
            }
        }
    }

    // Specific QTT resource laws:
    assert_eq!(Qty::Zero.mul(Qty::Many), Qty::Zero);
    assert_eq!(Qty::One.add(Qty::One), Qty::Many);
    assert!(!Qty::Zero.leq(Qty::One));
    assert!(!Qty::One.leq(Qty::Zero));
    assert_eq!(Qty::Zero.meet(Qty::One), None);
    assert_eq!(Qty::Zero.join(Qty::One), Qty::Many);
    assert!(Qty::Many.sub_compatible(Qty::Zero));
    assert!(Qty::Many.sub_compatible(Qty::One));
    assert!(Qty::Many.sub_compatible(Qty::Many));
    assert!(!Qty::Zero.sub_compatible(Qty::One));
    assert!(!Qty::One.sub_compatible(Qty::Zero));
    assert!(!Qty::One.sub_compatible(Qty::Many));
}

#[test]
fn repeated_uses_stay_unrestricted_and_a_truncated_body_cannot_pass() {
    let mut usage = Qty::One;
    for _ in 0..(crate::MAX_QTT_STMTS * crate::MAX_QTT_CALL_ARGS) {
        usage = usage.add(Qty::One);
        assert_eq!(usage, Qty::Many);
    }

    let mut ir = QttIr::new("full_body");
    let binding = BindingId(0);
    ir.add_param(QttParam { id: binding, name: "token", qty: Qty::One, byte_size: 8 }).unwrap();
    ir.push_stmt(QttStmt::Consume { binding }).unwrap();
    for _ in 1..crate::MAX_QTT_STMTS {
        ir.push_stmt(QttStmt::Nop).unwrap();
    }
    assert_eq!(check_qtt(&ir).unwrap().linear_bindings, 1);
    assert_eq!(ir.push_stmt(QttStmt::Consume { binding }), Err(QttError::CapacityExceeded));
    assert_eq!(check_qtt(&ir), Err(QttError::CapacityExceeded));
    assert_eq!(erase_ghost(&ir), Err(QttError::CapacityExceeded));
}

#[test]
fn ghost_leak_to_runtime_rejected_on_branch_return_store_and_call() {
    // 1. Leak into runtime `if` branch condition.
    let mut ir_branch = QttIr::new("leak_branch");
    ir_branch
        .add_param(QttParam {
            id: BindingId(0),
            name: "proof_cond",
            qty: Qty::Zero,
            byte_size: 8,
        })
        .unwrap();
    ir_branch.push_stmt(QttStmt::If { cond: BindingId(0) }).unwrap();
    ir_branch.push_stmt(QttStmt::EndIf).unwrap();
    assert_eq!(
        check_qtt(&ir_branch),
        Err(QttError::GhostLeakToRuntime {
            binding: BindingId(0),
            site: LeakSite::RuntimeBranchCondition,
        })
    );

    // 2. Leak into runtime return value.
    let mut ir_ret = QttIr::new("leak_return");
    ir_ret
        .add_param(QttParam {
            id: BindingId(1),
            name: "ghost_val",
            qty: Qty::Zero,
            byte_size: 16,
        })
        .unwrap();
    ir_ret
        .push_stmt(QttStmt::Return {
            value: Some(BindingId(1)),
        })
        .unwrap();
    assert_eq!(
        check_qtt(&ir_ret),
        Err(QttError::GhostLeakToRuntime {
            binding: BindingId(1),
            site: LeakSite::RuntimeReturn,
        })
    );

    // 3. Leak into runtime memory store.
    let mut ir_store = QttIr::new("leak_store");
    ir_store
        .add_param(QttParam {
            id: BindingId(0),
            name: "addr",
            qty: Qty::Many,
            byte_size: 8,
        })
        .unwrap();
    ir_store
        .add_param(QttParam {
            id: BindingId(1),
            name: "ghost_payload",
            qty: Qty::Zero,
            byte_size: 8,
        })
        .unwrap();
    ir_store
        .push_stmt(QttStmt::Store {
            addr: BindingId(0),
            value: BindingId(1),
        })
        .unwrap();
    assert_eq!(
        check_qtt(&ir_store),
        Err(QttError::GhostLeakToRuntime {
            binding: BindingId(1),
            site: LeakSite::RuntimeStore,
        })
    );

    // 4. Leak into a runtime call argument.
    let mut ir_call = QttIr::new("leak_call");
    ir_call
        .add_param(QttParam {
            id: BindingId(0),
            name: "ghost_arg",
            qty: Qty::Zero,
            byte_size: 8,
        })
        .unwrap();
    let call_rhs = QttRhs::call(7, &[(BindingId(0), Qty::Many)]).unwrap();
    ir_call
        .push_stmt(QttStmt::Let {
            dst: BindingId(1),
            name: "res",
            qty: Qty::Many,
            byte_size: 8,
            rhs: call_rhs,
        })
        .unwrap();
    assert_eq!(
        check_qtt(&ir_call),
        Err(QttError::GhostLeakToRuntime {
            binding: BindingId(0),
            site: LeakSite::RuntimeCallArg,
        })
    );
}

#[test]
fn ghost_erasure_removes_all_zero_nodes_and_preserves_runtime_semantics() {
    // fn checked_read(addr: ω, idx: ω, proof_ib: 0) -> ω
    let mut ir = QttIr::new("checked_read");
    ir.add_param(QttParam {
        id: BindingId(0),
        name: "addr",
        qty: Qty::Many,
        byte_size: 8,
    })
    .unwrap();
    ir.add_param(QttParam {
        id: BindingId(1),
        name: "idx",
        qty: Qty::Many,
        byte_size: 8,
    })
    .unwrap();
    ir.add_param(QttParam {
        id: BindingId(2),
        name: "proof_ib",
        qty: Qty::Zero,
        byte_size: 32,
    })
    .unwrap();

    // Ghost witness observing a runtime `Many` binding (`0 * ω = 0`, zero runtime ownership cost).
    ir.push_stmt(QttStmt::Let {
        dst: BindingId(3),
        name: "derived_witness",
        qty: Qty::Zero,
        byte_size: 24,
        rhs: QttRhs::ProofWitness {
            subject: BindingId(1),
        },
    })
    .unwrap();
    ir.push_stmt(QttStmt::ProofAssert {
        witness: BindingId(3),
        subject: BindingId(0),
    })
    .unwrap();

    // Runtime call taking `(addr: Many, idx: Many, proof_ib: Zero)` — ghost arg gets stripped!
    let call_rhs = QttRhs::call(
        42,
        &[
            (BindingId(0), Qty::Many),
            (BindingId(1), Qty::Many),
            (BindingId(2), Qty::Zero),
        ],
    )
    .unwrap();
    ir.push_stmt(QttStmt::Let {
        dst: BindingId(4),
        name: "elem",
        qty: Qty::Many,
        byte_size: 8,
        rhs: call_rhs,
    })
    .unwrap();
    ir.push_stmt(QttStmt::Store {
        addr: BindingId(0),
        value: BindingId(4),
    })
    .unwrap();
    ir.push_stmt(QttStmt::Return {
        value: Some(BindingId(4)),
    })
    .unwrap();

    let erased = erase_ghost(&ir).unwrap();
    assert_eq!(erased.ghost_nodes_remaining, 0);
    assert_eq!(erased.ghost_bindings_erased, 2);
    assert_eq!(erased.ghost_stmts_erased, 2);
    assert_eq!(erased.ghost_call_args_erased, 1);
    assert_eq!(erased.ghost_bytes_erased, 56);
    assert_eq!(erased.runtime_params().len(), 2);
    assert_eq!(erased.runtime_stmts().len(), 3);
    assert!(erased.check_report.ghost_observations_of_runtime >= 2);

    // Verify exact runtime semantic preservation across erasure.
    let full_inputs = [(BindingId(0), 0x1000), (BindingId(1), 5), (BindingId(2), 999)];
    let rt_inputs = [(BindingId(0), 0x1000), (BindingId(1), 5)];
    let orig_outcome = eval_qtt_runtime(&ir, &full_inputs).unwrap();
    let erased_outcome = eval_erased_runtime(&erased, &rt_inputs).unwrap();
    assert_eq!(orig_outcome, erased_outcome);
    assert!(orig_outcome.return_value.is_some());
    assert_eq!(orig_outcome.stores_slice().len(), 1);
}

#[test]
fn linear_branch_agreement_and_drop_duplicate_rejection() {
    // 1. Valid: `One` linear handle observed in ghost proof (`0 * 1 = 0`) AND consumed once on each arm.
    let mut ir_ok = QttIr::new("linear_both_arms");
    ir_ok
        .add_param(QttParam {
            id: BindingId(0),
            name: "cond",
            qty: Qty::Many,
            byte_size: 1,
        })
        .unwrap();
    ir_ok
        .add_param(QttParam {
            id: BindingId(1),
            name: "linear_fd",
            qty: Qty::One,
            byte_size: 8,
        })
        .unwrap();
    ir_ok
        .push_stmt(QttStmt::Let {
            dst: BindingId(2),
            name: "fd_witness",
            qty: Qty::Zero,
            byte_size: 8,
            rhs: QttRhs::ProofWitness {
                subject: BindingId(1),
            },
        })
        .unwrap();
    ir_ok
        .push_stmt(QttStmt::ProofAssert {
            witness: BindingId(2),
            subject: BindingId(1),
        })
        .unwrap();
    ir_ok.push_stmt(QttStmt::If { cond: BindingId(0) }).unwrap();
    ir_ok
        .push_stmt(QttStmt::Consume {
            binding: BindingId(1),
        })
        .unwrap();
    ir_ok.push_stmt(QttStmt::Else).unwrap();
    ir_ok
        .push_stmt(QttStmt::Consume {
            binding: BindingId(1),
        })
        .unwrap();
    ir_ok.push_stmt(QttStmt::EndIf).unwrap();
    let report = check_qtt(&ir_ok).unwrap();
    assert_eq!(report.linear_bindings, 1);
    assert_eq!(report.ghost_bindings, 1);

    // 2. Rejected: linear dropped unused at function exit.
    let mut ir_drop = QttIr::new("linear_drop");
    ir_drop
        .add_param(QttParam {
            id: BindingId(0),
            name: "ticket",
            qty: Qty::One,
            byte_size: 8,
        })
        .unwrap();
    assert_eq!(
        check_qtt(&ir_drop),
        Err(QttError::LinearDropped {
            binding: BindingId(0),
        })
    );

    // 3. Rejected: linear duplicated along one path.
    let mut ir_dup = QttIr::new("linear_dup");
    ir_dup
        .add_param(QttParam {
            id: BindingId(0),
            name: "ticket",
            qty: Qty::One,
            byte_size: 8,
        })
        .unwrap();
    ir_dup
        .push_stmt(QttStmt::Consume {
            binding: BindingId(0),
        })
        .unwrap();
    ir_dup
        .push_stmt(QttStmt::Consume {
            binding: BindingId(0),
        })
        .unwrap();
    assert_eq!(
        check_qtt(&ir_dup),
        Err(QttError::LinearDuplicated {
            binding: BindingId(0),
        })
    );

    // 4. Rejected: asymmetric branch consumption (`then` consumes, `else` does not).
    let mut ir_mismatch = QttIr::new("linear_mismatch");
    ir_mismatch
        .add_param(QttParam {
            id: BindingId(0),
            name: "cond",
            qty: Qty::Many,
            byte_size: 1,
        })
        .unwrap();
    ir_mismatch
        .add_param(QttParam {
            id: BindingId(1),
            name: "ticket",
            qty: Qty::One,
            byte_size: 8,
        })
        .unwrap();
    ir_mismatch
        .push_stmt(QttStmt::If { cond: BindingId(0) })
        .unwrap();
    ir_mismatch
        .push_stmt(QttStmt::Consume {
            binding: BindingId(1),
        })
        .unwrap();
    ir_mismatch.push_stmt(QttStmt::Else).unwrap();
    ir_mismatch.push_stmt(QttStmt::EndIf).unwrap();
    assert_eq!(
        check_qtt(&ir_mismatch),
        Err(QttError::LinearBranchMismatch {
            binding: BindingId(1),
            arm_a_usage: Qty::One,
            arm_b_usage: Qty::Zero,
        })
    );

    // 5. Valid: `match` across two arms with `QttBinOp::Add`, distinct arm stores, linear agreement,
    //    and ghost erasure.
    let mut ir_match = QttIr::new("linear_match_arms");
    ir_match
        .add_param(QttParam {
            id: BindingId(0),
            name: "tag",
            qty: Qty::Many,
            byte_size: 8,
        })
        .unwrap();
    ir_match
        .add_param(QttParam {
            id: BindingId(1),
            name: "token",
            qty: Qty::One,
            byte_size: 8,
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Let {
            dst: BindingId(2),
            name: "one",
            qty: Qty::Many,
            byte_size: 8,
            rhs: QttRhs::ConstInt(1),
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Let {
            dst: BindingId(3),
            name: "tag_plus_one",
            qty: Qty::Many,
            byte_size: 8,
            rhs: QttRhs::BinaryOp {
                op: QttBinOp::Add,
                lhs: BindingId(0),
                rhs: BindingId(2),
            },
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Let {
            dst: BindingId(4),
            name: "arm1_val",
            qty: Qty::Many,
            byte_size: 8,
            rhs: QttRhs::ConstInt(111),
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Let {
            dst: BindingId(5),
            name: "arm2_val",
            qty: Qty::Many,
            byte_size: 8,
            rhs: QttRhs::ConstInt(222),
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Match {
            scrutinee: BindingId(3),
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::MatchArm { tag: 1 })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Store {
            addr: BindingId(1),
            value: BindingId(4),
        })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::MatchArm { tag: 2 })
        .unwrap();
    ir_match
        .push_stmt(QttStmt::Store {
            addr: BindingId(1),
            value: BindingId(5),
        })
        .unwrap();
    ir_match.push_stmt(QttStmt::EndMatch).unwrap();
    ir_match
        .push_stmt(QttStmt::Return {
            value: Some(BindingId(3)),
        })
        .unwrap();

    let erased_match = erase_ghost(&ir_match).unwrap();
    assert_eq!(erased_match.ghost_nodes_remaining, 0);

    let inputs_arm1 = [(BindingId(0), 0), (BindingId(1), 7)];
    let orig_1 = eval_qtt_runtime(&ir_match, &inputs_arm1).unwrap();
    let erased_1 = eval_erased_runtime(&erased_match, &inputs_arm1).unwrap();
    assert_eq!(orig_1, erased_1);
    assert_eq!(orig_1.return_value, Some(1));
    assert_eq!(orig_1.stores_slice(), &[(7, 111)]);

    let inputs_arm2 = [(BindingId(0), 1), (BindingId(1), 9)];
    let orig_2 = eval_qtt_runtime(&ir_match, &inputs_arm2).unwrap();
    let erased_2 = eval_erased_runtime(&erased_match, &inputs_arm2).unwrap();
    assert_eq!(orig_2, erased_2);
    assert_eq!(orig_2.return_value, Some(2));
    assert_eq!(orig_2.stores_slice(), &[(9, 222)]);
}

// ---------------------------------------------------------------------------
// 2. Automatic Refinement & Arithmetic Discharger Tests
// ---------------------------------------------------------------------------

#[test]
fn linear_identities_auto_normalize_and_discharge() {
    let n = LinExpr::var(VarId(0));
    let a = LinExpr::var(VarId(1));
    let b = LinExpr::var(VarId(2));
    let c = LinExpr::var(VarId(3));
    let zero = LinExpr::zero();

    // `n + 0 == 0 + n`
    let n_plus_0 = n.add_expr(&zero).unwrap();
    let zero_plus_n = zero.add_expr(&n).unwrap();
    assert_eq!(n_plus_0, zero_plus_n);
    assert_eq!(
        discharge_simple(&[], &RefPred::Eq(n_plus_0, zero_plus_n)).unwrap(),
        DischargeResult::Proved(ProofStep::LinearIdentity)
    );

    // `(a + b) + c == a + (b + c)`
    let lhs_assoc = a.add_expr(&b).unwrap().add_expr(&c).unwrap();
    let rhs_assoc = a.add_expr(&b.add_expr(&c).unwrap()).unwrap();
    assert_eq!(lhs_assoc, rhs_assoc);
    assert_eq!(
        discharge_simple(&[], &RefPred::Eq(lhs_assoc, rhs_assoc)).unwrap(),
        DischargeResult::Proved(ProofStep::LinearIdentity)
    );

    // `a + b == b + a`
    let ab = a.add_expr(&b).unwrap();
    let ba = b.add_expr(&a).unwrap();
    assert_eq!(ab, ba);
    assert_eq!(
        discharge_simple(&[], &RefPred::Eq(ab, ba)).unwrap(),
        DischargeResult::Proved(ProofStep::LinearIdentity)
    );

    // Extreme cancellation: `i128::MIN - i128::MIN == 0` never overflows.
    let min_expr = LinExpr::constant(i128::MIN);
    assert_eq!(min_expr.sub_expr(&min_expr).unwrap(), LinExpr::zero());
}

#[test]
fn transitive_slice_bounds_and_no_overflow_auto_discharge() {
    let i = LinExpr::var(VarId(0));
    let n = LinExpr::var(VarId(1));
    let len = LinExpr::var(VarId(2));

    // `i < n && n <= len => i < len`
    let res = discharge_simple(&[RefPred::Lt(i, n), RefPred::Le(n, len)], &RefPred::Lt(i, len))
        .unwrap();
    assert_eq!(res, DischargeResult::Proved(ProofStep::DifferenceLogic));

    // `0 <= start && start <= end && end <= len => start <= len`
    let start = LinExpr::var(VarId(3));
    let end = LinExpr::var(VarId(4));
    let slice_res = discharge_simple(
        &[
            RefPred::Ge(start, LinExpr::zero()),
            RefPred::Le(start, end),
            RefPred::Le(end, len),
        ],
        &RefPred::Le(start, len),
    )
    .unwrap();
    assert_eq!(slice_res, DischargeResult::Proved(ProofStep::DifferenceLogic));

    // No-overflow check: `a <= 1000 && b <= 1000 => a + b <= u32::MAX`
    let a = LinExpr::var(VarId(5));
    let b = LinExpr::var(VarId(6));
    let sum = a.add_expr(&b).unwrap();
    let u32_max = LinExpr::constant(i128::from(u32::MAX));
    let no_ovf = discharge_simple(
        &[
            RefPred::Le(a, LinExpr::constant(1_000)),
            RefPred::Le(b, LinExpr::constant(1_000)),
        ],
        &RefPred::Le(sum, u32_max),
    )
    .unwrap();
    assert_eq!(no_ovf, DischargeResult::Proved(ProofStep::IntervalArithmetic));
}

#[test]
fn power_of_two_alignment_and_modular_preservation_auto_discharge() {
    let n = LinExpr::var(VarId(0));
    let two_n = n.scale(2).unwrap();

    // `IsPow2(n) => IsPow2(2 * n)`
    let pow2_res = discharge_simple(&[RefPred::IsPow2(n)], &RefPred::IsPow2(two_n)).unwrap();
    assert_eq!(pow2_res, DischargeResult::Proved(ProofStep::Pow2Preservation));

    // `IsPow2(n) && n >= 64 => Aligned(n, 64)`
    let pow2_align = discharge_simple(
        &[RefPred::IsPow2(n), RefPred::Ge(n, LinExpr::constant(64))],
        &RefPred::Aligned { expr: n, align: 64 },
    )
    .unwrap();
    assert_eq!(
        pow2_align,
        DischargeResult::Proved(ProofStep::AlignmentPreservation)
    );

    // `Aligned(a, 64) && Aligned(b, 64) => Aligned(a + b, 16)`
    let a = LinExpr::var(VarId(1));
    let b = LinExpr::var(VarId(2));
    let ab = a.add_expr(&b).unwrap();
    let align_sum = discharge_simple(
        &[
            RefPred::Aligned { expr: a, align: 64 },
            RefPred::Aligned { expr: b, align: 64 },
        ],
        &RefPred::Aligned { expr: ab, align: 16 },
    )
    .unwrap();
    assert_eq!(
        align_sum,
        DischargeResult::Proved(ProofStep::AlignmentPreservation)
    );

    // GCD modular scaling: `Aligned(a, 8) => Aligned(8 * a, 64)`
    let eight_a = a.scale(8).unwrap();
    let scaled_align = discharge_simple(
        &[RefPred::Aligned { expr: a, align: 8 }],
        &RefPred::Aligned {
            expr: eight_a,
            align: 64,
        },
    )
    .unwrap();
    assert_eq!(
        scaled_align,
        DischargeResult::Proved(ProofStep::AlignmentPreservation)
    );

    // Direct congruence transfer across unbounded equality: `a == b + 1 && b ≡ 3 (mod 8) => a ≡ 4 (mod 8)`
    let b_plus_1 = b.add_const(1).unwrap();
    let transferred_mod = discharge_simple(
        &[
            RefPred::Eq(a, b_plus_1),
            RefPred::ModEq {
                expr: b,
                modulus: 8,
                remainder: 3,
            },
        ],
        &RefPred::ModEq {
            expr: a,
            modulus: 8,
            remainder: 4,
        },
    )
    .unwrap();
    assert_eq!(
        transferred_mod,
        DischargeResult::Proved(ProofStep::ModularArithmetic)
    );

    // `ModEq(a, 8, 3) && ModEq(b, 8, 5) => ModEq(a + b, 8, 0)`
    let mod_sum = discharge_simple(
        &[
            RefPred::ModEq {
                expr: a,
                modulus: 8,
                remainder: 3,
            },
            RefPred::ModEq {
                expr: b,
                modulus: 8,
                remainder: 5,
            },
        ],
        &RefPred::ModEq {
            expr: ab,
            modulus: 8,
            remainder: 0,
        },
    )
    .unwrap();
    assert_eq!(mod_sum, DischargeResult::Proved(ProofStep::ModularArithmetic));
}

#[test]
fn refutation_produces_verified_counterexample() {
    let mut arena = PredArena::new();
    let i = LinExpr::var(VarId(0));
    let n = LinExpr::var(VarId(1));
    let len = LinExpr::var(VarId(2));

    // `i <= n && n <= len` does NOT imply `i < len` (counterexample: `i == n == len`).
    let a1 = arena.le(i, n).unwrap();
    let a2 = arena.le(n, len).unwrap();
    let goal = arena.lt(i, len).unwrap();
    let names = VarNames::new();

    let res = discharge(&arena, &[a1, a2], goal, &names).unwrap();
    match res {
        DischargeResult::Refuted(cex) => {
            assert!(verify_counterexample(&arena, &[a1, a2], goal, &cex));
            assert_eq!(cex.get_or_zero(VarId(0)), cex.get_or_zero(VarId(2)));
        }
        other @ (DischargeResult::Proved(_) | DischargeResult::NeedsLeanObligation(_)) => {
            panic!("expected Refuted counterexample, got {other:?}")
        }
    }

    // Misaligned offset: `Aligned(p, 8) && p >= 1 => Aligned(p + 1, 8)` must be refuted with p % 8 == 0!
    let mut arena2 = PredArena::new();
    let p = LinExpr::var(VarId(0));
    let p_plus_1 = p.add_const(1).unwrap();
    let h1 = arena2.aligned(p, 8).unwrap();
    let h2 = arena2.ge(p, LinExpr::constant(1)).unwrap();
    let bad_goal = arena2.aligned(p_plus_1, 8).unwrap();
    let res2 = discharge(&arena2, &[h1, h2], bad_goal, &names).unwrap();
    match res2 {
        DischargeResult::Refuted(cex) => {
            assert!(verify_counterexample(&arena2, &[h1, h2], bad_goal, &cex));
            assert_eq!(cex.get_or_zero(VarId(0)).rem_euclid(8), 0);
            assert!(cex.get_or_zero(VarId(0)) >= 1);
        }
        other @ (DischargeResult::Proved(_) | DischargeResult::NeedsLeanObligation(_)) => {
            panic!("expected Refuted misalignment counterexample, got {other:?}")
        }
    }
}

#[test]
fn nonlinear_goal_delegates_to_blaze_semantics_lean_obligation() {
    let mut arena = PredArena::new();
    let mut names = VarNames::new();
    names.insert(VarId(0), "a");
    names.insert(VarId(1), "b");
    names.insert(VarId(2), "area");

    let a = LinExpr::var(VarId(0));
    let b = LinExpr::var(VarId(1));
    let area = LinExpr::var(VarId(2));

    let h_a = arena.ge(a, LinExpr::zero()).unwrap();
    let h_b = arena.ge(b, LinExpr::zero()).unwrap();
    let goal = arena.mul_eq(a, b, area).unwrap();

    let res = discharge(&arena, &[h_a, h_b], goal, &names).unwrap();
    match res {
        DischargeResult::NeedsLeanObligation(lean_goal) => {
            assert_eq!(lean_goal.reason, LeanReason::NonlinearArithmetic);
            assert_eq!(lean_goal.assumption_count, 2);
            let rendered = lean_goal.render_blaze_semantics(&arena, &[h_a, h_b], &names);
            assert!(!rendered.is_truncated());
            let text = rendered.as_str();
            assert!(text.contains("import BlazeSemantics"));
            assert!(text.contains("namespace BlazeSemantics.QttObligations"));
            assert!(text.contains("def blaze_qtt_obligation_"));
            assert!(text.contains("forall (__v0_a __v1_b __v2_area : Int)"));
            assert!(text.contains("(__v0_a) * (__v1_b) = __v2_area"));
            assert!(text.contains("end BlazeSemantics.QttObligations"));
        }
        other @ (DischargeResult::Proved(_) | DischargeResult::Refuted(_)) => {
            panic!("expected NeedsLeanObligation, got {other:?}")
        }
    }

    // Verify PredArena structurally rejects cyclic/dangling PredIds and zero divisors.
    let mut strict_arena = PredArena::new();
    assert_eq!(
        strict_arena.alloc(&RefPred::And(PredId(0), PredId(0))),
        Err(RefineError::InvalidPredId)
    );
    assert_eq!(
        strict_arena.alloc(&RefPred::Aligned { expr: a, align: 0 }),
        Err(RefineError::InvalidModulus)
    );
    assert_eq!(
        strict_arena.alloc(&RefPred::ModEq {
            expr: a,
            modulus: 0,
            remainder: 0,
        }),
        Err(RefineError::InvalidModulus)
    );

    // Verify capture-avoidance when user variable is named `k` alongside `IsPow2` + `Aligned`.
    let mut k_names = VarNames::new();
    k_names.insert(VarId(0), "k");
    k_names.insert(VarId(1), "b");
    let h_pow2 = strict_arena.is_pow2(a).unwrap();
    let h_align = strict_arena.aligned(b, 8).unwrap();
    let g_mul = strict_arena.mul_le(a, b, LinExpr::constant(1024)).unwrap();
    let res_k = discharge(&strict_arena, &[h_pow2, h_align], g_mul, &k_names).unwrap();
    match res_k {
        DischargeResult::NeedsLeanObligation(lean_goal) => {
            let rendered = lean_goal.render_blaze_semantics(&strict_arena, &[h_pow2, h_align], &k_names);
            let text = rendered.as_str();
            assert!(text.contains("forall (__v0_k __v1_b : Int)"));
            assert!(text.contains("∃ (__pow2_k : Nat), __v0_k = Int.ofNat (2 ^ __pow2_k)"));
            assert!(text.contains("(__v1_b) % 8 = 0"));
        }
        other @ (DischargeResult::Proved(_) | DischargeResult::Refuted(_)) => {
            panic!("expected NeedsLeanObligation for nonlinear pow2/align goal, got {other:?}")
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Opt-In Well-Founded Termination Checker Tests
// ---------------------------------------------------------------------------

#[test]
fn ackermann_lexicographic_pair_terminates() {
    // ack(m, n) decreases (m, n):
    //   - ack(m, n - 1):       [Leq, StrictLt]     (guarded)
    //   - ack(m - 1, 1):       [StrictLt, Unknown] (guarded)
    //   - ack(m - 1, ack(...)):[StrictLt, Unknown] (guarded)
    let mut graph = TermGraph::new();
    let ack = FuncId(1);
    graph
        .add_func(FuncTermDecl {
            id: ack,
            name: "ackermann",
            mode: FnMode::PureTotal,
            decreases: MeasureSpec::pair(MeasureDomain::Nat, MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    graph
        .add_call(
            CallEdgeSpec::with_measures(
                ack,
                ack,
                &[(MeasureRel::Leq, true), (MeasureRel::StrictLt, true)],
            )
            .unwrap(),
        )
        .unwrap();
    graph
        .add_call(
            CallEdgeSpec::with_measures(
                ack,
                ack,
                &[(MeasureRel::StrictLt, true), (MeasureRel::Unknown, false)],
            )
            .unwrap(),
        )
        .unwrap();

    let report = check_termination(&graph).unwrap();
    assert_eq!(report.total_fns_checked, 1);
    assert_eq!(report.cyclic_total_fns_proved, 1);
    assert_eq!(report.recursive_edges_verified, 2);
}

#[test]
fn mutual_recursion_and_structural_subterm_termination() {
    // Well-founded mutual recursion: `even(n) -> odd(n - 1)` [StrictLt], `odd(n) -> even(n)` [Leq].
    let mut graph = TermGraph::new();
    let even = FuncId(10);
    let odd = FuncId(11);
    let ast_eval = FuncId(12);

    graph
        .add_func(FuncTermDecl {
            id: even,
            name: "is_even",
            mode: FnMode::Proof,
            decreases: MeasureSpec::single(MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    graph
        .add_func(FuncTermDecl {
            id: odd,
            name: "is_odd",
            mode: FnMode::Proof,
            decreases: MeasureSpec::single(MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    graph
        .add_func(FuncTermDecl {
            id: ast_eval,
            name: "eval_ast",
            mode: FnMode::Ghost,
            decreases: MeasureSpec::single(MeasureDomain::StructuralSubterm),
            has_unbounded_loop: false,
        })
        .unwrap();

    graph
        .add_call(CallEdgeSpec::with_measures(even, odd, &[(MeasureRel::StrictLt, true)]).unwrap())
        .unwrap();
    graph
        .add_call(CallEdgeSpec::with_measures(odd, even, &[(MeasureRel::Leq, true)]).unwrap())
        .unwrap();
    graph
        .add_call(
            CallEdgeSpec::with_measures(ast_eval, ast_eval, &[(MeasureRel::StrictLt, false)])
                .unwrap(),
        )
        .unwrap();

    let report = check_termination(&graph).unwrap();
    assert_eq!(report.total_fns_checked, 3);
    assert_eq!(report.cyclic_total_fns_proved, 3);
    assert_eq!(report.skipped_runtime_fns, 0);
}

#[test]
fn non_decreasing_proof_recursion_rejected_while_runtime_loop_allowed() {
    // 1. Non-decreasing `Proof` cycle rejected with `NonDecreasingCycle`.
    let mut bad_proof = TermGraph::new();
    let bogus = FuncId(20);
    bad_proof
        .add_func(FuncTermDecl {
            id: bogus,
            name: "bad_proof",
            mode: FnMode::Proof,
            decreases: MeasureSpec::single(MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    bad_proof
        .add_call(CallEdgeSpec::with_measures(bogus, bogus, &[(MeasureRel::Leq, true)]).unwrap())
        .unwrap();
    assert_eq!(
        check_termination(&bad_proof),
        Err(TerminationError::NonDecreasingCycle { func_id: bogus })
    );

    // 2. Unguarded signed `Nat` decrease rejected.
    let mut unguarded = TermGraph::new();
    let bad_nat = FuncId(21);
    unguarded
        .add_func(FuncTermDecl {
            id: bad_nat,
            name: "signed_countdown",
            mode: FnMode::Proof,
            decreases: MeasureSpec::single(MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    unguarded
        .add_call(
            CallEdgeSpec::with_measures(bad_nat, bad_nat, &[(MeasureRel::StrictLt, false)])
                .unwrap(),
        )
        .unwrap();
    assert_eq!(
        check_termination(&unguarded),
        Err(TerminationError::UnguardedNatMeasure {
            caller: bad_nat,
            callee: bad_nat,
            component: 0,
        })
    );

    // 3. Unbounded `loop {}` in `Ghost`/`Proof` rejected.
    let mut bad_loop = TermGraph::new();
    let ghost_loop = FuncId(22);
    bad_loop
        .add_func(FuncTermDecl {
            id: ghost_loop,
            name: "ghost_spin",
            mode: FnMode::Ghost,
            decreases: MeasureSpec::none(),
            has_unbounded_loop: true,
        })
        .unwrap();
    assert_eq!(
        check_termination(&bad_loop),
        Err(TerminationError::UnboundedLoopInTotalFn {
            func_id: ghost_loop,
        })
    );

    // 4. `FnMode::Runtime` actor `loop {}` + non-decreasing recursion is EXPLICITLY ALLOWED!
    let mut runtime_graph = TermGraph::new();
    let actor = FuncId(30);
    runtime_graph
        .add_func(FuncTermDecl {
            id: actor,
            name: "tcp_actor_event_loop",
            mode: FnMode::Runtime,
            decreases: MeasureSpec::none(),
            has_unbounded_loop: true,
        })
        .unwrap();
    runtime_graph
        .add_call(CallEdgeSpec::plain(actor, actor))
        .unwrap();

    let report = check_termination(&runtime_graph).unwrap();
    assert_eq!(report.skipped_runtime_fns, 1);
    assert_eq!(report.total_fns_checked, 0);

    // 5. `Proof` calling `Runtime` is rejected for logical soundness.
    let mut mixed = TermGraph::new();
    let proof_fn = FuncId(31);
    mixed
        .add_func(FuncTermDecl {
            id: proof_fn,
            name: "proof_caller",
            mode: FnMode::Proof,
            decreases: MeasureSpec::none(),
            has_unbounded_loop: false,
        })
        .unwrap();
    mixed
        .add_func(FuncTermDecl {
            id: actor,
            name: "driver_loop",
            mode: FnMode::Runtime,
            decreases: MeasureSpec::none(),
            has_unbounded_loop: true,
        })
        .unwrap();
    mixed
        .add_call(CallEdgeSpec::plain(proof_fn, actor))
        .unwrap();
    assert_eq!(
        check_termination(&mixed),
        Err(TerminationError::TotalCallsNonTotal {
            caller: proof_fn,
            callee: actor,
        })
    );
}

#[test]
fn refinement_solver_bridges_into_termination_measure_derivation() {
    let mut arena = PredArena::new();
    let m = LinExpr::var(VarId(0));
    let m_minus_1 = m.add_const(-1).unwrap();
    let h_pos = arena.ge(m, LinExpr::constant(1)).unwrap();

    // Under `m >= 1`, `m - 1 < m` AND both `m >= 0` and `m - 1 >= 0` are automatically proved!
    let (rel, guarded) = derive_nat_measure_rel(&mut arena, &[h_pos], &m, &m_minus_1);
    assert_eq!(rel, MeasureRel::StrictLt);
    assert!(guarded);

    let mut graph = TermGraph::new();
    let countdown = FuncId(40);
    graph
        .add_func(FuncTermDecl {
            id: countdown,
            name: "countdown_proof",
            mode: FnMode::Proof,
            decreases: MeasureSpec::single(MeasureDomain::Nat),
            has_unbounded_loop: false,
        })
        .unwrap();
    graph
        .add_call(CallEdgeSpec::with_measures(countdown, countdown, &[(rel, guarded)]).unwrap())
        .unwrap();

    let report = check_termination(&graph).unwrap();
    assert_eq!(report.cyclic_total_fns_proved, 1);
}

#[test]
fn unrestricted_bindings_scale_all_runtime_operands() {
    let token = BindingId(0);
    for rhs in [
        QttRhs::UseVar(token),
        QttRhs::call(7, &[(token, Qty::One)]).unwrap(),
    ] {
        let mut ir = QttIr::new("duplicate");
        ir.add_param(QttParam { id: token, name: "token", qty: Qty::One, byte_size: 8 }).unwrap();
        ir.push_stmt(QttStmt::Let {
            dst: BindingId(1),
            name: "copy",
            qty: Qty::Many,
            byte_size: 8,
            rhs,
        }).unwrap();
        assert_eq!(check_qtt(&ir), Err(QttError::LinearDuplicated { binding: token }));
    }
}

#[test]
fn unreachable_statements_require_valid_references_and_arity_but_no_usage() {
    let mut ir = QttIr::new("dead");
    let token = BindingId(0);
    let ghost = BindingId(1);
    ir.add_param(QttParam { id: token, name: "token", qty: Qty::One, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: ghost, name: "ghost", qty: Qty::Zero, byte_size: 8 }).unwrap();
    ir.push_stmt(QttStmt::Return { value: Some(token) }).unwrap();
    ir.push_stmt(QttStmt::Consume { binding: token }).unwrap();
    assert!(erase_ghost(&ir).is_ok());
    ir.push_stmt(QttStmt::Return { value: Some(ghost) }).unwrap();
    assert_eq!(
        check_qtt(&ir),
        Err(QttError::GhostLeakToRuntime { binding: ghost, site: LeakSite::RuntimeReturn })
    );

    let mut malformed = QttIr::new("dead_call");
    malformed.push_stmt(QttStmt::Return { value: None }).unwrap();
    malformed.push_stmt(QttStmt::Let {
        dst: token,
        name: "result",
        qty: Qty::Many,
        byte_size: 8,
        rhs: QttRhs::Call {
            callee_id: 7,
            args: [token; crate::MAX_QTT_CALL_ARGS],
            arg_qtys: [Qty::One; crate::MAX_QTT_CALL_ARGS],
            arg_count: u8::MAX,
        },
    }).unwrap();
    assert_eq!(check_qtt(&malformed), Err(QttError::CapacityExceeded));
    assert!(matches!(erase_ghost(&malformed), Err(QttError::CapacityExceeded)));
    assert_eq!(eval_qtt_runtime(&malformed, &[]), Err(QttError::CapacityExceeded));
}

#[test]
fn match_requires_distinct_arms_and_a_selected_tag() {
    let tag = BindingId(0);
    let token = BindingId(1);
    for first in [QttStmt::Consume { binding: token }, QttStmt::MatchArm { tag: 1 }] {
        let mut ir = QttIr::new("invalid_match");
        ir.add_param(QttParam { id: tag, name: "tag", qty: Qty::Many, byte_size: 8 }).unwrap();
        ir.add_param(QttParam { id: token, name: "token", qty: Qty::Many, byte_size: 8 }).unwrap();
        ir.push_stmt(QttStmt::Match { scrutinee: tag }).unwrap();
        ir.push_stmt(first).unwrap();
        ir.push_stmt(QttStmt::MatchArm { tag: 1 }).unwrap();
        ir.push_stmt(QttStmt::EndMatch).unwrap();
        assert_eq!(check_qtt(&ir), Err(QttError::MalformedControlFlow));
    }

    let mut ir = QttIr::new("missing_tag");
    ir.add_param(QttParam { id: tag, name: "tag", qty: Qty::Many, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: token, name: "token", qty: Qty::One, byte_size: 8 }).unwrap();
    ir.push_stmt(QttStmt::Match { scrutinee: tag }).unwrap();
    ir.push_stmt(QttStmt::MatchArm { tag: 1 }).unwrap();
    ir.push_stmt(QttStmt::Consume { binding: token }).unwrap();
    ir.push_stmt(QttStmt::EndMatch).unwrap();
    let erased = erase_ghost(&ir).unwrap();
    let inputs = [(tag, 2), (token, 0)];
    assert_eq!(eval_qtt_runtime(&ir, &inputs), Err(QttError::MalformedControlFlow));
    assert_eq!(eval_erased_runtime(&erased, &inputs), Err(QttError::MalformedControlFlow));
}

#[test]
fn lexicographic_suffix_matters_only_on_remaining_cycles() {
    let mut graph = TermGraph::new();
    let a = FuncId(1);
    let b = FuncId(2);
    for id in [a, b] {
        graph.add_func(FuncTermDecl {
            id,
            name: "mutual",
            mode: FnMode::Proof,
            decreases: MeasureSpec::pair(MeasureDomain::Nat, MeasureDomain::Nat),
            has_unbounded_loop: false,
        }).unwrap();
    }
    let weak = (MeasureRel::Leq, true);
    let unknown = (MeasureRel::Unknown, false);
    let strict = (MeasureRel::StrictLt, true);
    graph.add_call(CallEdgeSpec::with_measures(a, b, &[weak, unknown]).unwrap()).unwrap();
    graph.add_call(CallEdgeSpec::with_measures(b, a, &[strict, unknown]).unwrap()).unwrap();
    assert_eq!(check_termination(&graph).unwrap().recursive_edges_verified, 2);
    graph.add_call(CallEdgeSpec::with_measures(b, a, &[weak, weak]).unwrap()).unwrap();
    assert!(matches!(
        check_termination(&graph),
        Err(TerminationError::NonDecreasingCycle { .. })
    ));
}

#[test]
fn final_measure_and_highest_graph_bit_cannot_hide_a_weak_cycle() {
    let mut graph = TermGraph::new();
    let decreases = MeasureSpec::from_slice(&[MeasureDomain::Nat; crate::MAX_MEASURE_ARITY]).unwrap();
    for idx in 0..crate::MAX_TERM_FUNCS {
        graph.add_func(FuncTermDecl {
            id: FuncId(u16::try_from(idx).unwrap()),
            name: "total",
            mode: FnMode::Proof,
            decreases,
            has_unbounded_loop: false,
        }).unwrap();
    }
    let last = FuncId(u16::try_from(crate::MAX_TERM_FUNCS - 1).unwrap());
    let mut rels = [(MeasureRel::Leq, true); crate::MAX_MEASURE_ARITY];
    rels[crate::MAX_MEASURE_ARITY - 1] = (MeasureRel::StrictLt, true);
    graph.add_call(CallEdgeSpec::with_measures(last, last, &rels).unwrap()).unwrap();
    assert_eq!(check_termination(&graph).unwrap().cyclic_total_fns_proved, 1);
    rels[crate::MAX_MEASURE_ARITY - 1] = (MeasureRel::Leq, true);
    graph.add_call(CallEdgeSpec::with_measures(last, last, &rels).unwrap()).unwrap();
    assert_eq!(check_termination(&graph), Err(TerminationError::NonDecreasingCycle { func_id: last }));
}

#[test]
fn failed_predicate_allocation_invalidates_proofs_and_witnesses() -> Result<(), RefineError> {
    let mut arena = PredArena::new();
    let truth = arena.alloc(&RefPred::True)?;
    let falsehood = arena.alloc(&RefPred::False)?;
    for _ in 2..crate::MAX_PREDS {
        arena.alloc(&RefPred::True)?;
    }
    let names = VarNames::new();
    let witness = crate::Counterexample::empty();
    assert!(matches!(discharge(&arena, &[], truth, &names)?, DischargeResult::Proved(_)));
    assert!(verify_counterexample(&arena, &[], falsehood, &witness));
    assert_eq!(arena.and(truth, falsehood), Err(RefineError::ArenaFull));
    assert_eq!(discharge(&arena, &[], truth, &names), Err(RefineError::ArenaFull));
    assert!(!verify_counterexample(&arena, &[], falsehood, &witness));
    Ok(())
}

#[test]
fn measure_derivation_rejects_dangling_assumptions_and_exhausted_arena() {
    let mut arena = PredArena::new();
    let caller = LinExpr::constant(-1);
    let callee = LinExpr::constant(-2);
    assert_eq!(
        derive_nat_measure_rel(&mut arena, &[PredId(0)], &caller, &callee),
        (MeasureRel::Unknown, false)
    );
    for _index in 0..crate::MAX_PREDS {
        arena.alloc(&RefPred::True).unwrap();
    }
    assert_eq!(
        derive_nat_measure_rel(&mut arena, &[], &LinExpr::constant(1), &LinExpr::zero()),
        (MeasureRel::Unknown, false)
    );
}

#[test]
fn integral_bounds_round_down_and_large_intervals_remain_reachable() {
    let x = LinExpr::var(VarId(0));
    let y = LinExpr::var(VarId(1));
    let three_x = x.scale(3).unwrap();
    assert!(matches!(
        discharge_simple(
            &[RefPred::Le(three_x, LinExpr::constant(-2))],
            &RefPred::Le(x, LinExpr::constant(-1)),
        ),
        Ok(DischargeResult::Proved(_))
    ));
    let large = i128::MAX / 2;
    assert_eq!(
        discharge_simple(
            &[
                RefPred::Le(x, LinExpr::constant(large)),
                RefPred::Le(y, LinExpr::constant(1)),
            ],
            &RefPred::Le(x.add_expr(&y).unwrap(), LinExpr::constant(large + 1)),
        ),
        Ok(DischargeResult::Proved(ProofStep::IntervalArithmetic))
    );
}

#[test]
fn proved_disjunct_cannot_mask_overflow_in_power_of_two_scaling() {
    let mut arena = PredArena::new();
    let x = LinExpr::var(VarId(0));
    let y = LinExpr::var(VarId(1));
    let base = x.add_expr(&y.scale(i128::MAX).unwrap()).unwrap();
    let assumption = arena.is_pow2(base).unwrap();
    let known = arena.alloc(&RefPred::True).unwrap();
    // Matching the x coefficient requires doubling the base's maximal y coefficient.
    let candidate = arena.is_pow2(x.scale(2).unwrap().add_expr(&y).unwrap()).unwrap();
    let goal = arena.or(known, candidate).unwrap();
    let result = discharge(&arena, &[assumption], goal, &VarNames::new()).unwrap();
    let DischargeResult::NeedsLeanObligation(lean) = result else {
        panic!("expected overflow to invalidate the disjunction");
    };
    assert_eq!(lean.reason, LeanReason::SolverCapacityFallback);
}

#[test]
fn overflow_and_exhausted_fact_tables_cannot_discharge_a_query() {
    let x = LinExpr::var(VarId(0));
    let y = LinExpr::var(VarId(1));
    let identity = RefPred::Eq(x, x);
    let mut facts = [RefPred::True; crate::MAX_MOD_FACTS + 1];
    for (idx, fact) in facts.iter_mut().enumerate() {
        *fact = RefPred::ModEq {
            expr: x,
            modulus: i128::try_from(idx).unwrap() + 2,
            remainder: 0,
        };
    }
    let path = [
        RefPred::Le(x, LinExpr::constant(-i128::MAX)),
        RefPred::Le(y, x.add_const(-2).unwrap()),
    ];
    let product = [RefPred::MulEq {
        lhs: LinExpr::constant(i128::MAX),
        rhs: LinExpr::constant(2),
        target: LinExpr::constant(1),
    }];
    for assumptions in [&facts[..], &path[..], &product[..]] {
        assert!(matches!(
            discharge_simple(assumptions, &identity),
            Ok(DischargeResult::NeedsLeanObligation(_)) | Err(RefineError::ArithmeticOverflow)
        ));
    }
}

#[test]
fn lean_export_preserves_int_literals_and_rejects_mismatched_obligations() {
    let mut arena = PredArena::new();
    let mut names = VarNames::new();
    names.insert(VarId(0), "match");
    names.insert(VarId(1), "True");
    names.insert(VarId(2), "match");
    let x = LinExpr::var(VarId(0));
    let y = LinExpr::var(VarId(1));
    let z = LinExpr::var(VarId(2));
    let h = arena.ge(x, LinExpr::constant(-5)).unwrap();
    let goal = arena.mul_eq(x, y, z).unwrap();
    let DischargeResult::NeedsLeanObligation(lean) = discharge(&arena, &[h], goal, &names).unwrap()
    else {
        panic!("expected a nonlinear obligation");
    };
    let rendered = lean.render_blaze_semantics(&arena, &[h], &names);
    assert!(rendered.as_str().contains("forall (__v0_match __v1_True __v2 : Int)"));
    assert!(rendered.as_str().contains("(-5 : Int)"));
    let wrong = lean.render_blaze_semantics(&arena, &[goal], &names);
    assert!(wrong.is_truncated());
    assert!(wrong.as_str().is_empty());

    let mut dag = h;
    for _index in 0..30 {
        dag = arena.and(dag, dag).unwrap();
    }
    let DischargeResult::NeedsLeanObligation(large) = discharge(&arena, &[dag], goal, &names).unwrap()
    else {
        panic!("expected a bounded fallback for a shared assumption");
    };
    let truncated = large.render_blaze_semantics(&arena, &[dag], &names);
    assert!(truncated.is_truncated());
    assert!(truncated.as_str().is_empty());
}

#[test]
fn dead_branches_still_obey_the_depth_limit() {
    let mut ir = QttIr::new("deep");
    let cond = BindingId(0);
    ir.add_param(QttParam { id: cond, name: "cond", qty: Qty::Many, byte_size: 1 }).unwrap();
    ir.push_stmt(QttStmt::Return { value: None }).unwrap();
    for _level in 0..=crate::MAX_QTT_BRANCH_DEPTH {
        ir.push_stmt(QttStmt::If { cond }).unwrap();
    }
    for _level in 0..=crate::MAX_QTT_BRANCH_DEPTH {
        ir.push_stmt(QttStmt::EndIf).unwrap();
    }
    assert_eq!(check_qtt(&ir), Err(QttError::CapacityExceeded));
}

#[test]
fn extreme_linear_coefficients_cancel_but_never_wrap() {
    let min = LinExpr::term(i128::MIN, VarId(0));
    assert_eq!(min.sub_expr(&min), Ok(LinExpr::zero()));
    assert_eq!(min.neg_expr(), Err(RefineError::ArithmeticOverflow));
    assert_eq!(min.scale(2), Err(RefineError::ArithmeticOverflow));
    assert_eq!(min.scale(0), Ok(LinExpr::zero()));
    assert_eq!(min.add_expr(&min), Err(RefineError::ArithmeticOverflow));
}

#[test]
fn large_congruence_products_and_singleton_powers_are_exact() {
    let x = LinExpr::var(VarId(0));
    let modulus = i128::MAX;
    let residue = modulus - 1;
    let assumption = RefPred::ModEq { expr: x, modulus, remainder: residue };
    let square = RefPred::ModEq { expr: x.scale(residue).unwrap(), modulus, remainder: 1 };
    assert!(matches!(
        discharge_simple(&[assumption], &square),
        Ok(DischargeResult::Proved(ProofStep::ModularArithmetic))
    ));
    assert!(matches!(
        discharge_simple(&[RefPred::Eq(x, LinExpr::constant(8))], &RefPred::IsPow2(x)),
        Ok(DischargeResult::Proved(_))
    ));
}

#[test]
fn only_strict_cycles_prove_contradiction() {
    let x = LinExpr::var(VarId(0));
    let y = LinExpr::var(VarId(1));
    assert!(matches!(
        discharge_simple(&[RefPred::Le(x, y), RefPred::Lt(y, x)], &RefPred::False),
        Ok(DischargeResult::Proved(_))
    ));
    assert!(matches!(
        discharge_simple(&[RefPred::Le(x, y), RefPred::Le(y, x)], &RefPred::False),
        Ok(DischargeResult::Refuted(_))
    ));
}

#[test]
fn lean_export_never_leaves_variables_unbound() {
    let mut arena = PredArena::new();
    let names = VarNames::new();
    let mut assumptions = [PredId(0); crate::MAX_DIFF_VARS + 1];
    for (idx, id) in assumptions.iter_mut().enumerate() {
        let x = LinExpr::var(VarId(u16::try_from(idx).unwrap()));
        *id = arena.ge(x, LinExpr::zero()).unwrap();
    }
    let x = LinExpr::var(VarId(0));
    let goal = arena.mul_eq(x, x, x).unwrap();
    let result = discharge(&arena, &assumptions, goal, &names).unwrap();
    let DischargeResult::NeedsLeanObligation(lean) = result else {
        panic!("expected an obligation after exhausting the variable table");
    };
    let rendered = lean.render_blaze_semantics(&arena, &assumptions, &names);
    assert!(rendered.is_truncated());
    assert!(rendered.as_str().is_empty());
}

#[test]
fn overflow_in_atomic_goal_reduction_requires_an_external_proof() {
    let x = LinExpr::var(VarId(0));
    let min_x = LinExpr::term(i128::MIN, VarId(0));
    assert!(matches!(
        discharge_simple(
            &[RefPred::Eq(x, LinExpr::constant(1))],
            &RefPred::Ne(min_x, LinExpr::zero()),
        ),
        Ok(DischargeResult::NeedsLeanObligation(_))
    ));
    let wrapped = RefPred::MulEq {
        lhs: LinExpr::constant(i128::MAX),
        rhs: LinExpr::constant(2),
        target: LinExpr::constant(-2),
    };
    assert!(matches!(
        discharge_simple(&[], &wrapped),
        Ok(DischargeResult::NeedsLeanObligation(_))
    ));
}

#[test]
fn flattened_assumptions_must_fit_without_truncation() {
    let mut arena = PredArena::new();
    let names = VarNames::new();
    let x = LinExpr::var(VarId(0));
    let mut assumptions = [PredId(0); crate::MAX_ASSUMPTIONS];
    for (idx, id) in assumptions.iter_mut().enumerate() {
        *id = arena.le(x, LinExpr::constant(i128::try_from(idx).unwrap())).unwrap();
    }
    let extra = arena.ge(x, LinExpr::zero()).unwrap();
    assumptions[0] = arena.and(assumptions[0], extra).unwrap();
    let goal = arena.eq(x, x).unwrap();
    assert_eq!(discharge(&arena, &assumptions, goal, &names), Err(RefineError::ArenaFull));
}

#[test]
fn exhausted_disjunction_splits_cannot_prove_a_goal() {
    let mut arena = PredArena::new();
    let names = VarNames::new();
    let x = LinExpr::var(VarId(0));
    let mut assumptions = [PredId(0); 5];
    for (idx, id) in assumptions.iter_mut().enumerate() {
        let bound = LinExpr::constant(i128::try_from(idx).unwrap());
        let left = arena.lt(x, bound).unwrap();
        let right = arena.gt(x, bound).unwrap();
        *id = arena.or(left, right).unwrap();
    }
    let goal = arena.eq(x, x).unwrap();
    let result = discharge(&arena, &assumptions, goal, &names).unwrap();
    let DischargeResult::NeedsLeanObligation(lean) = result else {
        panic!("expected a case split limit");
    };
    assert_eq!(lean.reason, LeanReason::SolverCapacityFallback);
}

#[test]
fn shared_predicate_dag_is_bounded_for_proofs_and_counterexamples() {
    let mut arena = PredArena::new();
    let names = VarNames::new();
    let mut truth = arena.alloc(&RefPred::True).unwrap();
    for _level in 0..50 {
        truth = arena.and(truth, truth).unwrap();
    }
    let falsehood = arena.alloc(&RefPred::False).unwrap();
    assert!(matches!(
        discharge(&arena, &[], truth, &names),
        Ok(DischargeResult::NeedsLeanObligation(_))
    ));
    assert!(verify_counterexample(&arena, &[truth], falsehood, &crate::Counterexample::empty()));
}

#[test]
fn implication_can_prove_different_disjuncts_in_each_case() {
    let mut arena = PredArena::new();
    let x = LinExpr::var(VarId(0));
    let negative = arena.lt(x, LinExpr::zero()).unwrap();
    let positive = arena.gt(x, LinExpr::zero()).unwrap();
    let premise = arena.or(negative, positive).unwrap();
    let at_least_one = arena.ge(x, LinExpr::constant(1)).unwrap();
    let at_most_minus_one = arena.le(x, LinExpr::constant(-1)).unwrap();
    let conclusion = arena.or(at_least_one, at_most_minus_one).unwrap();
    let goal = arena.implies(premise, conclusion).unwrap();
    assert!(matches!(
        discharge(&arena, &[], goal, &VarNames::new()),
        Ok(DischargeResult::Proved(_))
    ));
}

#[test]
fn measure_derivation_reuses_the_last_arena_slot() {
    let mut arena = PredArena::new();
    let n = LinExpr::var(VarId(1));
    let positive = arena.gt(n, LinExpr::zero()).unwrap();
    for _index in 1..(crate::MAX_PREDS - 1) {
        arena.alloc(&RefPred::True).unwrap();
    }
    let smaller = n.add_const(-1).unwrap();
    for _index in 0..2 {
        assert_eq!(
            derive_nat_measure_rel(&mut arena, &[positive], &n, &smaller),
            (MeasureRel::StrictLt, true)
        );
        assert_eq!(
            derive_nat_measure_rel(&mut arena, &[positive], &n, &n),
            (MeasureRel::Leq, true)
        );
    }
    let last = arena.alloc(&RefPred::False).unwrap();
    assert_eq!(usize::from(last.0), crate::MAX_PREDS - 1);
    assert_eq!(arena.get(last), Some(&RefPred::False));
}

#[test]
fn implication_chain_flattens_consequents_without_assuming_the_premise() {
    let mut arena = PredArena::new();
    let x = LinExpr::var(VarId(1));
    let y = LinExpr::var(VarId(2));
    let p = arena.ne(x, y).unwrap();
    let q = arena.mul_eq(x, y, x).unwrap();
    let r = arena.le(x, y).unwrap();
    let qr = arena.and(q, r).unwrap();
    let rule = arena.implies(p, qr).unwrap();
    let truth = arena.alloc(&RefPred::True).unwrap();
    let seed = arena.implies(truth, p).unwrap();
    let names = VarNames::new();
    for goal in [p, q, r] {
        assert!(matches!(
            discharge(&arena, &[rule, seed], goal, &names),
            Ok(DischargeResult::Proved(_))
        ));
    }
    let cycle = arena.implies(q, p).unwrap();
    assert!(!matches!(
        discharge(&arena, &[rule, cycle], q, &names),
        Ok(DischargeResult::Proved(_))
    ));
}

#[test]
fn disequality_strengthens_bounds_and_excludes_forced_equality() {
    let mut arena = PredArena::new();
    let x = LinExpr::var(VarId(1));
    let y = LinExpr::var(VarId(2));
    let le = arena.le(x, y).unwrap();
    let ge = arena.ge(x, y).unwrap();
    let lt = arena.lt(x, y).unwrap();
    let ne = arena.ne(x, y).unwrap();
    let eq = arena.eq(x, y).unwrap();
    let not_eq = arena.not(eq).unwrap();
    let impossible = arena.alloc(&RefPred::False).unwrap();
    for premise in [ne, not_eq] {
        assert!(matches!(
            discharge(&arena, &[premise, le], lt, &VarNames::new()),
            Ok(DischargeResult::Proved(_))
        ));
        assert_eq!(
            discharge(&arena, &[le, premise, ge], impossible, &VarNames::new()),
            Ok(DischargeResult::Proved(ProofStep::ContradictoryAssumptions))
        );
    }
}

#[test]
fn branch_local_shadow_has_its_own_linear_obligation() {
    let mut ir = QttIr::new("shadow");
    let outer = BindingId(0);
    let inner = BindingId(1);
    let cond = BindingId(2);
    ir.add_param(QttParam { id: outer, name: "x", qty: Qty::One, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: cond, name: "cond", qty: Qty::Many, byte_size: 1 }).unwrap();
    ir.push_stmt(QttStmt::If { cond }).unwrap();
    ir.push_stmt(QttStmt::Let {
        dst: inner,
        name: "x",
        qty: Qty::One,
        byte_size: 8,
        rhs: QttRhs::ConstInt(7),
    }).unwrap();
    ir.push_stmt(QttStmt::EndIf).unwrap();
    ir.push_stmt(QttStmt::Consume { binding: outer }).unwrap();
    assert_eq!(check_qtt(&ir), Err(QttError::LinearDropped { binding: inner }));
}

#[test]
fn early_return_consumes_only_on_its_own_path() {
    let mut ir = QttIr::new("exit");
    let token = BindingId(0);
    let cond = BindingId(1);
    ir.add_param(QttParam { id: token, name: "token", qty: Qty::One, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: cond, name: "cond", qty: Qty::Many, byte_size: 1 }).unwrap();
    ir.push_stmt(QttStmt::If { cond }).unwrap();
    ir.push_stmt(QttStmt::Return { value: Some(token) }).unwrap();
    ir.push_stmt(QttStmt::EndIf).unwrap();
    ir.push_stmt(QttStmt::Consume { binding: token }).unwrap();
    let erased = erase_ghost(&ir).unwrap();
    for (flag, expected) in [(0, None), (1, Some(42))] {
        let inputs = [(token, 42), (cond, flag)];
        let original = eval_qtt_runtime(&ir, &inputs).unwrap();
        assert_eq!(original.return_value, expected);
        assert_eq!(eval_erased_runtime(&erased, &inputs).unwrap(), original);
    }
}

#[test]
fn interleaved_ghost_arguments_preserve_runtime_call_order() {
    let mut ir = QttIr::new("interleave");
    let a = BindingId(5);
    let proof = BindingId(2);
    let b = BindingId(3);
    let dst = BindingId(4);
    ir.add_param(QttParam { id: a, name: "a", qty: Qty::Many, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: proof, name: "p", qty: Qty::Zero, byte_size: 8 }).unwrap();
    ir.add_param(QttParam { id: b, name: "b", qty: Qty::Many, byte_size: 8 }).unwrap();
    let rhs = QttRhs::call(9, &[(b, Qty::Many), (proof, Qty::Zero), (a, Qty::Many)]).unwrap();
    ir.push_stmt(QttStmt::Let { dst, name: "out", qty: Qty::Many, byte_size: 8, rhs }).unwrap();
    ir.push_stmt(QttStmt::Return { value: Some(dst) }).unwrap();
    let erased = erase_ghost(&ir).unwrap();
    let crate::ErasedStmt::Let {
        rhs: crate::ErasedRhs::Call { callee_id, args, arg_count }, ..
    } = erased.runtime_stmts()[0] else {
        panic!("expected an erased call");
    };
    assert_eq!(callee_id, 9);
    assert_eq!(&args[..usize::from(arg_count)], &[b, a]);
    assert_eq!(
        eval_qtt_runtime(&ir, &[(a, 7), (proof, 13), (b, 11)]).unwrap(),
        eval_erased_runtime(&erased, &[(a, 7), (b, 11)]).unwrap()
    );
}

#[test]
fn unknown_prefix_blocks_a_guarded_suffix_decrease() {
    let mut graph = TermGraph::new();
    let id = FuncId(0);
    graph.add_func(FuncTermDecl {
        id,
        name: "unknown_prefix",
        mode: FnMode::PureTotal,
        decreases: MeasureSpec::pair(MeasureDomain::Nat, MeasureDomain::Nat),
        has_unbounded_loop: false,
    }).unwrap();
    let measures = [(MeasureRel::Unknown, false), (MeasureRel::StrictLt, true)];
    graph.add_call(CallEdgeSpec::with_measures(id, id, &measures).unwrap()).unwrap();
    assert_eq!(check_termination(&graph), Err(TerminationError::NonDecreasingCycle { func_id: id }));
}

#[test]
fn indirect_runtime_dependency_is_rejected_at_the_boundary() {
    let mut graph = TermGraph::new();
    let entry = FuncId(0);
    let helper = FuncId(1);
    let actor = FuncId(2);
    for (id, mode) in [(entry, FnMode::Ghost), (helper, FnMode::PureTotal), (actor, FnMode::Runtime)] {
        graph.add_func(FuncTermDecl {
            id,
            name: "chain",
            mode,
            decreases: MeasureSpec::none(),
            has_unbounded_loop: id == actor,
        }).unwrap();
    }
    graph.add_call(CallEdgeSpec::plain(entry, helper)).unwrap();
    graph.add_call(CallEdgeSpec::plain(helper, actor)).unwrap();
    assert_eq!(
        check_termination(&graph),
        Err(TerminationError::TotalCallsNonTotal { caller: helper, callee: actor })
    );
}

#[test]
fn flat_discharge_rejects_foreign_ids_aliasing_local_assumptions() {
    let mut foreign = PredArena::new();
    let id = foreign.alloc(&RefPred::False).unwrap();
    // Local slot zero would hold True, reversing the meaning of both queries.
    assert_eq!(
        discharge_simple(&[RefPred::True], &RefPred::And(id, id)),
        Err(RefineError::InvalidPredId)
    );
    assert_eq!(
        discharge_simple(&[RefPred::True, RefPred::Not(id)], &RefPred::False),
        Err(RefineError::InvalidPredId)
    );
}
