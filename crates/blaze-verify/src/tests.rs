//! Unit tests, `blaze-sim` soundness & completeness oracle tests (256+ randomized formulas),
//! and planted-bug controls for `blaze-verify`.
//!
//! Every test runs under [`blaze_own::testing::Counting`] inside [`blaze_own::with_brand`] and
//! asserts zero leaked allocations (`counting.assert_empty()`).

#![blaze::sans_io]

use blaze_own::planted::NoPlant;
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{
    Alloc, BrandedAlloc, Erased, LinearGuard, String as OwnString, UnmanagedVec, with_brand,
};
use blaze_sim::{Broke, Config, Tape, broke, check};

use crate::ir::{
    CmpOp, ExprId, FuncArity, IntSort, Model, ModelBinding, ModelKey, PredId, VarId, VerifyIr,
    VerifyLimits,
};
use crate::plant::VerifyPlant;
use crate::smtlib2::{SmtEmitError, SmtLogic, emit_smtlib2};
use crate::solver::{UnknownReason, Verdict, prove_pred, prove_pred_planted, verify_contract, verify_contract_planted};
use crate::vc::VcKind;

/// Runs `f` with a leak-checked [`Counting`] allocator wrapped in [`Erased`] + [`BrandedAlloc`],
/// asserting zero leaked blocks on exit.
fn run_leak_checked<R>(f: impl for<'id, 'a> FnOnce(&BrandedAlloc<'id, Alloc<'a>>) -> R) -> R {
    let erased = Erased::new(Counting::new(TestHeap));
    let out = with_brand(|brand| {
        let alloc = BrandedAlloc::new(Alloc::of(&erased), brand);
        f(&alloc)
    });
    erased.inner().assert_empty();
    out
}

/// Checks that an SMT-LIB2 string has strictly balanced parentheses and non-empty body.
fn assert_balanced_sexpr(text: &str) {
    let mut depth: i32 = 0;
    let mut in_comment = false;
    let mut saw_paren = false;
    for b in text.bytes() {
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
            continue;
        }
        match b {
            b';' => in_comment = true,
            b'(' => {
                depth += 1;
                saw_paren = true;
            }
            b')' => {
                depth -= 1;
                assert!(depth >= 0, "unmatched ')' in SMT-LIB2:\n{text}");
            }
            _ => {}
        }
    }
    assert!(saw_paren, "SMT-LIB2 output contained no s-expressions:\n{text}");
    assert_eq!(depth, 0, "unclosed '(' in SMT-LIB2 (depth={depth}):\n{text}");
}

#[test]
fn bounds_check_proved_for_all_lengths() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let xs = ir.add_var("xs", IntSort::Int, alloc).unwrap();
        let i = ir.add_var("i", IntSort::Nat, alloc).unwrap();

        let i_e = ir.var(i, alloc).unwrap();
        let len_xs = ir.len(xs, alloc).unwrap();
        let req = ir.lt(i_e, len_xs, alloc).unwrap();
        let ens = ir.pred_true(alloc).unwrap();
        let chk = ir.index_check(i_e, len_xs, 1, alloc).unwrap();
        let contract = ir.make_contract("get_unchecked", req, ens, chk, alloc).unwrap();

        let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
        let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));
        let proof = v_guard.proof().expect("requires(i < xs.len()) must prove bounds safety");
        assert!(proof.vc_count() >= 2);
        assert!(proof.steps_used() > 0);
        let witness = proof.assume_witness();
        assert_eq!(witness.digest(), proof.digest());
    });
}

#[test]
fn unbounded_inductive_while_loop_proved() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let xs = ir.add_var("xs", IntSort::Int, alloc).unwrap();
        let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
        let i = ir.add_var("i", IntSort::I64, alloc).unwrap();

        let zero = ir.const_int(0, alloc).unwrap();
        let one = ir.const_int(1, alloc).unwrap();
        let i_e = ir.var(i, alloc).unwrap();
        let n_e = ir.var(n, alloc).unwrap();
        let len_xs = ir.len(xs, alloc).unwrap();

        // requires: n == len(xs)
        let req = ir.eq(n_e, len_xs, alloc).unwrap();
        // ensures: i == n
        let ens = ir.eq(i_e, n_e, alloc).unwrap();

        // invariant: 0 <= i && i <= n
        let inv_lo = ir.le(zero, i_e, alloc).unwrap();
        let inv_hi = ir.le(i_e, n_e, alloc).unwrap();
        let inv = ir.and(inv_lo, inv_hi, alloc).unwrap();

        // cond: i < n
        let cond = ir.lt(i_e, n_e, alloc).unwrap();

        // body: { index_check(i, len(xs)); i = i + 1; }
        let idx_chk = ir.index_check(i_e, len_xs, 10, alloc).unwrap();
        let i_plus_1 = ir.add(i_e, one, alloc).unwrap();
        let inc_i = ir.assign(i, i_plus_1, alloc).unwrap();
        let loop_body = ir.seq(&[idx_chk, inc_i], alloc).unwrap();

        let init_i = ir.assign(i, zero, alloc).unwrap();
        let while_s = ir.while_loop(inv, cond, loop_body, alloc).unwrap();
        let body = ir.seq(&[init_i, while_s], alloc).unwrap();

        let contract = ir.make_contract("sum_loop", req, ens, body, alloc).unwrap();
        let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
        let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));

        let proof = v_guard
            .proof()
            .expect("inductive loop must be proved for ALL unbounded n");
        // Base case + inductive step + index check + postcondition = 4 VCs.
        assert_eq!(proof.vc_count(), 4);
    });
}

#[test]
fn countdown_and_two_pointer_inductive_loops_proved() {
    run_leak_checked(|alloc| {
        // Countdown loop: `i = n; while i > 0 inv(0 <= i <= n) { i = i - 1; check(i, n); } ensures(i == 0)`
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let one = ir.const_int(1, alloc).unwrap();
            let n_e = ir.var(n, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();

            let req = ir.pred_true(alloc).unwrap();
            let ens = ir.eq(i_e, zero, alloc).unwrap();
            let inv_lo = ir.le(zero, i_e, alloc).unwrap();
            let inv_hi = ir.le(i_e, n_e, alloc).unwrap();
            let inv = ir.and(inv_lo, inv_hi, alloc).unwrap();
            let cond = ir.gt(i_e, zero, alloc).unwrap();

            let i_minus_1 = ir.sub(i_e, one, alloc).unwrap();
            let dec = ir.assign(i, i_minus_1, alloc).unwrap();
            let chk = ir.index_check(i_e, n_e, 1, alloc).unwrap();
            let lbody = ir.seq(&[dec, chk], alloc).unwrap();

            let init = ir.assign(i, n_e, alloc).unwrap();
            let wh = ir.while_loop(inv, cond, lbody, alloc).unwrap();
            let body = ir.seq(&[init, wh], alloc).unwrap();

            let contract = ir.make_contract("countdown", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));
            assert!(v_guard.is_proved(), "countdown loop must verify: {:?}", &*v_guard);
        }

        // Two-pointer reverse loop proving both bounds AND disjointness `lo != hi - 1`!
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
            let lo = ir.add_var("lo", IntSort::I64, alloc).unwrap();
            let hi = ir.add_var("hi", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let one = ir.const_int(1, alloc).unwrap();
            let n_e = ir.var(n, alloc).unwrap();
            let lo_e = ir.var(lo, alloc).unwrap();
            let hi_e = ir.var(hi, alloc).unwrap();

            let req = ir.pred_true(alloc).unwrap();
            let ens = ir.pred_true(alloc).unwrap();

            // inv: 0 <= lo && lo <= hi && hi <= n
            let p1 = ir.le(zero, lo_e, alloc).unwrap();
            let p2 = ir.le(lo_e, hi_e, alloc).unwrap();
            let p3 = ir.le(hi_e, n_e, alloc).unwrap();
            let p12 = ir.and(p1, p2, alloc).unwrap();
            let inv = ir.and(p12, p3, alloc).unwrap();

            // cond: lo + 1 < hi  (strictly guarantees lo < hi - 1, so disjoint!)
            let lo_plus_1 = ir.add(lo_e, one, alloc).unwrap();
            let cond = ir.lt(lo_plus_1, hi_e, alloc).unwrap();

            let hi_minus_1 = ir.sub(hi_e, one, alloc).unwrap();
            let chk_lo = ir.index_check(lo_e, n_e, 1, alloc).unwrap();
            let chk_hi = ir.index_check(hi_minus_1, n_e, 2, alloc).unwrap();
            let chk_disj = ir.disjoint_check(lo_e, hi_minus_1, 3, alloc).unwrap();
            let step_lo = ir.assign(lo, lo_plus_1, alloc).unwrap();
            let step_hi = ir.assign(hi, hi_minus_1, alloc).unwrap();
            let lbody = ir.seq(&[chk_lo, chk_hi, chk_disj, step_lo, step_hi], alloc).unwrap();

            let init_lo = ir.assign(lo, zero, alloc).unwrap();
            let init_hi = ir.assign(hi, n_e, alloc).unwrap();
            let wh = ir.while_loop(inv, cond, lbody, alloc).unwrap();
            let body = ir.seq(&[init_lo, init_hi, wh], alloc).unwrap();

            let contract = ir.make_contract("reverse_in_place", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));
            assert!(v_guard.is_proved(), "two-pointer reverse loop must verify: {:?}", &*v_guard);
        }
    });
}

#[test]
fn buggy_loop_off_by_one_and_missing_invariant_produce_counterexamples() {
    run_leak_checked(|alloc| {
        // Bug 1: off-by-one `while i <= n` -> `index_check(i, n)` fails with concrete `i == n`.
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let one = ir.const_int(1, alloc).unwrap();
            let n_e = ir.var(n, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();

            let req = ir.pred_true(alloc).unwrap();
            let ens = ir.pred_true(alloc).unwrap();
            let inv_lo = ir.le(zero, i_e, alloc).unwrap();
            let inv_hi = ir.le(i_e, n_e, alloc).unwrap();
            let inv = ir.and(inv_lo, inv_hi, alloc).unwrap();
            let buggy_cond = ir.le(i_e, n_e, alloc).unwrap();

            let chk = ir.index_check(i_e, n_e, 42, alloc).unwrap();
            let i_plus_1 = ir.add(i_e, one, alloc).unwrap();
            let inc = ir.assign(i, i_plus_1, alloc).unwrap();
            let lbody = ir.seq(&[chk, inc], alloc).unwrap();
            let init = ir.assign(i, zero, alloc).unwrap();
            let wh = ir.while_loop(inv, buggy_cond, lbody, alloc).unwrap();
            let body = ir.seq(&[init, wh], alloc).unwrap();

            let contract = ir.make_contract("buggy_off_by_one", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));

            match &*v_guard {
                Verdict::Counterexample { failing_vc, model, .. } => {
                    let vc = failing_vc.expect("contract counterexample names failing VC");
                    assert!(
                        matches!(
                            vc.kind,
                            VcKind::IndexBounds { label: 42 } | VcKind::LoopInductiveStep { .. }
                        ),
                        "unexpected failing VC kind: {:?}",
                        vc.kind
                    );
                    assert_eq!(ir.eval_pred(vc.pred, model), Some(false));
                }
                other => panic!("expected Counterexample for off-by-one loop, got {other:?}"),
            }
        }

        // Bug 2: missing `0 <= i` in invariant -> fails with concrete negative `i_iter < 0`.
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let one = ir.const_int(1, alloc).unwrap();
            let n_e = ir.var(n, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();

            let req = ir.pred_true(alloc).unwrap();
            let ens = ir.eq(i_e, n_e, alloc).unwrap();
            // Missing `0 <= i`!
            let weak_inv = ir.le(i_e, n_e, alloc).unwrap();
            let cond = ir.lt(i_e, n_e, alloc).unwrap();

            let chk = ir.index_check(i_e, n_e, 77, alloc).unwrap();
            let i_plus_1 = ir.add(i_e, one, alloc).unwrap();
            let inc = ir.assign(i, i_plus_1, alloc).unwrap();
            let lbody = ir.seq(&[chk, inc], alloc).unwrap();
            let init = ir.assign(i, zero, alloc).unwrap();
            let wh = ir.while_loop(weak_inv, cond, lbody, alloc).unwrap();
            let body = ir.seq(&[init, wh], alloc).unwrap();

            let contract = ir.make_contract("missing_lower_inv", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));

            match &*v_guard {
                Verdict::Counterexample { failing_vc, model, .. } => {
                    let vc = failing_vc.expect("must name failing VC");
                    assert_eq!(vc.kind, VcKind::IndexBounds { label: 77 });
                    assert_eq!(ir.eval_pred(vc.pred, model), Some(false));
                }
                other => panic!("expected Counterexample for missing 0 <= i, got {other:?}"),
            }
        }

        // Bug 3: broken base case `i = -1` -> fails on `LoopBaseCase`.
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let neg_one = ir.const_int(-1, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let one = ir.const_int(1, alloc).unwrap();
            let n_e = ir.var(n, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();

            let req = ir.pred_true(alloc).unwrap();
            let ens = ir.pred_true(alloc).unwrap();
            let inv_lo = ir.le(zero, i_e, alloc).unwrap();
            let inv_hi = ir.le(i_e, n_e, alloc).unwrap();
            let inv = ir.and(inv_lo, inv_hi, alloc).unwrap();
            let cond = ir.lt(i_e, n_e, alloc).unwrap();
            let i_plus_1 = ir.add(i_e, one, alloc).unwrap();
            let inc = ir.assign(i, i_plus_1, alloc).unwrap();
            let init = ir.assign(i, neg_one, alloc).unwrap();
            let wh = ir.while_loop(inv, cond, inc, alloc).unwrap();
            let body = ir.seq(&[init, wh], alloc).unwrap();

            let contract = ir.make_contract("broken_base_case", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));

            match &*v_guard {
                Verdict::Counterexample { failing_vc, .. } => {
                    let vc = failing_vc.expect("must name LoopBaseCase");
                    assert!(matches!(vc.kind, VcKind::LoopBaseCase { .. }));
                }
                other => panic!("expected LoopBaseCase counterexample, got {other:?}"),
            }
        }
    });
}

#[test]
fn disjoint_swap_proved_and_overlapping_swap_refuted() {
    run_leak_checked(|alloc| {
        // Sound swap: `requires(0 <= i && i < j && j < len(xs))` -> disjoint + both in bounds.
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let xs = ir.add_var("xs", IntSort::Int, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let j = ir.add_var("j", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();
            let j_e = ir.var(j, alloc).unwrap();
            let len_xs = ir.len(xs, alloc).unwrap();

            let p1 = ir.le(zero, i_e, alloc).unwrap();
            let p2 = ir.lt(i_e, j_e, alloc).unwrap();
            let p3 = ir.lt(j_e, len_xs, alloc).unwrap();
            let p12 = ir.and(p1, p2, alloc).unwrap();
            let req = ir.and(p12, p3, alloc).unwrap();
            let ens = ir.pred_true(alloc).unwrap();

            let c1 = ir.index_check(i_e, len_xs, 1, alloc).unwrap();
            let c2 = ir.index_check(j_e, len_xs, 2, alloc).unwrap();
            let c3 = ir.disjoint_check(i_e, j_e, 3, alloc).unwrap();
            let body = ir.seq(&[c1, c2, c3], alloc).unwrap();

            let contract = ir.make_contract("disjoint_swap", req, ens, body, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));
            assert!(v_guard.is_proved(), "disjoint swap must verify: {:?}", &*v_guard);
        }

        // Buggy swap: `requires(0 <= i && i <= j && j < len(xs))` -> `disjoint_check(i, j)` fails with `i == j`!
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let xs = ir.add_var("xs", IntSort::Int, alloc).unwrap();
            let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
            let j = ir.add_var("j", IntSort::I64, alloc).unwrap();
            let zero = ir.const_int(0, alloc).unwrap();
            let i_e = ir.var(i, alloc).unwrap();
            let j_e = ir.var(j, alloc).unwrap();
            let len_xs = ir.len(xs, alloc).unwrap();

            let p1 = ir.le(zero, i_e, alloc).unwrap();
            let p2 = ir.le(i_e, j_e, alloc).unwrap();
            let p3 = ir.lt(j_e, len_xs, alloc).unwrap();
            let p12 = ir.and(p1, p2, alloc).unwrap();
            let req = ir.and(p12, p3, alloc).unwrap();
            let ens = ir.pred_true(alloc).unwrap();

            let c3 = ir.disjoint_check(i_e, j_e, 99, alloc).unwrap();
            let contract = ir.make_contract("overlapping_swap", req, ens, c3, alloc).unwrap();
            let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
            let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));

            match &*v_guard {
                Verdict::Counterexample { failing_vc, model, .. } => {
                    assert_eq!(failing_vc.unwrap().kind, VcKind::DisjointIndex { label: 99 });
                    assert_eq!(model.var_value(i), model.var_value(j));
                }
                other => panic!("expected overlapping swap counterexample, got {other:?}"),
            }
        }
    });
}

#[test]
fn overflow_freedom_interval_proved_and_tight_bound_refuted() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let a = ir.add_var("a", IntSort::I64, alloc).unwrap();
        let b = ir.add_var("b", IntSort::I64, alloc).unwrap();
        let zero = ir.const_int(0, alloc).unwrap();
        let k1000 = ir.const_int(1000, alloc).unwrap();
        let k2000 = ir.const_int(2000, alloc).unwrap();
        let k1999 = ir.const_int(1999, alloc).unwrap();
        let a_e = ir.var(a, alloc).unwrap();
        let b_e = ir.var(b, alloc).unwrap();
        let sum = ir.add(a_e, b_e, alloc).unwrap();

        let a_lo = ir.le(zero, a_e, alloc).unwrap();
        let a_hi = ir.le(a_e, k1000, alloc).unwrap();
        let b_lo = ir.le(zero, b_e, alloc).unwrap();
        let b_hi = ir.le(b_e, k1000, alloc).unwrap();
        let ab1 = ir.and(a_lo, a_hi, alloc).unwrap();
        let ab2 = ir.and(b_lo, b_hi, alloc).unwrap();
        let req = ir.and(ab1, ab2, alloc).unwrap();

        // Proved: `0 <= a <= 1000 && 0 <= b <= 1000 ==> a + b <= 2000`.
        let ens_ok = ir.le(sum, k2000, alloc).unwrap();
        let ovf_chk = ir.non_overflow_check(sum, 0, 2000, 1, alloc).unwrap();
        let c_ok = ir.make_contract("add_bounded", req, ens_ok, ovf_chk, alloc).unwrap();
        let v_ok = verify_contract(&mut ir, &c_ok, alloc).unwrap();
        let v_ok_g = LinearGuard::new(v_ok, |v: Verdict<'_>| v.free(alloc));
        assert!(v_ok_g.is_proved(), "bounded sum must verify: {:?}", &*v_ok_g);

        // Counterexample: `0 <= a <= 1000 && 0 <= b <= 1000 ==> a + b <= 1999` fails at `a = 1000, b = 1000`.
        let ens_tight = ir.le(sum, k1999, alloc).unwrap();
        let nop = ir.nop(alloc).unwrap();
        let c_bad = ir.make_contract("add_too_tight", req, ens_tight, nop, alloc).unwrap();
        let v_bad = verify_contract(&mut ir, &c_bad, alloc).unwrap();
        let v_bad_g = LinearGuard::new(v_bad, |v: Verdict<'_>| v.free(alloc));
        match &*v_bad_g {
            Verdict::Counterexample { model, .. } => {
                let va = model.var_value(a).unwrap();
                let vb = model.var_value(b).unwrap();
                assert!((0..=1000).contains(&va) && (0..=1000).contains(&vb));
                assert!(va + vb > 1999, "counterexample must violate a + b <= 1999");
            }
            other => panic!("expected Counterexample for a + b <= 1999, got {other:?}"),
        }
    });
}

#[test]
fn congruence_closure_and_disequality_rules() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let a = ir.add_var("a", IntSort::Int, alloc).unwrap();
        let b = ir.add_var("b", IntSort::Int, alloc).unwrap();
        let c = ir.add_var("c", IntSort::Int, alloc).unwrap();
        let d = ir.add_var("d", IntSort::Int, alloc).unwrap();
        let f = ir.add_func("f", FuncArity::Unary, alloc).unwrap();
        let g = ir.add_func("g", FuncArity::Binary, alloc).unwrap();

        let a_e = ir.var(a, alloc).unwrap();
        let b_e = ir.var(b, alloc).unwrap();
        let c_e = ir.var(c, alloc).unwrap();
        let d_e = ir.var(d, alloc).unwrap();
        let one = ir.const_int(1, alloc).unwrap();
        let zero = ir.const_int(0, alloc).unwrap();

        // 1. `a == b ==> f(a) == f(b)`
        let fa = ir.app(f, a_e, alloc).unwrap();
        let fb = ir.app(f, b_e, alloc).unwrap();
        let ab = ir.eq(a_e, b_e, alloc).unwrap();
        let fafb = ir.eq(fa, fb, alloc).unwrap();
        let p1 = ir.implies(ab, fafb, alloc).unwrap();
        let v1 = LinearGuard::new(prove_pred(&ir, p1, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v1.is_proved(), "a == b ==> f(a) == f(b) must be proved");

        // 2. Compound shifted argument: `b == a + 1 ==> f(b) == f(a + 1)`
        let a_plus_1 = ir.add(a_e, one, alloc).unwrap();
        let f_ap1 = ir.app(f, a_plus_1, alloc).unwrap();
        let b_eq_ap1 = ir.eq(b_e, a_plus_1, alloc).unwrap();
        let fb_eq_fap1 = ir.eq(fb, f_ap1, alloc).unwrap();
        let p2 = ir.implies(b_eq_ap1, fb_eq_fap1, alloc).unwrap();
        let v2 = LinearGuard::new(prove_pred(&ir, p2, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v2.is_proved(), "b == a + 1 ==> f(b) == f(a + 1) must be proved");

        // 3. Transitive `len` congruence: `a == b && b == c && len(a) > 0 ==> len(c) > 0`
        let bc = ir.eq(b_e, c_e, alloc).unwrap();
        let len_a = ir.len(a, alloc).unwrap();
        let len_c = ir.len(c, alloc).unwrap();
        let la_pos = ir.gt(len_a, zero, alloc).unwrap();
        let lc_pos = ir.gt(len_c, zero, alloc).unwrap();
        let prem1 = ir.and(ab, bc, alloc).unwrap();
        let prem = ir.and(prem1, la_pos, alloc).unwrap();
        let p3 = ir.implies(prem, lc_pos, alloc).unwrap();
        let v3 = LinearGuard::new(prove_pred(&ir, p3, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v3.is_proved(), "transitive len congruence must be proved");

        // 4. Binary congruence: `a == b && c == d ==> g(a, c) == g(b, d)`
        let cd = ir.eq(c_e, d_e, alloc).unwrap();
        let gac = ir.app2(g, a_e, c_e, alloc).unwrap();
        let gbd = ir.app2(g, b_e, d_e, alloc).unwrap();
        let ab_cd = ir.and(ab, cd, alloc).unwrap();
        let g_eq = ir.eq(gac, gbd, alloc).unwrap();
        let p4 = ir.implies(ab_cd, g_eq, alloc).unwrap();
        let v4 = LinearGuard::new(prove_pred(&ir, p4, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v4.is_proved(), "binary congruence must be proved");

        // 5. Disequality + inequality: `a != b && a <= b ==> a < b`
        let a_ne_b = ir.ne(a_e, b_e, alloc).unwrap();
        let a_le_b = ir.le(a_e, b_e, alloc).unwrap();
        let a_lt_b = ir.lt(a_e, b_e, alloc).unwrap();
        let diseq_prem = ir.and(a_ne_b, a_le_b, alloc).unwrap();
        let p5 = ir.implies(diseq_prem, a_lt_b, alloc).unwrap();
        let v5 = LinearGuard::new(prove_pred(&ir, p5, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v5.is_proved(), "a != b && a <= b ==> a < b must be proved");

        // 6. Negative congruence test: `a != b ==> f(a) == f(b)` MUST give counterexample!
        let p6 = ir.implies(a_ne_b, fafb, alloc).unwrap();
        let v6 = LinearGuard::new(prove_pred(&ir, p6, alloc), |v: Verdict<'_>| v.free(alloc));
        assert!(v6.is_counterexample(), "a != b ==> f(a) == f(b) must be refuted: {:?}", &*v6);
    });
}

#[test]
fn nonlinear_and_budget_exhaustion_return_unknown_never_proved() {
    run_leak_checked(|alloc| {
        // Non-linear: `x >= 0 ==> x * x >= x` (unbounded `x`, non-linear) -> `Unknown(NonLinear)`.
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let x = ir.add_var("x", IntSort::Nat, alloc).unwrap();
            let x_e = ir.var(x, alloc).unwrap();
            let xx = ir.mul(x_e, x_e, alloc).unwrap();
            let goal = ir.ge(xx, x_e, alloc).unwrap();

            let verdict = LinearGuard::new(prove_pred(&ir, goal, alloc), |v: Verdict<'_>| {
                v.free(alloc);
            });
            match &*verdict {
                Verdict::Unknown { reason, .. } => {
                    assert_eq!(*reason, UnknownReason::NonLinear);
                }
                other => panic!("non-linear obligation must return Unknown(NonLinear), got {other:?}"),
            }
        }

        // Tight step budget -> `Unknown(StepBudgetExhausted)`.
        {
            let mut tight = VerifyLimits::SHIPPED;
            tight.max_steps = 4;
            let mut ir = LinearGuard::new(VerifyIr::new(tight), |x: VerifyIr<'_>| x.free(alloc));
            let a = ir.add_var("a", IntSort::Int, alloc).unwrap();
            let b = ir.add_var("b", IntSort::Int, alloc).unwrap();
            let c = ir.add_var("c", IntSort::Int, alloc).unwrap();
            let a_e = ir.var(a, alloc).unwrap();
            let b_e = ir.var(b, alloc).unwrap();
            let c_e = ir.var(c, alloc).unwrap();
            let ab = ir.lt(a_e, b_e, alloc).unwrap();
            let bc = ir.lt(b_e, c_e, alloc).unwrap();
            let ac = ir.lt(a_e, c_e, alloc).unwrap();
            let prem = ir.and(ab, bc, alloc).unwrap();
            let goal = ir.implies(prem, ac, alloc).unwrap();

            let verdict = LinearGuard::new(prove_pred(&ir, goal, alloc), |v: Verdict<'_>| {
                v.free(alloc);
            });
            match &*verdict {
                Verdict::Unknown { reason, .. } => {
                    assert!(matches!(reason, UnknownReason::StepBudgetExhausted { .. }));
                }
                other => panic!("tight budget must return StepBudgetExhausted, got {other:?}"),
            }
        }
    });
}

#[test]
fn smtlib2_emitter_valid_deterministic_and_bounded() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let xs = ir.add_var("xs", IntSort::Int, alloc).unwrap();
        let i = ir.add_var("i", IntSort::Nat, alloc).unwrap();
        let f = ir.add_func("hash", FuncArity::Unary, alloc).unwrap();

        let i_e = ir.var(i, alloc).unwrap();
        let len_xs = ir.len(xs, alloc).unwrap();
        let fi = ir.app(f, i_e, alloc).unwrap();
        let zero = ir.const_int(0, alloc).unwrap();
        let p1 = ir.lt(i_e, len_xs, alloc).unwrap();
        let p2 = ir.ge(fi, zero, alloc).unwrap();
        let pred = ir.implies(p1, p2, alloc).unwrap();

        // 1. QF_LIA / QF_UFLIA emission + byte-for-byte determinism check.
        let mut buf1 = OwnString::new_in(*alloc.alloc());
        let mut buf2 = OwnString::new_in(*alloc.alloc());
        let n1 = emit_smtlib2(
            &ir,
            pred,
            "bounds_hash",
            Some(VcKind::IndexBounds { label: 1 }),
            SmtLogic::QfLia,
            &mut buf1,
            *alloc.alloc(),
        )
        .unwrap();
        let n2 = emit_smtlib2(
            &ir,
            pred,
            "bounds_hash",
            Some(VcKind::IndexBounds { label: 1 }),
            SmtLogic::QfLia,
            &mut buf2,
            *alloc.alloc(),
        )
        .unwrap();
        assert_eq!(n1, n2);
        assert_eq!(buf1.as_str(), buf2.as_str());
        assert_balanced_sexpr(buf1.as_str());
        assert!(buf1.as_str().contains("(set-logic QF_UFLIA)"));
        assert!(buf1.as_str().contains("(declare-const i_v1 Int)"));
        assert!(buf1.as_str().contains("(declare-const len_xs_v0 Int)"));
        assert!(buf1.as_str().contains("(declare-fun hash_f0 (Int) Int)"));
        assert!(buf1.as_str().contains("(assert (>= len_xs_v0 0))"));
        assert!(buf1.as_str().contains("(assert (not "));
        assert!(buf1.as_str().contains("(check-sat)"));

        // 2. Pure QF_LIA (no UFs) + QF_BV emission.
        let mut buf_lia = OwnString::new_in(*alloc.alloc());
        emit_smtlib2(&ir, p1, "pure_lia", None, SmtLogic::QfLia, &mut buf_lia, *alloc.alloc())
            .unwrap();
        assert_balanced_sexpr(buf_lia.as_str());
        assert!(buf_lia.as_str().contains("(set-logic QF_LIA)"));

        let mut buf_bv = OwnString::new_in(*alloc.alloc());
        emit_smtlib2(&ir, p1, "pure_bv", None, SmtLogic::QfBv64, &mut buf_bv, *alloc.alloc())
            .unwrap();
        assert_balanced_sexpr(buf_bv.as_str());
        assert!(buf_bv.as_str().contains("(set-logic QF_BV)"));
        assert!(buf_bv.as_str().contains("(_ BitVec 64)"));
        assert!(buf_bv.as_str().contains("bvslt"));

        // 3. Buffer cap enforcement (`bounded-progress`).
        let mut small_limits = VerifyLimits::SHIPPED;
        small_limits.max_smtlib_bytes = 32;
        let mut ir_small =
            LinearGuard::new(VerifyIr::new(small_limits), |x: VerifyIr<'_>| x.free(alloc));
        let x = ir_small.add_var("x", IntSort::Int, alloc).unwrap();
        let xe = ir_small.var(x, alloc).unwrap();
        let eq = ir_small.eq(xe, xe, alloc).unwrap();
        let mut tiny = OwnString::new_in(*alloc.alloc());
        let err = emit_smtlib2(&ir_small, eq, "cap_test", None, SmtLogic::QfLia, &mut tiny, *alloc.alloc())
            .unwrap_err();
        assert_eq!(err, SmtEmitError::BufferLimitExceeded { limit: 32 });
    });
}

// ============================================================================
// `blaze-sim` Soundness & Completeness Oracle + Planted-Bug Controls
// ============================================================================

fn draw_diff_atom<'id>(
    tape: &Tape,
    ir: &mut VerifyIr<'id>,
    vars: &[VarId],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> PredId {
    let ops = [CmpOp::Lt, CmpOp::Le, CmpOp::Eq, CmpOp::Ne, CmpOp::Gt, CmpOp::Ge];
    let op = *tape.pick(&ops, "cmp op").unwrap();
    let kind = tape.below(3, "atom kind");
    let v0 = vars[tape.below(vars.len() as u64, "lhs var") as usize];
    let e0 = ir.var(v0, alloc).unwrap();
    let rhs: ExprId = match kind {
        0 => {
            // `v0 op c`
            let c = tape.int_in(-3..=3, "const") as i128;
            ir.const_int(c, alloc).unwrap()
        }
        1 => {
            // `v0 op v1`
            let v1 = vars[tape.below(vars.len() as u64, "rhs var") as usize];
            ir.var(v1, alloc).unwrap()
        }
        _ => {
            // `v0 op (v1 + c)`
            let v1 = vars[tape.below(vars.len() as u64, "rhs var") as usize];
            let e1 = ir.var(v1, alloc).unwrap();
            let c = tape.int_in(-2..=2, "offset") as i128;
            let ce = ir.const_int(c, alloc).unwrap();
            ir.add(e1, ce, alloc).unwrap()
        }
    };
    ir.cmp(op, e0, rhs, alloc).unwrap()
}

fn draw_diff_formula<'id>(
    tape: &Tape,
    ir: &mut VerifyIr<'id>,
    vars: &[VarId],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> PredId {
    // Draw a premise conjunction of 1..=4 difference atoms implying a 1..=2 atom conclusion,
    // or a disjunction/implication tree so both valid and invalid formulas occur frequently!
    let prem_count = tape.int_in(1..=4, "premise count") as usize;
    let mut prem = draw_diff_atom(tape, ir, vars, alloc);
    let mut i = 1;
    while i < prem_count {
        let next = draw_diff_atom(tape, ir, vars, alloc);
        if tape.coin("prem or") {
            prem = ir.or(prem, next, alloc).unwrap();
        } else {
            prem = ir.and(prem, next, alloc).unwrap();
        }
        i += 1;
    }

    let concl_count = tape.int_in(1..=2, "concl count") as usize;
    let mut concl = draw_diff_atom(tape, ir, vars, alloc);
    if concl_count == 2 {
        let next = draw_diff_atom(tape, ir, vars, alloc);
        if tape.coin("concl and") {
            concl = ir.and(concl, next, alloc).unwrap();
        } else {
            concl = ir.or(concl, next, alloc).unwrap();
        }
    }
    if tape.coin("negate concl") {
        concl = ir.not(concl, alloc).unwrap();
    }
    ir.implies(prem, concl, alloc).unwrap()
}

/// Evaluates `formula` exhaustively over `[-3, 3]^3` (`343` points) to obtain an exact finite-box
/// validity oracle.
fn brute_force_all_valid_box3<'id>(
    ir: &VerifyIr<'id>,
    vars: [VarId; 3],
    formula: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> bool {
    let mut x = -3i128;
    while x <= 3 {
        let mut y = -3i128;
        while y <= 3 {
            let mut z = -3i128;
            while z <= 3 {
                let mut b = UnmanagedVec::new();
                b.try_push(alloc, ModelBinding { key: ModelKey::Var(vars[0]), value: x }).unwrap();
                b.try_push(alloc, ModelBinding { key: ModelKey::Var(vars[1]), value: y }).unwrap();
                b.try_push(alloc, ModelBinding { key: ModelKey::Var(vars[2]), value: z }).unwrap();
                let m = Model::from_bindings(b);
                let ok = ir.eval_pred(formula, &m) == Some(true);
                m.free(alloc);
                if !ok {
                    return false;
                }
                z += 1;
            }
            y += 1;
        }
        x += 1;
    }
    true
}

/// The invariant: for EVERY 3-variable difference-logic + disequality formula over boxed integer
/// sorts `[-3, 3]`, `prove_pred` is BOTH sound (never proves a falsifiable formula) AND complete
/// (proves every valid formula), and every counterexample genuinely falsifies the formula.
fn check_boxed_soundness_and_completeness_oracle(
    tape: &Tape,
    plant: VerifyPlant,
) -> Result<(), Broke> {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let box_sort = IntSort::Range { min: -3, max: 3 };
        let v0 = ir.add_var("x", box_sort, alloc).unwrap();
        let v1 = ir.add_var("y", box_sort, alloc).unwrap();
        let v2 = ir.add_var("z", box_sort, alloc).unwrap();
        let vars = [v0, v1, v2];

        let formula = draw_diff_formula(tape, &mut ir, &vars, alloc);
        let oracle_valid = brute_force_all_valid_box3(&ir, vars, formula, alloc);

        let verdict = LinearGuard::new(
            prove_pred_planted(&ir, formula, alloc, plant),
            |v: Verdict<'_>| v.free(alloc),
        );

        match &*verdict {
            Verdict::Proved(_) => {
                if !oracle_valid {
                    return Err(broke!(oracle: "SOUNDNESS VIOLATION: solver proved a falsifiable formula"));
                }
            }
            Verdict::Counterexample { model, .. } => {
                if oracle_valid {
                    return Err(broke!(oracle: "COMPLETENESS VIOLATION: counterexample returned for valid formula"));
                }
                if ir.eval_pred(formula, model) != Some(false) {
                    return Err(broke!(oracle: "INVALID COUNTEREXAMPLE: model did not falsify formula"));
                }
                for v in vars {
                    let val = model.var_value(v);
                    if let Some(val) = val {
                        if !box_sort.contains(val) {
                            return Err(broke!(oracle: "COUNTEREXAMPLE OUT OF SORT BOUNDS: ", val));
                        }
                    }
                }
            }
            Verdict::Unknown { reason, .. } => {
                return Err(broke!(oracle: "UNEXPECTED UNKNOWN on pure QF_IDL+diseq: ", reason.tag()));
            }
        }
        Ok(())
    })
}

#[test]
fn sim_soundness_and_completeness_oracle_256_cases() {
    check(Config::cases(256), |tape| {
        check_boxed_soundness_and_completeness_oracle(tape, VerifyPlant::None)
    });
}

/// The invariant: for 256 randomized UNBOUNDED (`IntSort::Int`) difference-logic + disequality
/// formulas, whenever `prove_pred` returns `Verdict::Proved`, NO random assignment in `[-100, 100]`
/// ever falsifies the formula.
#[test]
fn sim_unbounded_soundness_oracle_256_cases() {
    check(Config::cases(256), |tape| {
        run_leak_checked(|alloc| {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
                    x.free(alloc);
                });
            let v0 = ir.add_var("a", IntSort::Int, alloc).unwrap();
            let v1 = ir.add_var("b", IntSort::Int, alloc).unwrap();
            let v2 = ir.add_var("c", IntSort::Int, alloc).unwrap();
            let v3 = ir.add_var("d", IntSort::Int, alloc).unwrap();
            let vars = [v0, v1, v2, v3];

            let formula = draw_diff_formula(tape, &mut ir, &vars, alloc);
            let verdict = LinearGuard::new(
                prove_pred_planted(&ir, formula, alloc, NoPlant),
                |v: Verdict<'_>| v.free(alloc),
            );

            match &*verdict {
                Verdict::Proved(_) => {
                    // Sample 32 concrete assignments from the tape and verify NONE falsify `formula`.
                    let mut sample = 0;
                    while sample < 32 {
                        let mut b = UnmanagedVec::new();
                        let mut vi = 0;
                        while vi < vars.len() {
                            let val = tape.int_in(-100..=100, "sample val") as i128;
                            b.try_push(alloc, ModelBinding { key: ModelKey::Var(vars[vi]), value: val })
                                .unwrap();
                            vi += 1;
                        }
                        let m = Model::from_bindings(b);
                        let eval = ir.eval_pred(formula, &m);
                        m.free(alloc);
                        if eval != Some(true) {
                            return Err(broke!(oracle: "UNBOUNDED SOUNDNESS VIOLATION on sample ", sample));
                        }
                        sample += 1;
                    }
                }
                Verdict::Counterexample { model, .. } => {
                    if ir.eval_pred(formula, model) != Some(false) {
                        return Err(broke!(oracle: "INVALID UNBOUNDED COUNTEREXAMPLE"));
                    }
                }
                Verdict::Unknown { reason, .. } => {
                    return Err(broke!(oracle: "UNEXPECTED UNKNOWN on unbounded QF_IDL: ", reason.tag()));
                }
            }
            Ok(())
        })
    });
}

#[test]
fn the_oracle_catches_planted_skip_negative_cycle_check() {
    let outcome = blaze_sim::search(Config::cases(128), |tape| {
        check_boxed_soundness_and_completeness_oracle(tape, VerifyPlant::SkipNegativeCycleCheck)
    });
    assert!(
        matches!(outcome, blaze_sim::Verdict::Failed(_)),
        "oracle MUST catch VerifyPlant::SkipNegativeCycleCheck"
    );
}

#[test]
fn the_oracle_catches_planted_ignore_disequality() {
    let outcome = blaze_sim::search(Config::cases(128), |tape| {
        check_boxed_soundness_and_completeness_oracle(tape, VerifyPlant::IgnoreDisequality)
    });
    assert!(
        matches!(outcome, blaze_sim::Verdict::Failed(_)),
        "oracle MUST catch VerifyPlant::IgnoreDisequality"
    );
}

#[test]
fn the_oracle_catches_planted_drop_loop_inductive_step_and_skip_congruence() {
    run_leak_checked(|alloc| {
        // 1. Buggy non-inductive loop MUST fail under normal mode, but passes when
        //    `DropLoopInductiveStep` is planted -> proves the control detects the planted bug!
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let n = ir.add_var("n", IntSort::Nat, alloc).unwrap();
        let i = ir.add_var("i", IntSort::I64, alloc).unwrap();
        let zero = ir.const_int(0, alloc).unwrap();
        let one = ir.const_int(1, alloc).unwrap();
        let n_e = ir.var(n, alloc).unwrap();
        let i_e = ir.var(i, alloc).unwrap();

        let req = ir.pred_true(alloc).unwrap();
        let ens = ir.pred_true(alloc).unwrap();
        // Base case `i = 0` satisfies `i == 0`, but `i = i + 1` breaks `i == 0`!
        let bad_inv = ir.eq(i_e, zero, alloc).unwrap();
        let cond = ir.lt(i_e, n_e, alloc).unwrap();
        let inc = ir.add(i_e, one, alloc).unwrap();
        let step = ir.assign(i, inc, alloc).unwrap();
        let init = ir.assign(i, zero, alloc).unwrap();
        let wh = ir.while_loop(bad_inv, cond, step, alloc).unwrap();
        let body = ir.seq(&[init, wh], alloc).unwrap();
        let contract = ir.make_contract("non_inductive", req, ens, body, alloc).unwrap();

        let real_v = LinearGuard::new(
            verify_contract_planted(&mut ir, &contract, alloc, VerifyPlant::None).unwrap(),
            |v: Verdict<'_>| v.free(alloc),
        );
        assert!(real_v.is_counterexample(), "real verifier must catch non-inductive invariant");

        let planted_v = LinearGuard::new(
            verify_contract_planted(&mut ir, &contract, alloc, VerifyPlant::DropLoopInductiveStep)
                .unwrap(),
            |v: Verdict<'_>| v.free(alloc),
        );
        assert!(
            planted_v.is_proved(),
            "planted DropLoopInductiveStep escapes detection, confirming the test catches it"
        );

        // 2. Congruence control: `a == b ==> f(a) == f(b)` is Proved normally, NOT Proved under
        //    `VerifyPlant::SkipCongruencePropagation`.
        let a = ir.add_var("a", IntSort::Int, alloc).unwrap();
        let b = ir.add_var("b", IntSort::Int, alloc).unwrap();
        let f = ir.add_func("f", FuncArity::Unary, alloc).unwrap();
        let ae = ir.var(a, alloc).unwrap();
        let be = ir.var(b, alloc).unwrap();
        let fa = ir.app(f, ae, alloc).unwrap();
        let fb = ir.app(f, be, alloc).unwrap();
        let ab = ir.eq(ae, be, alloc).unwrap();
        let fafb = ir.eq(fa, fb, alloc).unwrap();
        let cong = ir.implies(ab, fafb, alloc).unwrap();

        let c_real = LinearGuard::new(
            prove_pred_planted(&ir, cong, alloc, VerifyPlant::None),
            |v: Verdict<'_>| v.free(alloc),
        );
        assert!(c_real.is_proved());

        let c_planted = LinearGuard::new(
            prove_pred_planted(&ir, cong, alloc, VerifyPlant::SkipCongruencePropagation),
            |v: Verdict<'_>| v.free(alloc),
        );
        assert!(!c_planted.is_proved(), "planted SkipCongruencePropagation must fail congruence");
    });
}

#[test]
fn if_branch_assume_and_nested_loops_proved() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let rows = ir.add_var("rows", IntSort::Nat, alloc).unwrap();
        let cols = ir.add_var("cols", IntSort::Nat, alloc).unwrap();
        let r = ir.add_var("r", IntSort::I64, alloc).unwrap();
        let c = ir.add_var("c", IntSort::I64, alloc).unwrap();

        let zero = ir.const_int(0, alloc).unwrap();
        let one = ir.const_int(1, alloc).unwrap();
        let rows_e = ir.var(rows, alloc).unwrap();
        let cols_e = ir.var(cols, alloc).unwrap();
        let r_e = ir.var(r, alloc).unwrap();
        let c_e = ir.var(c, alloc).unwrap();

        // Inner loop: `c = 0; while c < cols inv(0 <= c <= cols) { index_check(c, cols); index_check(r, rows); c = c + 1; }`
        let c_inv_lo = ir.le(zero, c_e, alloc).unwrap();
        let c_inv_hi = ir.le(c_e, cols_e, alloc).unwrap();
        let c_inv = ir.and(c_inv_lo, c_inv_hi, alloc).unwrap();
        let c_cond = ir.lt(c_e, cols_e, alloc).unwrap();
        let chk_c = ir.index_check(c_e, cols_e, 1, alloc).unwrap();
        let chk_r = ir.index_check(r_e, rows_e, 2, alloc).unwrap();
        let c_plus_1 = ir.add(c_e, one, alloc).unwrap();
        let inc_c = ir.assign(c, c_plus_1, alloc).unwrap();
        let inner_body = ir.seq(&[chk_c, chk_r, inc_c], alloc).unwrap();
        let init_c = ir.assign(c, zero, alloc).unwrap();
        let inner_while = ir.while_loop(c_inv, c_cond, inner_body, alloc).unwrap();

        // Outer loop: `r = 0; while r < rows inv(0 <= r <= rows) { if cols > 0 { inner } else { nop }; r = r + 1; }`
        let cols_pos = ir.gt(cols_e, zero, alloc).unwrap();
        let nop = ir.nop(alloc).unwrap();
        let inner_seq = ir.seq(&[init_c, inner_while], alloc).unwrap();
        let guard_if = ir.if_stmt(cols_pos, inner_seq, nop, alloc).unwrap();
        let r_plus_1 = ir.add(r_e, one, alloc).unwrap();
        let inc_r = ir.assign(r, r_plus_1, alloc).unwrap();
        let outer_body = ir.seq(&[guard_if, inc_r], alloc).unwrap();

        let r_inv_lo = ir.le(zero, r_e, alloc).unwrap();
        let r_inv_hi = ir.le(r_e, rows_e, alloc).unwrap();
        let r_inv = ir.and(r_inv_lo, r_inv_hi, alloc).unwrap();
        let r_cond = ir.lt(r_e, rows_e, alloc).unwrap();
        let init_r = ir.assign(r, zero, alloc).unwrap();
        let outer_while = ir.while_loop(r_inv, r_cond, outer_body, alloc).unwrap();

        let rows_ge_zero = ir.le(zero, rows_e, alloc).unwrap();
        let assume_ok = ir.assume_stmt(rows_ge_zero, alloc).unwrap();
        let r_eq_rows = ir.eq(r_e, rows_e, alloc).unwrap();
        let final_assert = ir.assert_stmt(r_eq_rows, 3, alloc).unwrap();
        let body = ir.seq(&[assume_ok, init_r, outer_while, final_assert], alloc).unwrap();

        let req = ir.pred_true(alloc).unwrap();
        let ens = ir.eq(r_e, rows_e, alloc).unwrap();
        let contract = ir.make_contract("nested_matrix_walk", req, ens, body, alloc).unwrap();

        let verdict = verify_contract(&mut ir, &contract, alloc).unwrap();
        let v_guard = LinearGuard::new(verdict, |v: Verdict<'_>| v.free(alloc));
        assert!(v_guard.is_proved(), "nested 2D loop must verify: {:?}", &*v_guard);
    });
}
