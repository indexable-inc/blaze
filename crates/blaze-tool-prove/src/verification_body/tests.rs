//! Exercise the typed producer boundary without source text or parsing.

use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard};
use blaze_verify::{BodyDigest, CmpOp, ProofDb, ProofDbLimits, ProveBudget, VcKind};
use bstd::iter::zip_exact;

use super::{
    FnMode, ObligationReport, VerificationBody, VerificationExpr as Expr, VerificationModule,
    VerificationOutcome as Outcome, VerificationParam, VerificationPred as Pred,
    VerificationSort as Sort, VerificationSpecFn, VerificationStmt as Stmt,
    VerificationError, prove_verification_body, prove_verification_module,
};

const N: Expr<'static> = Expr::Var("n");
const ZERO: Expr<'static> = Expr::Const(0);
const PREV: Expr<'static> = Expr::Sub(&N, &Expr::Const(1));
const POSITIVE: Pred<'static> = Pred::Cmp { op: CmpOp::Gt, lhs: N, rhs: ZERO };
const SUM_NONNEG: Pred<'static> = Pred::Cmp {
    op: CmpOp::Ge,
    lhs: Expr::App { callee: "sum_to", args: &[N] },
    rhs: ZERO,
};
const NAT_PARAM: &[VerificationParam<'static>] = &[VerificationParam { name: "n", sort: Sort::Nat }];
const BYTE: Sort = Sort::Bv { width: 8, signed: false };
const BYTE_PARAM: &[VerificationParam<'static>] = &[VerificationParam { name: "n", sort: BYTE }];

fn check_module<'src>(
    module: VerificationModule<'_, 'src>,
    check: impl FnOnce(&[ObligationReport<'src>]),
) {
    let heap = Erased::new(Counting::new(TestHeap));
    BrandedAlloc::scope(Alloc::of(&heap), |alloc| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(alloc);
        });
        let Ok(reports) = prove_verification_module(&module, &mut db, ProveBudget::DEFAULT, alloc) else {
            panic!("well-formed typed module");
        };
        for (report, body) in zip_exact(reports.as_slice(), module.bodies) {
            assert_eq!(report.name, body.name);
        }
        check(reports.as_slice());
        let Ok(replay) = prove_verification_module(&module, &mut db, ProveBudget::DEFAULT, alloc) else {
            panic!("repeat verification with a populated proof database");
        };
        for (first, second) in zip_exact(reports.as_slice(), replay.as_slice()) {
            assert_eq!(first.key, second.key);
            let expected = match first.outcome {
                Outcome::Verified | Outcome::Cached => Outcome::Cached,
                Outcome::Counterexample | Outcome::Unknown(_) => first.outcome,
            };
            assert_eq!(second.outcome, expected);
            assert_eq!(second.failing_vc, first.failing_vc);
        }
        replay.drop_with(*alloc.alloc());
        reports.drop_with(*alloc.alloc());
    });
    heap.inner().assert_empty();
}

const X: Expr<'static> = Expr::Var("x");
const DOUBLE: VerificationSpecFn<'static> = VerificationSpecFn {
    name: "double",
    params: &[VerificationParam { name: "x", sort: Sort::Int }],
    result_sort: Sort::Int,
    body: Expr::Add(&X, &X),
    decreases: None,
};
const CHECK_DOUBLE: VerificationBody<'static> = VerificationBody {
    name: "check_double",
    mode: FnMode::Exec,
    params: NAT_PARAM,
    requires: Pred::True,
    ensures: Pred::Cmp {
        op: CmpOp::Eq,
        lhs: Expr::App { callee: "double", args: &[N] },
        rhs: Expr::Add(&N, &N),
    },
    decreases: None,
    body: Stmt::Nop,
    body_digest: BodyDigest([1; 32]),
};

#[test]
fn double_unfolds_at_the_callers_argument() {
    check_module(VerificationModule { specs: &[DOUBLE], bodies: &[CHECK_DOUBLE] }, |reports| {
        assert_eq!(reports[0].outcome, Outcome::Verified);
    });
}

#[test]
fn cached_spec_dependency_walk_respects_the_requested_step_limit() {
    let body = VerificationBody {
        body: Stmt::Seq(&[Stmt::Nop; 128]),
        body_digest: BodyDigest([14; 32]),
        ..CHECK_DOUBLE
    };
    let module = VerificationModule { specs: &[DOUBLE], bodies: &[body] };
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let tight = ProveBudget::new(64, 17, 0);
        let exhausted = Outcome::Unknown(blaze_verify::ProofHint::fuel_exhausted(64, 64, 0, 17, body.name));
        for (budget, expected) in [
            (tight, exhausted),
            (ProveBudget::DEFAULT, Outcome::Verified),
            (tight, exhausted),
            (ProveBudget::DEFAULT, Outcome::Cached),
        ] {
            let Ok(reports) = prove_verification_module(&module, &mut db, budget, a) else {
                panic!("valid module");
            };
            let [report] = reports.as_slice() else { panic!("expected one verification report") };
            assert_eq!(report.outcome, expected);
            reports.drop_with(*a.alloc());
        }
    });
}

#[test]
fn word_loop_havoc_preserves_the_source_width() {
    let countdown = VerificationBody {
        name: "countdown",
        mode: FnMode::Exec,
        params: BYTE_PARAM,
        requires: Pred::True,
        ensures: Pred::Cmp { op: CmpOp::Eq, lhs: N, rhs: ZERO },
        decreases: None,
        body: Stmt::While {
            invariant: Pred::Cmp { op: CmpOp::Ge, lhs: N, rhs: ZERO },
            cond: POSITIVE,
            body: &Stmt::Assign { var: "n", expr: PREV },
        },
        body_digest: BodyDigest([13; 32]),
    };
    check_module(VerificationModule { specs: &[], bodies: &[countdown] }, |reports| {
        assert_eq!(reports[0].outcome, Outcome::Verified);
    });
}

#[test]
fn word_spec_termination_checks_the_wrapping_branch() {
    let spec = VerificationSpecFn {
        name: "next",
        params: BYTE_PARAM,
        result_sort: BYTE,
        body: Expr::Ite {
            cond: &Pred::Cmp { op: CmpOp::Eq, lhs: Expr::Add(&N, &Expr::Const(1)), rhs: ZERO },
            then_expr: &Expr::App { callee: "next", args: &[N] },
            else_expr: &ZERO,
        },
        decreases: Some(N),
    };
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let module = VerificationModule { specs: &[spec], bodies: &[] };
        assert!(matches!(
            prove_verification_module(&module, &mut db, ProveBudget::DEFAULT, a),
            Err(VerificationError::Termination { outcome: Outcome::Counterexample, .. })
        ));
        assert!(db.is_empty());
    });
}

#[test]
fn spec_call_requires_the_same_arithmetic_domain() {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let word_double = VerificationSpecFn {
            params: &[VerificationParam { name: "x", sort: BYTE }], result_sort: BYTE, ..DOUBLE
        };
        for (spec, body) in [
            (word_double, CHECK_DOUBLE),
            (DOUBLE, VerificationBody { params: BYTE_PARAM, ..CHECK_DOUBLE }),
        ] {
            let module = VerificationModule { specs: &[spec], bodies: &[body] };
            assert!(matches!(
                prove_verification_module(&module, &mut db, ProveBudget::DEFAULT, a),
                Err(VerificationError::InvalidCall(_))
            ));
            assert!(db.is_empty());
        }
    });
}

#[test]
fn caller_cache_tracks_unfolded_definitions_and_ignores_private_proof_edits() {
    let lemma = VerificationBody {
        name: "lemma_double",
        mode: FnMode::Proof,
        body_digest: BodyDigest([10; 32]),
        ..CHECK_DOUBLE
    };
    let caller = VerificationBody {
        body: Stmt::ProofCall {
            callee: lemma.name, args: &[N], is_recursive: false, label: 40,
        },
        body_digest: BodyDigest([11; 32]),
        ..CHECK_DOUBLE
    };
    let edited = VerificationBody {
        body: Stmt::Assert { pred: lemma.ensures, label: 41 },
        body_digest: BodyDigest([12; 32]),
        ..lemma
    };
    const CHANGED: VerificationSpecFn<'static> = VerificationSpecFn {
        body: Expr::Add(&DOUBLE.body, &ZERO), ..DOUBLE
    };
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let mut run = |spec: VerificationSpecFn<'static>, proof: VerificationBody<'static>| {
            let specs: [VerificationSpecFn<'static>; 1] = [spec];
            let bodies: [VerificationBody<'static>; 2] = [proof, caller];
            let module = VerificationModule { specs: &specs, bodies: &bodies };
            let Ok(reports) = prove_verification_module(&module, &mut db, ProveBudget::DEFAULT, a) else {
                panic!("valid double module");
            };
            let [proof, caller] = reports.as_slice() else { panic!("expected lemma and caller reports") };
            assert_eq!(proof.outcome, Outcome::Verified);
            let result = (proof.key, caller.key, caller.outcome);
            reports.drop_with(*a.alloc());
            result
        };
        let (original_proof, original_caller, outcome) = run(DOUBLE, lemma);
        assert_eq!(outcome, Outcome::Verified);
        let (new_proof, reused, outcome) = run(DOUBLE, edited);
        assert_ne!(new_proof, original_proof);
        assert_eq!(reused, original_caller);
        assert_eq!(outcome, Outcome::Cached);
        let (updated_proof, updated_caller, outcome) = run(CHANGED, edited);
        assert_ne!(updated_proof, new_proof);
        assert_ne!(updated_caller, original_caller);
        assert_eq!(outcome, Outcome::Verified);
    });
}

#[test]
fn recursive_lemma_proves_sum_nonnegative_for_exec_caller() {
    let sum = VerificationSpecFn {
        name: "sum_to",
        params: NAT_PARAM,
        // An integer result makes nonnegativity a proof obligation.
        result_sort: Sort::Int,
        body: Expr::Ite {
            cond: &Pred::Cmp { op: CmpOp::Le, lhs: N, rhs: ZERO },
            then_expr: &ZERO,
            else_expr: &Expr::Add(&N, &Expr::App { callee: "sum_to", args: &[PREV] }),
        },
        decreases: Some(N),
    };
    let lemma = VerificationBody {
        name: "lemma_sum_nonneg",
        mode: FnMode::Proof,
        params: NAT_PARAM,
        requires: Pred::True,
        ensures: SUM_NONNEG,
        decreases: Some(N),
        body: Stmt::If {
            cond: POSITIVE,
            then_branch: &Stmt::ProofCall {
                callee: "lemma_sum_nonneg",
                args: &[PREV],
                is_recursive: true,
                label: 10,
            },
            else_branch: &Stmt::Nop,
        },
        body_digest: BodyDigest([2; 32]),
    };
    let caller = VerificationBody {
        name: "check_sum",
        mode: FnMode::Exec,
        params: NAT_PARAM,
        requires: Pred::True,
        ensures: SUM_NONNEG,
        decreases: None,
        body: Stmt::ProofCall {
            callee: "lemma_sum_nonneg",
            args: &[N],
            is_recursive: false,
            label: 11,
        },
        body_digest: BodyDigest([3; 32]),
    };
    check_module(VerificationModule { specs: &[sum], bodies: &[lemma, caller] }, |reports| {
        assert_eq!(reports[0].outcome, Outcome::Verified);
        assert_eq!(reports[1].outcome, Outcome::Verified);
    });
}

#[test]
fn zero_argument_refutes_positive_precondition_at_call_site() {
    let lemma = VerificationBody {
        name: "lemma_positive",
        mode: FnMode::Proof,
        params: NAT_PARAM,
        requires: POSITIVE,
        ensures: POSITIVE,
        decreases: None,
        body: Stmt::Nop,
        body_digest: BodyDigest([4; 32]),
    };
    let caller = VerificationBody {
        name: "call_at_zero",
        mode: FnMode::Exec,
        params: &[],
        requires: Pred::True,
        ensures: Pred::True,
        decreases: None,
        body: Stmt::ProofCall {
            callee: "lemma_positive",
            args: &[ZERO],
            is_recursive: false,
            label: 20,
        },
        body_digest: BodyDigest([5; 32]),
    };
    check_module(VerificationModule { specs: &[], bodies: &[lemma, caller] }, |reports| {
        assert_eq!(reports[0].outcome, Outcome::Verified);
        assert_eq!(reports[1].outcome, Outcome::Counterexample);
        assert!(matches!(reports[1].failing_vc, Some(VcKind::CallRequires { label: 20, .. })));
    });
}

#[test]
fn unchanged_argument_refutes_strict_recursive_decrease() {
    let lemma = VerificationBody {
        name: "stuck",
        mode: FnMode::Proof,
        params: NAT_PARAM,
        requires: Pred::True,
        ensures: Pred::True,
        decreases: Some(N),
        body: Stmt::ProofCall {
            callee: "stuck",
            args: &[N],
            is_recursive: true,
            label: 30,
        },
        body_digest: BodyDigest([6; 32]),
    };
    check_module(VerificationModule { specs: &[], bodies: &[lemma] }, |reports| {
        assert_eq!(reports[0].outcome, Outcome::Counterexample);
        assert!(matches!(reports[0].failing_vc, Some(VcKind::RecursiveDecrease { label: 30, .. })));
    });
}

#[test]
fn lemmas_cannot_change_the_argument_or_diverge_to_establish_a_postcondition() {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let proof = VerificationBody {
            name: "all_zero",
            mode: FnMode::Proof,
            params: NAT_PARAM,
            requires: Pred::True,
            ensures: Pred::Cmp { op: CmpOp::Eq, lhs: N, rhs: ZERO },
            decreases: None,
            body: Stmt::Assign { var: "n", expr: ZERO },
            body_digest: BodyDigest([7; 32]),
        };
        assert!(matches!(
            prove_verification_body(&proof, &mut db, ProveBudget::DEFAULT, a),
            Err(VerificationError::MutableProofParameter(_))
        ));
        let diverging = VerificationBody {
            body: Stmt::While { invariant: Pred::True, cond: Pred::True, body: &Stmt::Nop },
            body_digest: BodyDigest([8; 32]),
            ..proof
        };
        assert!(matches!(
            prove_verification_body(&diverging, &mut db, ProveBudget::DEFAULT, a),
            Err(VerificationError::UnmeasuredProofLoop)
        ));
        assert!(db.is_empty());
    });
}

#[test]
fn an_integer_cache_hit_does_not_prove_wrapping_arithmetic() {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |a| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(a);
        });
        let integer = VerificationBody {
            name: "successor",
            mode: FnMode::Exec,
            params: &[VerificationParam { name: "n", sort: Sort::Range { min: 0, max: 255 } }],
            requires: Pred::True,
            ensures: Pred::Cmp { op: CmpOp::Gt, lhs: Expr::Add(&N, &Expr::Const(1)), rhs: N },
            decreases: None,
            body: Stmt::Seq(&[Stmt::Nop; 128]),
            body_digest: BodyDigest([9; 32]),
        };
        let word = VerificationBody {
            params: &[VerificationParam { name: "n", sort: Sort::Bv { width: 8, signed: false } }],
            ..integer
        };
        let Ok(first) = prove_verification_body(&integer, &mut db, ProveBudget::DEFAULT, a) else {
            panic!("integer certificate");
        };
        assert_eq!(first.outcome, Outcome::Verified);
        let tight = ProveBudget::new(64, 17, 0);
        let Ok(replay) = prove_verification_body(&word, &mut db, tight, a) else {
            panic!("bounded wrapping replay");
        };
        assert_eq!(replay.outcome, Outcome::Unknown(
            blaze_verify::ProofHint::fuel_exhausted(64, 64, 0, 17, word.name),
        ));
        let Ok(second) = prove_verification_body(&word, &mut db, ProveBudget::DEFAULT, a) else {
            panic!("check wrapping arithmetic");
        };
        assert_eq!(second.outcome, Outcome::Counterexample);
    });
}
