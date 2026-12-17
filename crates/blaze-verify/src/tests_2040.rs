//! Unit, round-trip, planted-bad-witness, refinement, and end-to-end dogfood tests for the
//! 2040 verification foundation (`proof_db`, `unsafe_prove`, `codedb`).
//!
//! Each test uses [`BrandedAlloc::scope`] with a [`Counting`] allocator and checks for leaks
//! when the scope ends.

#![blaze::sans_io]

use blaze_own::testing::{Counting, TestHeap};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, String as OwnString};

use crate::codedb::{
    AddItemOpts, CodeDb, CodeDbError, CodeDbLimits, HotUnverifiedResult, ItemProofStatus,
    ProofCoverageSummary, SpecChange, UnprovenUnsafeResult,
};
use crate::ir::{FuncArity, IntSort, VerifyError, VerifyIr, VerifyLimits};
use crate::proof_db::{
    BodyDigest, BoundsWitnessData, DigestComponent, InductiveInvariantWitnessData, InsertOutcome,
    ItemId, KernelReject, ObligationDigest, ObligationKind, ProofDb, ProofDbError,
    ProofDbLimits, ProofKernel, ProofKey, ProofObligation, ProofWitness, QueryDigest,
    RefinementWitnessData, SmtUnsatCoreWitnessData, SpecDigest, UnsafeDischargeWitnessData,
    compute_smt_unsat_commitment, rule_bits, witness_tags,
};
use crate::smtlib2::{SmtLogic, emit_smtlib2};
use crate::solver::{ProofDigest, Verdict, prove_pred};
use crate::tests::{some, success};
use crate::unsafe_prove::{
    AxiomReasonDigest, RefinementOutcome, RefinementSpec, UnsafeObligation,
    UnsafeObligationKind, UnsafeProveError, check_refinement,
    write_unproven_diagnostic,
};
use crate::{
    BoundsFailure, BoundsObligation, BoundsDischarge, BoundsScopeDischarge, verify_bounds_hazard,
    verify_bounds_scope,
};

#[track_caller]
fn discharged<T>(result: Result<T, UnsafeProveError>) -> T {
    let Ok(value) = result else { panic!("unsafe proof operation failed") };
    value
}

fn run_leak_checked<R>(f: impl for<'id, 'a> FnOnce(&BrandedAlloc<'id, Alloc<'a>>) -> R) -> R {
    let erased = Erased::new(Counting::new(TestHeap));
    let out = BrandedAlloc::scope(Alloc::of(&erased), |alloc| f(alloc));
    erased.inner().assert_empty();
    out
}

#[test]
fn proof_key_independent_of_callee_body_edits_and_sensitive_to_spec_and_order() {
    let checked = run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let mut env = LinearGuard::new(crate::SpecEnv::new(), |e: crate::SpecEnv<'_>| e.free(alloc));
        let x = ir.add_var("x", IntSort::Nat, alloc)?;
        let arg = ir.var(x, alloc)?;
        let offset = ir.add_func("offset", FuncArity::UNARY, alloc)?;
        let ten = ir.const_int(10, alloc)?;
        env.add_spec_def(&ir, offset, &[x], IntSort::Nat, ten, None, alloc)?;
        let result = ir.app(offset, arg, alloc)?;
        let truth = ir.pred_true(alloc)?;
        let goal = ir.eq(result, ten, alloc)?;
        let a = ir.add_func("callee_a", FuncArity::UNARY, alloc)?;
        let b = ir.add_func("callee_b", FuncArity::UNARY, alloc)?;
        let post = ir.eq(arg, arg, alloc)?;
        let first = env.add_lemma_contract(&ir, a, &[x], truth, post, None, alloc)?;
        let second = env.add_lemma_contract(&ir, b, &[x], truth, truth, None, alloc)?;
        let call_a = ir.proof_call(a, &[arg], truth, post, 1, alloc)?;
        let call_b = ir.proof_call(b, &[arg], truth, truth, 2, alloc)?;
        let body = ir.seq(&[call_a, call_b], alloc)?;
        let caller_body = BodyDigest::from_ir_stmt(&ir, body, alloc)?;
        let caller = ir.make_contract("caller", truth, goal, body, alloc)?;
        let caller_spec = SpecDigest::from_proof_contract(&ir, &[], truth, goal, None)?;
        let y = ir.add_var("y", IntSort::Nat, alloc)?;
        let ordered = SpecDigest::from_proof_contract(&ir, &[x, y], truth, goal, None)?;
        assert_ne!(ordered, SpecDigest::from_proof_contract(&ir, &[y, x], truth, goal, None)?);

        // Use fresh arenas so the same expression handles denote different contents after edits.
        let revision = |lemma_value, spec_value| {
            let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                v.free(alloc);
            });
            let x = ir.add_var("x", IntSort::Nat, alloc)?;
            let xe = ir.var(x, alloc)?;
            let truth = ir.pred_true(alloc)?;
            let post = ir.eq(xe, xe, alloc)?;
            let value = ir.const_int(lemma_value, alloc)?;
            let stmt = ir.assign(x, value, alloc)?;
            let implementation = BodyDigest::from_ir_stmt(&ir, stmt, alloc)?;
            let contract = SpecDigest::from_proof_contract(&ir, &[x], truth, post, None)?;
            assert!(contract != SpecDigest::from_proof_contract(&ir, &[x], truth, post, Some(xe))?);
            let def = crate::spec::SpecDef {
                symbol: ir.add_func("offset", FuncArity::UNARY, alloc)?,
                params_start: 0,
                params_len: 1,
                result_sort: IntSort::Nat,
                body: ir.const_int(spec_value, alloc)?,
                decreases: None,
                definition_digest: SpecDigest([0; 32]),
            };
            let unfolded = SpecDigest::from_spec_def(&ir, def, &[x])?;
            Ok::<_, VerifyError>((implementation, contract, unfolded))
        };
        let (body_a, callee_a_spec, unfolded) = revision(1, 10)?;
        let (body_b, same_contract, same_definition) = revision(2, 10)?;
        let (_, unchanged_contract, changed_definition) = revision(1, 11)?;
        assert!(body_a != body_b);
        assert_eq!(callee_a_spec, first.contract_digest);
        let callee_b_spec = second.contract_digest;
        let key = |first, second, definition| {
            ProofKey::derive(caller_body, caller_spec, &[first, second], &[definition])
        };
        let key_v1 = key(callee_a_spec, callee_b_spec, unfolded);
        let key_v2 = key(same_contract, callee_b_spec, same_definition);
        let key_v3 = key(unchanged_contract, callee_b_spec, changed_definition);
        assert!(key_v1 == key_v2, "unchanged callee specs must yield identical ProofKey");
        assert!(key_v1 != ProofKey::derive(
            caller_body, caller_spec, &[callee_a_spec], &[callee_b_spec, unfolded],
        ));

        // Changing callee order changes ProofKey.
        let key_swapped = key(callee_b_spec, callee_a_spec, unfolded);
        assert!(key_v1 != key_swapped, "callee spec order must be covered by ProofKey");

        // Changing a callee's ensures spec changes ProofKey.
        let callee_a_spec_v2 = SpecDigest::from_bytes(b"callee_a: ensures(ret == x + 2)");
        let key_spec_changed = key(callee_a_spec_v2, callee_b_spec, unfolded);
        assert!(key_v1 != key_spec_changed, "callee spec change must invalidate ProofKey");

        // Changing caller's own body changes ProofKey.
        let caller_body_v2 = BodyDigest::from_bytes(b"fn caller(x) { callee_a(callee_b(x)) + 0 }");
        let key_body_changed =
            ProofKey::derive(caller_body_v2, caller_spec, &[callee_a_spec, callee_b_spec], &[unfolded]);
        assert!(key_v1 != key_body_changed, "caller body change must invalidate ProofKey");

        let budget = crate::ProveBudget::DEFAULT;
        let standalone = crate::prove_pred_with_specs(&mut ir, goal, &env, budget, alloc)?;
        let proved = standalone.verdict.is_proved();
        let rejected = ProofKernel::check_contract(caller_body, &[], &standalone);
        standalone.free(alloc);
        assert!(proved);
        assert!(matches!(rejected, Err(KernelReject::MissingSolverProof)));
        let verified = crate::verify_contract_with_specs(&mut ir, &caller, &env, budget, alloc)?;
        let certificate = ProofKernel::check_contract(
            caller_body, &[callee_a_spec, callee_b_spec], &verified,
        );
        verified.free(alloc);
        let Ok(cert) = certificate else {
            return Ok(false);
        };
        assert_eq!(cert.witness_kind_tag(), witness_tags::CONTRACT);
        assert_eq!(cert.proof_key(), key_v1);

        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| {
            d.free(alloc);
        });
        assert!(db.insert(cert, alloc) == Ok(InsertOutcome::Inserted));
        assert!(db.get(key_v2) == Some(cert));
        assert!(db.get(key_v3).is_none(), "unfolded body edit must invalidate the caller");
        assert!(db.get(key_spec_changed).is_none());
        Ok::<_, VerifyError>(true)
    });
    assert_eq!(checked, Ok(true));
}

#[test]
fn proof_kernel_accepts_all_five_witness_kinds_and_rejects_planted_bad_witnesses() {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let x = success(ir.add_var("x", IntSort::Nat, alloc));
        let n = success(ir.add_var("n", IntSort::Nat, alloc));
        let zero = success(ir.const_int(0, alloc));
        let one = success(ir.const_int(1, alloc));
        let xe = success(ir.var(x, alloc));
        let ne = success(ir.var(n, alloc));

        // Three distinct real solver proofs for inductive base/step/exit & unsafe discharge.
        let p_base = success(ir.le(zero, xe, alloc));
        let p_step_lhs = success(ir.lt(xe, ne, alloc));
        let x_plus_1 = success(ir.add(xe, one, alloc));
        let p_step_rhs = success(ir.le(x_plus_1, ne, alloc));
        let p_step = success(ir.implies(p_step_lhs, p_step_rhs, alloc));
        let p_exit_lhs = success(ir.eq(xe, ne, alloc));
        let p_exit_rhs = success(ir.le(ne, xe, alloc));
        let p_exit = success(ir.implies(p_exit_lhs, p_exit_rhs, alloc));

        let [base, step, exit] = [p_base, p_step, p_exit].map(|goal| {
            let verdict = prove_pred(&ir, goal, alloc);
            let proof = verdict.proof().copied();
            verdict.free(alloc);
            proof
        });
        let base_proof = base.unwrap_or_else(|| panic!("base must prove"));
        let step_proof = step.unwrap_or_else(|| panic!("step must prove"));
        let exit_proof = exit.unwrap_or_else(|| panic!("exit must prove"));

        let pk1 = ProofKey::derive(
            BodyDigest::from_bytes(b"k1"),
            SpecDigest::from_bytes(b"s1"),
            &[],
            &[],
        );
        let pk_other = ProofKey::derive(
            BodyDigest::from_bytes(b"k_other"),
            SpecDigest::from_bytes(b"s1"),
            &[],
            &[],
        );

        // 1. BoundsWitness: valid + planted bad bounds.
        let bounds_ob = ProofObligation {
            proof_key: pk1,
            kind: ObligationKind::Bounds {
                index_min: 0,
                index_max: 15,
                len_min: 16,
                required_solver_digest: Some(base_proof.digest()),
            },
        };
        let bounds_ok = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pk1,
            proven_lower: 0,
            proven_upper: 15,
            proven_len_min: 16,
            solver_proof: Some(base_proof),
        });
        let cert_bounds = match ProofKernel::check_witness(&bounds_ob, &bounds_ok) {
            Ok(c) => c,
            Err(_) => panic!("valid BoundsWitness must pass"),
        };
        assert_eq!(cert_bounds.witness_kind_tag(), witness_tags::BOUNDS);
        assert_eq!(
            cert_bounds.checked_rules_mask(),
            rule_bits::BOUNDS_LOWER | rule_bits::BOUNDS_UPPER | rule_bits::BOUNDS_SOLVER
        );

        // Planted bad: off-by-one upper == len_min.
        let bounds_off_by_one = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pk1,
            proven_lower: 0,
            proven_upper: 16,
            proven_len_min: 16,
            solver_proof: Some(base_proof),
        });
        assert!(
            ProofKernel::check_witness(&bounds_ob, &bounds_off_by_one)
                == Err(KernelReject::UpperBoundNotBelowLen {
                    proven_upper: 16,
                    proven_len_min: 16,
                })
        );

        // Planted bad: negative lower bound.
        let bounds_neg = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pk1,
            proven_lower: -1,
            proven_upper: 15,
            proven_len_min: 16,
            solver_proof: Some(base_proof),
        });
        assert!(
            ProofKernel::check_witness(&bounds_ob, &bounds_neg)
                == Err(KernelReject::LowerBoundNegative { proven_lower: -1 })
        );

        // Planted bad: missing required solver proof.
        let bounds_no_solver = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pk1,
            proven_lower: 0,
            proven_upper: 15,
            proven_len_min: 16,
            solver_proof: None,
        });
        assert!(
            ProofKernel::check_witness(&bounds_ob, &bounds_no_solver)
                == Err(KernelReject::MissingSolverProof)
        );

        // Planted bad: mismatched ProofKey.
        let bounds_wrong_key = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pk_other,
            proven_lower: 0,
            proven_upper: 15,
            proven_len_min: 16,
            solver_proof: Some(base_proof),
        });
        assert!(
            ProofKernel::check_witness(&bounds_ob, &bounds_wrong_key)
                == Err(KernelReject::ProofKeyMismatch { expected: pk1, got: pk_other })
        );

        // 2. InductiveInvariantWitness: valid + planted swapped step proof.
        let inv_digest = SpecDigest::from_bytes(b"0 <= x && x <= n");
        let ind_ob = ProofObligation {
            proof_key: pk1,
            kind: ObligationKind::InductiveInvariant {
                base_vc_digest: base_proof.digest(),
                step_vc_digest: step_proof.digest(),
                exit_vc_digest: exit_proof.digest(),
                invariant_digest: inv_digest,
            },
        };
        let ind_ok = ProofWitness::InductiveInvariantWitness(InductiveInvariantWitnessData {
            proof_key: pk1,
            base_proof,
            step_proof,
            exit_proof,
            invariant_digest: inv_digest,
        });
        let cert_ind = match ProofKernel::check_witness(&ind_ob, &ind_ok) {
            Ok(c) => c,
            Err(_) => panic!("valid InductiveInvariantWitness must pass"),
        };
        assert_eq!(cert_ind.witness_kind_tag(), witness_tags::INDUCTIVE_INVARIANT);
        assert_eq!(
            cert_ind.checked_rules_mask(),
            rule_bits::INDUCTIVE_BASE | rule_bits::INDUCTIVE_STEP | rule_bits::INDUCTIVE_EXIT
        );

        // Planted bad: drop/swap inductive step proof with base proof!
        let ind_bad_step = ProofWitness::InductiveInvariantWitness(InductiveInvariantWitnessData {
            proof_key: pk1,
            base_proof,
            step_proof: base_proof,
            exit_proof,
            invariant_digest: inv_digest,
        });
        assert!(
            ProofKernel::check_witness(&ind_ob, &ind_bad_step)
                == Err(KernelReject::DigestMismatch { component: DigestComponent::InductiveStep })
        );

        // Planted bad: wrong witness kind for obligation.
        assert!(
            ProofKernel::check_witness(&ind_ob, &bounds_ok)
                == Err(KernelReject::WitnessKindMismatch {
                    expected_tag: witness_tags::INDUCTIVE_INVARIANT,
                    got_tag: witness_tags::BOUNDS,
                })
        );

        // 3. RefinementWitness: valid + planted under-covered domain.
        let ref_spec = SpecDigest::from_bytes(b"spec_fn");
        let ref_impl = BodyDigest::from_bytes(b"fast_fn");
        let ref_ob = ProofObligation {
            proof_key: pk1,
            kind: ObligationKind::Refinement {
                spec_digest: ref_spec,
                impl_digest: ref_impl,
                domain_min: 0,
                domain_max: 255,
                required_equivalence_digest: step_proof.digest(),
            },
        };
        let ref_ok = ProofWitness::RefinementWitness(RefinementWitnessData {
            proof_key: pk1,
            spec_digest: ref_spec,
            impl_digest: ref_impl,
            verified_min: 0,
            verified_max: 255,
            checked_points: 256,
            equivalence_proof: step_proof,
        });
        assert!(ProofKernel::check_witness(&ref_ob, &ref_ok).is_ok());
        let ProofWitness::RefinementWitness(valid) = ref_ok else { unreachable!() };
        let short = ProofWitness::RefinementWitness(RefinementWitnessData {
            checked_points: 255,
            ..valid
        });
        assert_eq!(
            ProofKernel::check_witness(&ref_ob, &short),
            Err(KernelReject::InsufficientRefinementPoints { checked: 255 })
        );
        let swapped = ProofWitness::RefinementWitness(RefinementWitnessData {
            equivalence_proof: base_proof,
            ..valid
        });
        assert_eq!(
            ProofKernel::check_witness(&ref_ob, &swapped),
            Err(KernelReject::DigestMismatch { component: DigestComponent::RefinementEquivalence })
        );

        let ref_narrow = ProofWitness::RefinementWitness(RefinementWitnessData {
            proof_key: pk1,
            spec_digest: ref_spec,
            impl_digest: ref_impl,
            verified_min: 0,
            verified_max: 127,
            checked_points: 128,
            equivalence_proof: step_proof,
        });
        assert!(
            ProofKernel::check_witness(&ref_ob, &ref_narrow)
                == Err(KernelReject::DomainNotCovered {
                    required_min: 0,
                    required_max: 255,
                    covered_min: 0,
                    covered_max: 127,
                })
        );

        // 4. UnsafeDischargeWitness: valid + planted missing rule bit.
        let ob_digest = ObligationDigest::from_bytes(b"ptr_in_bounds@offset42");
        let unsafe_ob = ProofObligation {
            proof_key: pk1,
            kind: ObligationKind::UnsafeDischarge {
                obligation_digest: ob_digest,
                required_rule_mask: rule_bits::UNSAFE_PTR_BOUNDS | rule_bits::UNSAFE_PTR_ALIGN,
                required_backing_digest: base_proof.digest(),
            },
        };
        let unsafe_ok = ProofWitness::UnsafeDischargeWitness(UnsafeDischargeWitnessData {
            proof_key: pk1,
            obligation_digest: ob_digest,
            discharged_rule_mask: rule_bits::UNSAFE_PTR_BOUNDS | rule_bits::UNSAFE_PTR_ALIGN,
            backing_proof: base_proof,
        });
        assert!(ProofKernel::check_witness(&unsafe_ob, &unsafe_ok).is_ok());
        let ProofWitness::UnsafeDischargeWitness(mut extra) = unsafe_ok else { unreachable!() };
        extra.discharged_rule_mask |= rule_bits::CONTRACT;
        assert!(matches!(
            ProofKernel::check_witness(&unsafe_ob, &ProofWitness::UnsafeDischargeWitness(extra)),
            Err(KernelReject::InvalidRuleMask { .. })
        ));

        let unsafe_partial = ProofWitness::UnsafeDischargeWitness(UnsafeDischargeWitnessData {
            proof_key: pk1,
            obligation_digest: ob_digest,
            discharged_rule_mask: rule_bits::UNSAFE_PTR_BOUNDS,
            backing_proof: base_proof,
        });
        assert!(
            ProofKernel::check_witness(&unsafe_ob, &unsafe_partial)
                == Err(KernelReject::InvalidRuleMask {
                    required: rule_bits::UNSAFE_PTR_BOUNDS | rule_bits::UNSAFE_PTR_ALIGN,
                    provided: rule_bits::UNSAFE_PTR_BOUNDS,
                })
        );

        // 5. SmtUnsatCoreWitness: real SMT-LIB2 emitted query + planted tampered commitment.
        let mut smt_text = OwnString::new_in(*alloc.alloc());
        let smt_bytes =
            success(emit_smtlib2(&ir, p_step, "step_vc", None, SmtLogic::QfLia, &mut smt_text, *alloc.alloc()));
        assert!(smt_bytes > 0);
        let q_digest = QueryDigest::from_smtlib2(smt_text.as_bytes());
        let core_digest = *ProofDigest(blaze_blake3::hash(b"unsat-core-clause-1-2")).as_bytes();
        let commitment =
            compute_smt_unsat_commitment(q_digest, SmtLogic::QfLia, 2, core_digest);

        let smt_ob = ProofObligation {
            proof_key: pk1,
            kind: ObligationKind::SmtUnsatCore {
                query_digest: q_digest,
                logic: SmtLogic::QfLia,
                min_core_clauses: 2,
            },
        };
        let smt_ok = ProofWitness::SmtUnsatCoreWitness(SmtUnsatCoreWitnessData {
            proof_key: pk1,
            query_digest: q_digest,
            logic: SmtLogic::QfLia,
            core_clause_count: 2,
            unsat_core_digest: core_digest,
            contradiction_commitment: commitment,
        });
        assert!(ProofKernel::check_witness(&smt_ob, &smt_ok) == Err(KernelReject::MissingSolverProof));

        // Planted bad: tampered commitment byte.
        let mut bad_commit = commitment;
        *some(bad_commit.first_mut()) ^= 0xFF;
        let smt_tampered = ProofWitness::SmtUnsatCoreWitness(SmtUnsatCoreWitnessData {
            proof_key: pk1,
            query_digest: q_digest,
            logic: SmtLogic::QfLia,
            core_clause_count: 2,
            unsat_core_digest: core_digest,
            contradiction_commitment: bad_commit,
        });
        assert!(
            ProofKernel::check_witness(&smt_ob, &smt_tampered)
                == Err(KernelReject::DigestMismatch { component: DigestComponent::SmtCommitment })
        );

        // Planted bad: wrong logic.
        let smt_wrong_logic = ProofWitness::SmtUnsatCoreWitness(SmtUnsatCoreWitnessData {
            proof_key: pk1,
            query_digest: q_digest,
            logic: SmtLogic::QfBv64,
            core_clause_count: 2,
            unsat_core_digest: core_digest,
            contradiction_commitment: commitment,
        });
        assert!(
            ProofKernel::check_witness(&smt_ob, &smt_wrong_logic)
                == Err(KernelReject::SmtLogicMismatch {
                    expected: SmtLogic::QfLia,
                    got: SmtLogic::QfBv64,
                })
        );
    });
}

#[test]
fn proof_db_bounded_capacity_conflict_refusal_and_round_trip_serialization() {
    run_leak_checked(|alloc| {
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SMALLEST), |d: ProofDb<'_>| {
            d.free(alloc);
        });

        // Build 5 distinct valid certificates; SMALLEST allows 4.
        let [c0, c1, c2, c3, c4] = [0_u8, 1, 2, 3, 4].map(|i| {
            let tag = [i];
            let key = ProofKey::derive(BodyDigest::from_bytes(&tag), SpecDigest::from_bytes(b"s"), &[], &[]);
            let ob = ProofObligation {
                proof_key: key,
                kind: ObligationKind::Bounds {
                    index_min: 0,
                    index_max: i128::from(i),
                    len_min: i128::from(i) + 1,
                    required_solver_digest: None,
                },
            };
            let w = ProofWitness::BoundsWitness(BoundsWitnessData {
                proof_key: key,
                proven_lower: 0,
                proven_upper: i128::from(i),
                proven_len_min: i128::from(i) + 1,
                solver_proof: None,
            });
            match ProofKernel::check_witness(&ob, &w) {
                Ok(c) => c,
                Err(_) => panic!("bounds witness must pass"),
            }
        });

        assert!(db.insert(c2, alloc) == Ok(InsertOutcome::Inserted));
        assert!(db.insert(c0, alloc) == Ok(InsertOutcome::Inserted));
        assert!(db.insert(c3, alloc) == Ok(InsertOutcome::Inserted));
        assert!(db.insert(c1, alloc) == Ok(InsertOutcome::Inserted));
        // Duplicate identical cert is idempotent.
        assert!(db.insert(c0, alloc) == Ok(InsertOutcome::AlreadyCached));

        // 5th distinct key hits capacity limit loudly (Rule 18).
        assert!(
            db.insert(c4, alloc) == Err(ProofDbError::CapacityExceeded { count: 4, limit: 4 })
        );

        // Conflicting cert under the SAME ProofKey is refused loudly (Rule 21)!
        let ob_conflict = ProofObligation {
            proof_key: c0.proof_key(),
            kind: ObligationKind::Bounds {
                index_min: 0,
                index_max: 0,
                len_min: 99,
                required_solver_digest: None,
            },
        };
        let w_conflict = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: c0.proof_key(),
            proven_lower: 0,
            proven_upper: 0,
            proven_len_min: 99,
            solver_proof: None,
        });
        let c0_different = match ProofKernel::check_witness(&ob_conflict, &w_conflict) {
            Ok(c) => c,
            Err(_) => panic!("alternate witness must pass kernel"),
        };
        assert!(c0_different.cert_digest() != c0.cert_digest());
        assert!(
            db.insert(c0_different, alloc)
                == Err(ProofDbError::ConflictingCertForKey {
                    key: c0.proof_key(),
                    existing: c0.cert_digest(),
                    incoming: c0_different.cert_digest(),
                })
        );

        // Round-trip encode -> decode (Rule 26).
        let mut encoded = LinearGuard::new(CompactVec::new(), |v: CompactVec<u8>| {
            v.drop_with(*alloc.alloc());
        });
        let written = with alloc = *alloc.alloc() { db.encode(&mut encoded) }
            .unwrap_or_else(|_| panic!("proof database encoding failed"));
        assert_eq!(written, encoded.len());

        let mut decoded = LinearGuard::new(
            match ProofDb::decode(encoded.as_slice(), ProofDbLimits::SMALLEST, alloc) {
                Ok(d) => d,
                Err(_) => panic!("decode must succeed"),
            },
            |d: ProofDb<'_>| d.free(alloc),
        );
        assert_eq!(decoded.len(), 4);
        assert!(decoded.entries().is_empty());
        for cert in [c0, c1, c2, c3] {
            assert!(decoded.get(cert.proof_key()).is_none());
            assert!(decoded.insert(cert, alloc) == Ok(InsertOutcome::Inserted));
        }
        assert_eq!(decoded.entries().len(), 4);
        assert!(decoded.get(c0.proof_key()) == Some(c0));
        assert!(decoded.get(c1.proof_key()) == Some(c1));
        assert!(decoded.get(c2.proof_key()) == Some(c2));
        assert!(decoded.get(c3.proof_key()) == Some(c3));

        // Re-encoding decoded DB produces byte-for-byte identical output (Rule 25).
        let mut re_encoded = LinearGuard::new(CompactVec::new(), |v: CompactVec<u8>| {
            v.drop_with(*alloc.alloc());
        });
        with alloc = *alloc.alloc() { decoded.encode(&mut re_encoded) }
            .unwrap_or_else(|_| panic!("proof database encoding failed"));
        assert_eq!(encoded.as_slice(), re_encoded.as_slice());

        // Flipping a payload byte triggers ChecksumMismatch loudly!
        let mut corrupted = LinearGuard::new(CompactVec::new(), |v: CompactVec<u8>| {
            v.drop_with(*alloc.alloc());
        });
        with alloc = *alloc.alloc() { corrupted.extend_from_slice(encoded.as_slice()); }
        *some(corrupted.as_mut_slice().get_mut(20)) ^= 0x01;
        match ProofDb::decode(corrupted.as_slice(), ProofDbLimits::SMALLEST, alloc) {
            Ok(d) => {
                d.free(alloc);
                panic!("corrupted payload must fail checksum");
            }
            Err(ProofDbError::ChecksumMismatch) => {}
            Err(_) => panic!("expected ChecksumMismatch for flipped payload bit"),
        }

        // Corrupting magic triggers InvalidMagic!
        *some(corrupted.as_mut_slice().first_mut()) = b'X';
        match ProofDb::decode(corrupted.as_slice(), ProofDbLimits::SMALLEST, alloc) {
            Ok(d) => {
                d.free(alloc);
                panic!("corrupted magic must fail");
            }
            Err(ProofDbError::InvalidMagic) => {}
            Err(_) => panic!("expected InvalidMagic for corrupted header"),
        }
    });
}

#[test]
fn refinement_checker_proves_equivalent_kernel_and_catches_buggy_divergence_with_counterexample() {
    run_leak_checked(|alloc| {
        // Pure reference spec: `spec_hash(x) = (x + 17) + (x + 17)` for `0 <= x <= 255`.
        // Imperative fast kernel: `t = x + 17; out = t + t;` -> PROVED!
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                    v.free(alloc);
                });
            let x = success(ir.add_var("x", IntSort::I64, alloc));
            let t = success(ir.add_var("t", IntSort::I64, alloc));
            let out = success(ir.add_var("out", IntSort::I64, alloc));

            let xe = success(ir.var(x, alloc));
            let te = success(ir.var(t, alloc));
            let c17 = success(ir.const_int(17, alloc));
            let x_plus_17 = success(ir.add(xe, c17, alloc));
            let spec_out = success(ir.add(x_plus_17, x_plus_17, alloc));

            let s1 = success(ir.assign(t, x_plus_17, alloc));
            let t_plus_t = success(ir.add(te, te, alloc));
            let s2 = success(ir.assign(out, t_plus_t, alloc));
            let body = success(ir.seq(&[s1, s2], alloc));

            let pre = success(ir.pred_true(alloc));
            let spec_d = SpecDigest::from_bytes(b"spec_hash(x) = (x+17)+(x+17)");
            let impl_d = success(BodyDigest::from_ir_stmt(&ir, body, alloc));
            let pk = ProofKey::derive(impl_d, spec_d, &[], &[]);

            let rspec = RefinementSpec {
                spec_item: ItemId(0),
                spec_digest: spec_d,
                impl_item: ItemId(1),
                impl_digest: impl_d,
                proof_key: pk,
                precondition: pre,
                domain_var: x,
                domain_min: 0,
                domain_max: 255,
                spec_output: spec_out,
                impl_output_var: out,
                impl_body: body,
            };

            let outcome = LinearGuard::new(
                match check_refinement(&mut ir, &rspec, alloc) {
                    Ok(o) => o,
                    Err(_) => panic!("refinement check must not error"),
                },
                |o: RefinementOutcome<'_>| o.free(alloc),
            );
            assert!(outcome.is_refined(), "equivalent imperative kernel must refine spec");
            let cert = outcome.cert().unwrap_or_else(|| panic!("Refined outcome must carry ProofCert"));
            assert!(cert.proof_key() == pk);
            assert_eq!(
                cert.checked_rules_mask(),
                rule_bits::REFINEMENT_DOMAIN | rule_bits::REFINEMENT_EQUIV
            );
        }

        // Buggy SIMD kernel: diverges on `x >= 128` (`out = t + t + 1`) -> Mismatch with concrete
        // counterexample `x in 128..=255`!
        {
            let mut ir =
                LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                    v.free(alloc);
                });
            let x = success(ir.add_var("x", IntSort::I64, alloc));
            let t = success(ir.add_var("t", IntSort::I64, alloc));
            let out = success(ir.add_var("out", IntSort::I64, alloc));

            let xe = success(ir.var(x, alloc));
            let te = success(ir.var(t, alloc));
            let c1 = success(ir.const_int(1, alloc));
            let c17 = success(ir.const_int(17, alloc));
            let c128 = success(ir.const_int(128, alloc));
            let x_plus_17 = success(ir.add(xe, c17, alloc));
            let spec_out = success(ir.add(x_plus_17, x_plus_17, alloc));

            let s1 = success(ir.assign(t, x_plus_17, alloc));
            let cond = success(ir.ge(xe, c128, alloc));
            let t_plus_t = success(ir.add(te, te, alloc));
            let buggy_val = success(ir.add(t_plus_t, c1, alloc));
            let s_buggy = success(ir.assign(out, buggy_val, alloc));
            let s_good = success(ir.assign(out, t_plus_t, alloc));
            let branch = success(ir.if_stmt(cond, s_buggy, s_good, alloc));
            let body = success(ir.seq(&[s1, branch], alloc));

            let pre = success(ir.pred_true(alloc));
            let spec_d = SpecDigest::from_bytes(b"spec_hash(x) = (x+17)+(x+17)");
            let impl_d = success(BodyDigest::from_ir_stmt(&ir, body, alloc));
            let pk = ProofKey::derive(impl_d, spec_d, &[], &[]);

            let rspec = RefinementSpec {
                spec_item: ItemId(0),
                spec_digest: spec_d,
                impl_item: ItemId(1),
                impl_digest: impl_d,
                proof_key: pk,
                precondition: pre,
                domain_var: x,
                domain_min: 0,
                domain_max: 255,
                spec_output: spec_out,
                impl_output_var: out,
                impl_body: body,
            };

            let outcome = LinearGuard::new(
                match check_refinement(&mut ir, &rspec, alloc) {
                    Ok(o) => o,
                    Err(_) => panic!("refinement check must not error"),
                },
                |o: RefinementOutcome<'_>| o.free(alloc),
            );
            assert!(outcome.is_mismatch(), "buggy fast_hash must produce concrete counterexample");
            if let RefinementOutcome::Mismatch { counterexample } = &*outcome {
                let x_val = counterexample
                    .model
                    .var_value(x)
                    .unwrap_or_else(|| panic!("counterexample model must bind x"));
                assert!(
                    (128..=255).contains(&x_val),
                    "counterexample x={x_val} must lie in buggy region 128..=255"
                );
            }
        }
    });
}

#[test]
fn dogfood_blaze_subsystem_codedb_queries_proof_cache_and_unsafe_discharge() {
    let checked = run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |x: VerifyIr<'_>| {
            x.free(alloc);
        });
        let mut proof_db =
            LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| d.free(alloc));
        let mut code_db =
            LinearGuard::new(CodeDb::new(CodeDbLimits::SHIPPED), |d: CodeDb<'_>| d.free(alloc));

        // 1. Pure functional `spec_hash`: `ensures(ret == (x + 3) + (x + 3))`.
        let x = success(ir.add_var("x", IntSort::I64, alloc));
        let t = success(ir.add_var("t", IntSort::I64, alloc));
        let out = success(ir.add_var("out", IntSort::I64, alloc));
        let xe = success(ir.var(x, alloc));
        let te = success(ir.var(t, alloc));
        let c3 = success(ir.const_int(3, alloc));
        let x_plus_3 = success(ir.add(xe, c3, alloc));
        let spec_hash_expr = success(ir.add(x_plus_3, x_plus_3, alloc));

        let spec_hash_body = BodyDigest::from_bytes(b"pub fn spec_hash(x: i64) -> i64 { (x + 3) + (x + 3) }");
        let spec_hash_spec = SpecDigest::from_bytes(b"requires(0 <= x <= 1024) ensures(ret == (x + 3) + (x + 3))");
        let spec_hash_pk = ProofKey::derive(spec_hash_body, spec_hash_spec, &[], &[]);
        let spec_hash_ob = ProofObligation {
            proof_key: spec_hash_pk,
            kind: ObligationKind::Bounds {
                index_min: 0,
                index_max: 1024,
                len_min: 2048,
                required_solver_digest: None,
            },
        };
        let spec_hash_w = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: spec_hash_pk,
            proven_lower: 0,
            proven_upper: 1024,
            proven_len_min: 2048,
            solver_proof: None,
        });
        let spec_hash_cert = match ProofKernel::check_witness(&spec_hash_ob, &spec_hash_w) {
            Ok(c) => c,
            Err(_) => panic!("spec_hash proof must verify"),
        };
        assert!(proof_db.insert(spec_hash_cert, alloc) == Ok(InsertOutcome::Inserted));

        let id_spec_hash = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_hash::spec_hash",
                    body_digest: spec_hash_body,
                    spec_digest: spec_hash_spec,
                    is_pure: true,
                    self_cpu_ns: 12_000,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;

        // 2. Imperative `fast_hash` refining `spec_hash`.
        let s1 = success(ir.assign(t, x_plus_3, alloc));
        let t_plus_t = success(ir.add(te, te, alloc));
        let s2 = success(ir.assign(out, t_plus_t, alloc));
        let fast_body_stmt = success(ir.seq(&[s1, s2], alloc));
        let fast_body_digest = success(BodyDigest::from_ir_stmt(&ir, fast_body_stmt, alloc));
        let fast_spec_digest = spec_hash_spec;

        let id_fast_hash = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_hash::fast_hash",
                    body_digest: fast_body_digest,
                    spec_digest: fast_spec_digest,
                    is_pure: false,
                    self_cpu_ns: 850_000,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;

        let fast_pk = code_db.compute_item_proof_key(id_fast_hash, &[], alloc)?;
        let pre_true = success(ir.pred_true(alloc));
        let ref_spec = RefinementSpec {
            spec_item: id_spec_hash,
            spec_digest: spec_hash_spec,
            impl_item: id_fast_hash,
            impl_digest: fast_body_digest,
            proof_key: fast_pk,
            precondition: pre_true,
            domain_var: x,
            domain_min: 0,
            domain_max: 1024,
            spec_output: spec_hash_expr,
            impl_output_var: out,
            impl_body: fast_body_stmt,
        };
        let ref_out = discharged(check_refinement(&mut ir, &ref_spec, alloc));
        let fast_cert = ref_out.cert();
        ref_out.free(alloc);
        let fast_cert = fast_cert.unwrap_or_else(|| panic!("fast_hash must refine spec_hash"));
        assert!(proof_db.insert(fast_cert, alloc) == Ok(InsertOutcome::Inserted));
        assert!(code_db.attach_proof_cert(id_fast_hash, fast_cert, fast_pk).is_ok());

        // 3. `unsafe` slice indexer `slice_get_unchecked`, initially Unproven, then discharged by
        //    `BoundsWitness`!
        let idx = success(ir.add_var("idx", IntSort::Range { min: 0, max: 31 }, alloc));
        let len = success(ir.add_var("len", IntSort::Range { min: 32, max: 1024 }, alloc));
        let idx_e = success(ir.var(idx, alloc));
        let len_e = success(ir.var(len, alloc));
        let zero = success(ir.const_int(0, alloc));
        let ge0 = success(ir.le(zero, idx_e, alloc));
        let lt_len = success(ir.lt(idx_e, len_e, alloc));
        let bounds_pre = success(ir.and(ge0, lt_len, alloc));

        let slice_ob_init = UnsafeObligation::new(
            ItemId(0),
            48,
            UnsafeObligationKind::PtrInBounds,
            bounds_pre,
        );
        let slice_body = BodyDigest::from_bytes(b"unsafe { *ptr.add(idx) }");
        let slice_spec = SpecDigest::from_bytes(b"requires(0 <= idx < len)");
        let id_slice_get = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_slice::get_unchecked",
                    body_digest: slice_body,
                    spec_digest: slice_spec,
                    is_pure: false,
                    self_cpu_ns: 300_000,
                    unsafe_obligations: &[slice_ob_init],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;

        // 4. Unproven `unsafe` FFI wrapper `ffi_sys_mmap_raw`.
        let ptr_v = success(ir.add_var("ptr", IntSort::Int, alloc));
        let ptr_e = success(ir.var(ptr_v, alloc));
        let ptr_non_null = success(ir.ne(ptr_e, zero, alloc));
        let ffi_ob = UnsafeObligation::new(
            ItemId(0),
            120,
            UnsafeObligationKind::PtrNonNull,
            ptr_non_null,
        );
        let id_ffi = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_sys::ffi_mmap_raw",
                    body_digest: BodyDigest::from_bytes(b"unsafe { raw_mmap(ptr) }"),
                    spec_digest: SpecDigest::from_bytes(b"ffi_mmap_raw"),
                    is_pure: false,
                    self_cpu_ns: 4_200_000,
                    unsafe_obligations: &[ffi_ob],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;

        // 5. Trusted axiom item `arch_barrier`.
        let axiom_digest = AxiomReasonDigest::from_reason("ARM64 DMB ISH hardware contract");
        let id_axiom = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_sys::arch_barrier",
                    body_digest: BodyDigest::from_bytes(b"dmb ish"),
                    spec_digest: SpecDigest::from_bytes(b"memory_barrier"),
                    is_pure: false,
                    self_cpu_ns: 50_000,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::TrustedAxiom { reason_digest: axiom_digest },
                },
                alloc,
            )?;

        // 6. Top-level caller `pipeline_run` -> calls `fast_hash` and `slice_get_unchecked`,
        //    and `cli_entry` -> calls `pipeline_run` (transitive caller!).
        let id_pipeline = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_engine::pipeline_run",
                    body_digest: BodyDigest::from_bytes(b"fast_hash(slice_get_unchecked(i))"),
                    spec_digest: SpecDigest::from_bytes(b"pipeline_run_spec"),
                    is_pure: false,
                    self_cpu_ns: 1_500_000,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;
        let id_cli = code_db
            .add_item(
                AddItemOpts {
                    name: "blaze_cli::entry",
                    body_digest: BodyDigest::from_bytes(b"pipeline_run()"),
                    spec_digest: SpecDigest::from_bytes(b"cli_entry_spec"),
                    is_pure: false,
                    self_cpu_ns: 200_000,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            )?;

        assert!(code_db.add_call_edge(id_pipeline, id_fast_hash, alloc).is_ok());
        assert!(code_db.add_call_edge(id_pipeline, id_slice_get, alloc).is_ok());
        assert!(code_db.add_call_edge(id_cli, id_pipeline, alloc).is_ok());

        // Before discharging `slice_get_unchecked`: 2 unproven unsafe items (`slice_get` + `ffi`).
        let cov_before = code_db.query_proof_coverage();
        assert!(
            cov_before
                == ProofCoverageSummary {
                    total_items: 7,
                    proved: 1,
                    unproven_unsafe: 2,
                    trusted_axioms: 1,
                }
        );

        // Discharge `slice_get_unchecked` with `BoundsWitness` + solver proof via `ProofKernel`!
        let slice_pk = code_db.compute_item_proof_key(id_slice_get, &[], alloc)?;
        let slice_bounds_verdict = prove_pred(&ir, bounds_pre, alloc);
        let slice_solver_proof = slice_bounds_verdict.proof().copied();
        slice_bounds_verdict.free(alloc);
        let slice_solver_proof = slice_solver_proof
            .unwrap_or_else(|| panic!("0 <= idx <= 31 && 32 <= len must prove bounds"));
        let slice_proof_ob = ProofObligation {
            proof_key: slice_pk,
            kind: ObligationKind::Bounds {
                index_min: 0,
                index_max: 31,
                len_min: 32,
                required_solver_digest: Some(slice_solver_proof.digest()),
            },
        };
        let slice_witness = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: slice_pk,
            proven_lower: 0,
            proven_upper: 31,
            proven_len_min: 32,
            solver_proof: Some(slice_solver_proof),
        });

        let slice_cert = {
            let obs = code_db.item_obligations_mut(id_slice_get)?;
            let obligation = some(obs.first_mut());
            discharged(obligation.discharge_with_witness(&ir, &slice_proof_ob, &slice_witness))
        };
        let mut unrelated = UnsafeObligation::new(
            id_slice_get, 48, UnsafeObligationKind::PtrInBounds, ge0,
        );
        assert!(matches!(
            unrelated.discharge_with_witness(&ir, &slice_proof_ob, &slice_witness),
            Err(UnsafeProveError::KernelRejected(KernelReject::DigestMismatch {
                component: DigestComponent::BoundsSolver,
            }))
        ));
        assert!(unrelated.status.is_unproven());
        assert!(proof_db.insert(slice_cert, alloc) == Ok(InsertOutcome::Inserted));
        assert!(code_db.attach_proof_cert(id_slice_get, slice_cert, slice_pk).is_ok());

        // Also test `prove_and_discharge` directly on a standalone `UnsafeObligation`.
        let mut standalone_ob =
            UnsafeObligation::new(id_slice_get, 48, UnsafeObligationKind::PtrInBounds, bounds_pre);
        let standalone_out = discharged(standalone_ob.prove_and_discharge(&ir, slice_pk, alloc));
        let has_cert = standalone_out.cert().is_some();
        standalone_out.free(alloc);
        assert!(has_cert);
        assert!(standalone_ob.status.is_proved());
        // Empty axiom reason must be refused loudly.
        assert!(
            standalone_ob.mark_trusted_axiom("") == Err(UnsafeProveError::EmptyAxiomReason)
        );

        // Query unproven unsafe: ONLY `ffi_mmap_raw` remains!
        let unproven = LinearGuard::new(
            code_db.query_unproven_unsafe(alloc)?,
            |r: UnprovenUnsafeResult<'_>| r.free(alloc),
        );
        assert_eq!(unproven.len(), 1);
        let hit = some(unproven.hits().first());
        assert!(hit.item_id == id_ffi);
        assert!(hit.obligation.kind == UnsafeObligationKind::PtrNonNull);

        // Check the exact guidance for the outstanding obligation.
        let mut diag = LinearGuard::new(CompactVec::new(), |v: CompactVec<u8>| {
            v.drop_with(*alloc.alloc());
        });
        let ffi_rec = code_db.item(id_ffi)?;
        let emitted = with alloc = *alloc.alloc() {
            write_unproven_diagnostic(
                &hit.obligation,
                code_db.item_name(&ffi_rec),
                &mut diag,
            )
        }.unwrap_or_else(|_| panic!("writing proof diagnostic failed"));
        assert!(emitted);
        let diag_str = success(core::str::from_utf8(diag.as_slice()));
        assert!(diag_str.starts_with("unproven unsafe obligation: blaze_sys::ffi_mmap_raw (+120): ptr_non_null"));
        assert!(diag_str.ends_with("— discharge with ProofWitness"));

        // Proved obligation emits NO diagnostic.
        let slice_obs = code_db.item_obligations(&code_db.item(id_slice_get)?);
        let emitted_proved = with alloc = *alloc.alloc() {
            write_unproven_diagnostic(some(slice_obs.first()), "blaze_slice::get_unchecked", &mut diag)
        }.unwrap_or_else(|_| panic!("writing proof diagnostic failed"));
        assert!(!emitted_proved);

        // Updated proof coverage: 2 proved (`fast_hash`, `slice_get`), 1 unproven
        // unsafe (`ffi`), 1 trusted axiom (`arch_barrier`).
        let cov_after = code_db.query_proof_coverage();
        assert!(
            cov_after
                == ProofCoverageSummary {
                    total_items: 7,
                    proved: 2,
                    unproven_unsafe: 1,
                    trusted_axioms: 1,
                }
        );
        assert!(code_db.item(id_axiom)?.proof_status.is_trusted_axiom());

        // Incremental ProofKey + `query_spec_impact`:
        // Cache `pipeline_run`'s ProofCert in `proof_db`.
        let pipe_pk_before = code_db.compute_item_proof_key(id_pipeline, &[], alloc)?;
        let opened = code_db.compute_item_proof_key(id_pipeline, &[spec_hash_spec], alloc)?;
        assert_ne!(opened, pipe_pk_before);
        assert_ne!(opened, code_db.compute_item_proof_key(
            id_pipeline, &[SpecDigest::from_bytes(b"changed definition")], alloc,
        )?);
        let pipe_ob = ProofObligation {
            proof_key: pipe_pk_before,
            kind: ObligationKind::Bounds {
                index_min: 0,
                index_max: 0,
                len_min: 1,
                required_solver_digest: None,
            },
        };
        let pipe_w = ProofWitness::BoundsWitness(BoundsWitnessData {
            proof_key: pipe_pk_before,
            proven_lower: 0,
            proven_upper: 0,
            proven_len_min: 1,
            solver_proof: None,
        });
        let pipe_cert = success(ProofKernel::check_witness(&pipe_ob, &pipe_w));
        assert!(proof_db.insert(pipe_cert, alloc) == Ok(InsertOutcome::Inserted));

        // 1) Body-only edit to `fast_hash`: 0 callers affected AND `pipeline_run`'s ProofKey is
        //    100% unchanged and still cached!
        let impact_body = code_db.query_spec_impact(id_fast_hash, SpecChange::BodyOnly, alloc)?;
        let affected = impact_body.len();
        impact_body.free(alloc);
        assert_eq!(affected, 0);

        let new_fast_body = BodyDigest::from_bytes(b"neon_simd_fast_hash_v2");
        assert!(code_db.update_item_body(id_fast_hash, new_fast_body).is_ok());
        let pipe_pk_after_body_edit =
            code_db.compute_item_proof_key(id_pipeline, &[], alloc)?;
        assert!(pipe_pk_after_body_edit == pipe_pk_before);
        assert!(proof_db.get(pipe_pk_after_body_edit) == Some(pipe_cert));

        // 2) Spec edit to `fast_hash`: exact transitive callers `[id_pipeline, id_cli]` affected,
        //    AND `pipeline_run`'s ProofKey changes!
        let impact_spec = code_db
            .query_spec_impact(id_fast_hash, SpecChange::SpecModified, alloc)?;
        let expected_callers = impact_spec.affected_callers() == [id_pipeline, id_cli];
        impact_spec.free(alloc);
        assert!(expected_callers);

        let new_fast_spec = SpecDigest::from_bytes(b"requires(0 <= x <= 2048) ensures(ret >= 0)");
        assert!(code_db.update_item_spec(id_fast_hash, new_fast_spec).is_ok());
        let pipe_pk_after_spec_edit =
            code_db.compute_item_proof_key(id_pipeline, &[], alloc)?;
        assert!(pipe_pk_after_spec_edit != pipe_pk_before);

        // `query_hottest_unverified(3)` joins live `self_cpu_ns` with unverified status:
        // Unverified items are:
        //   - `ffi_mmap_raw` (4_200_000 ns, 1 unproven unsafe)
        //   - `pipeline_run` (1_500_000 ns)
        //   - `fast_hash`    (850_000 ns — invalidated by update_item_spec above!)
        //   - `cli_entry`    (200_000 ns)
        // Proved items (`spec_hash`, `slice_get`) and trusted axiom (`arch_barrier`) are excluded!
        let hottest = LinearGuard::new(
            code_db.query_hottest_unverified(3, alloc)?,
            |r: HotUnverifiedResult<'_>| r.free(alloc),
        );
        let [ffi, pipeline, fast_hash] = hottest.entries() else {
            panic!("expected three hot entries");
        };
        assert!(ffi.item_id == id_ffi);
        assert_eq!(ffi.self_cpu_ns, 4_200_000);
        assert_eq!(ffi.unproven_unsafe_count, 1);
        assert!(pipeline.item_id == id_pipeline);
        assert_eq!(pipeline.self_cpu_ns, 1_500_000);
        assert!(fast_hash.item_id == id_fast_hash);
        assert_eq!(fast_hash.self_cpu_ns, 850_000);

        // A cycle and a second path to the same caller must not duplicate callers or the root.
        assert!(code_db.add_call_edge(id_fast_hash, id_cli, alloc).is_ok());
        assert!(code_db.add_call_edge(id_cli, id_fast_hash, alloc).is_ok());
        let cyclic = code_db.query_spec_impact(id_fast_hash, SpecChange::SpecModified, alloc)
            .unwrap_or_else(|_| panic!("cyclic caller query failed"));
        let expected_callers = cyclic.affected_callers() == [id_pipeline, id_cli];
        cyclic.free(alloc);
        assert!(expected_callers);
        Ok::<_, CodeDbError>(())
    });
    assert!(checked.is_ok());
}

#[test]
fn codedb_orders_callee_contracts_by_symbol_independently_of_registration() {
    let checked = run_leak_checked(|alloc| {
        let caller = AddItemOpts {
            name: "caller",
            body_digest: BodyDigest::from_bytes(b"body"),
            spec_digest: SpecDigest::from_bytes(b"contract"),
            is_pure: true,
            self_cpu_ns: 0,
            unsafe_obligations: &[],
            proof_status: ItemProofStatus::Unverified,
        };
        let a = AddItemOpts { name: "a::f", spec_digest: SpecDigest([2; 32]), ..caller };
        let b = AddItemOpts { name: "a::f", spec_digest: SpecDigest([3; 32]), ..caller };
        let c = AddItemOpts { name: "z::f", spec_digest: SpecDigest([1; 32]), ..caller };
        let expected = ProofKey::derive(
            caller.body_digest, caller.spec_digest, &[a.spec_digest, b.spec_digest, c.spec_digest], &[],
        );
        for order in [[a, b, c], [c, b, a]] {
            let mut db = LinearGuard::new(CodeDb::new(CodeDbLimits::SMALLEST), |d: CodeDb<'_>| {
                d.free(alloc);
            });
            let root = db.add_item(caller, alloc)?;
            for opts in order {
                let callee = db.add_item(opts, alloc)?;
                db.add_call_edge(root, callee, alloc)?;
            }
            assert_eq!(db.compute_item_proof_key(root, &[], alloc)?, expected);
        }
        Ok::<_, CodeDbError>(())
    });
    assert!(checked.is_ok());
}

#[test]
fn codedb_enforces_explicit_capacity_bounds() {
    run_leak_checked(|alloc| {
        let mut db = LinearGuard::new(CodeDb::new(CodeDbLimits::SMALLEST), |d: CodeDb<'_>| {
            d.free(alloc);
        });
        let b = BodyDigest::from_bytes(b"b");
        let s = SpecDigest::from_bytes(b"s");

        let mut i: u32 = 0;
        while i < 4 {
            assert!(
                db.add_item(
                    AddItemOpts {
                        name: "fn_item",
                        body_digest: b,
                        spec_digest: s,
                        is_pure: true,
                        self_cpu_ns: u64::from(i),
                        unsafe_obligations: &[],
                        proof_status: ItemProofStatus::Unverified,
                    },
                    alloc,
                )
                .is_ok()
            );
            i += 1;
        }
        assert!(
            db.add_item(
                AddItemOpts {
                    name: "overflow",
                    body_digest: b,
                    spec_digest: s,
                    is_pure: true,
                    self_cpu_ns: 0,
                    unsafe_obligations: &[],
                    proof_status: ItemProofStatus::Unverified,
                },
                alloc,
            ) == Err(CodeDbError::TooManyItems { count: 4, limit: 4 })
        );
    });
}

#[test]
fn zero_offset_deref_requires_an_element_even_when_the_slice_is_live() {
    use crate::{DerefAccess, EntryParamFacts, EntryParamKind, synthesize_valid_entry_assumptions};

    let checked = run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let live = ir.add_var("s_live", IntSort::Range { min: 0, max: 1 }, alloc)?;
        let len = ir.add_var("s_len", IntSort::Nat, alloc)?;
        let slice = EntryParamFacts {
            kind: EntryParamKind::SharedSlice { elem_align: 1 },
            live: Some(live),
            slice_len: Some(len),
            non_null: None,
            aligned: None,
            valid_bits: None,
            no_mut_alias: None,
        };
        let entry = synthesize_valid_entry_assumptions(&mut ir, &[slice], alloc)?;
        let access = some(DerefAccess::zero_offset_element(&mut ir, slice, alloc)?);
        let ob = access.into_obligation(ItemId(1), 12);
        assert!(ob.kind == UnsafeObligationKind::PtrInBounds);
        let goal = ir.implies(entry, ob.precondition, alloc)?;
        let verdict = prove_pred(&ir, goal, alloc);
        let empty = matches!(&verdict, Verdict::Counterexample { model, .. }
            if model.var_value(len) == Some(0));
        verdict.free(alloc);
        assert!(empty, "a live slice may be empty");

        let zero = ir.const_int(0, alloc)?;
        let length = ir.var(len, alloc)?;
        let nonempty = ir.lt(zero, length, alloc)?;
        let guarded = ir.and(entry, nonempty, alloc)?;
        let goal = ir.implies(guarded, access.predicate(), alloc)?;
        let verdict = prove_pred(&ir, goal, alloc);
        let proved = verdict.is_proved();
        verdict.free(alloc);
        assert!(proved);

        let reference = EntryParamFacts {
            kind: EntryParamKind::SharedRef { align: 1, is_zst: false },
            slice_len: None,
            ..slice
        };
        let entry = synthesize_valid_entry_assumptions(&mut ir, &[reference], alloc)?;
        let access = some(DerefAccess::zero_offset_element(&mut ir, reference, alloc)?);
        let goal = ir.implies(entry, access.predicate(), alloc)?;
        let verdict = prove_pred(&ir, goal, alloc);
        let proved = verdict.is_proved();
        verdict.free(alloc);
        assert!(proved);

        let raw = EntryParamFacts { kind: EntryParamKind::RawPtr { is_mut: false }, ..reference };
        assert!(DerefAccess::zero_offset_element(&mut ir, raw, alloc)?.is_none());
        Ok::<(), VerifyError>(())
    });
    assert!(checked.is_ok());
}

#[test]
fn valid_entry_args_discharges_safe_refs_and_refuses_raw_ptr_and_unsafe_cell_alias() {
    use crate::unsafe_prove::{
        EntryParamFacts, EntryParamKind, UnsafeCachedDischarge, prove_or_reuse_unsafe_obligation,
        synthesize_valid_entry_assumptions,
    };

    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), move |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), move |d: ProofDb<'_>| {
            d.free(alloc);
        });

        let bool_sort = IntSort::Range { min: 0, max: 1 };
        let ref_nn = success(ir.add_var("r_non_null", bool_sort, alloc));
        let ref_al = success(ir.add_var("r_aligned", bool_sort, alloc));
        let ref_lv = success(ir.add_var("r_live", bool_sort, alloc));
        let ref_vb = success(ir.add_var("r_valid_bits", bool_sort, alloc));

        let raw_nn = success(ir.add_var("p_non_null", bool_sort, alloc));
        let cell_nn = success(ir.add_var("c_non_null", bool_sort, alloc));
        let cell_nma = success(ir.add_var("c_no_mut_alias", bool_sort, alloc));

        let params = [
            EntryParamFacts {
                kind: EntryParamKind::SharedRef { align: 4, is_zst: false },
                non_null: Some(ref_nn),
                aligned: Some(ref_al),
                live: Some(ref_lv),
                valid_bits: Some(ref_vb),
                no_mut_alias: None,
                slice_len: None,
            },
            EntryParamFacts {
                kind: EntryParamKind::RawPtr { is_mut: false },
                non_null: Some(raw_nn),
                aligned: None,
                live: None,
                valid_bits: None,
                no_mut_alias: None,
                slice_len: None,
            },
            EntryParamFacts {
                kind: EntryParamKind::UnsafeCellRef { align: 4 },
                non_null: Some(cell_nn),
                aligned: None,
                live: None,
                valid_bits: None,
                no_mut_alias: Some(cell_nma),
                slice_len: None,
            },
        ];

        let entry = success(synthesize_valid_entry_assumptions(&mut ir, &params, alloc));
        let one = success(ir.const_int(1, alloc));

        // 1. Safe `&T` non-null discharges AND caches in `ProofDb`.
        let ref_nn_e = success(ir.var(ref_nn, alloc));
        let ref_goal = success(ir.eq(ref_nn_e, one, alloc));
        let ref_imp = success(ir.implies(entry, ref_goal, alloc));
        let key = ProofKey::derive(
            BodyDigest::from_bytes(b"safe_ref_read"),
            SpecDigest::from_bytes(b"fn(&u32)->u32"),
            &[SpecDigest::from_bytes(b"ptr::read")],
            &[],
        );
        let mut ob_safe = UnsafeObligation::new(ItemId(1), 12, UnsafeObligationKind::PtrNonNull, ref_imp);
        let first = discharged(prove_or_reuse_unsafe_obligation(&mut ob_safe, &ir, key, &mut db, alloc));
        let cached = matches!(first, UnsafeCachedDischarge::ProvedAndCached { .. });
        first.free(alloc);
        assert!(cached);
        assert!(ob_safe.status.is_proved());

        // Second discharge with identical modular ProofKey hits ProofDb cache!
        let mut ob_safe_2 = UnsafeObligation::new(ItemId(1), 12, UnsafeObligationKind::PtrNonNull, ref_imp);
        let second = discharged(prove_or_reuse_unsafe_obligation(&mut ob_safe_2, &ir, key, &mut db, alloc));
        let hit = second.is_cache_hit();
        second.free(alloc);
        assert!(hit);
        assert!(ob_safe_2.status.is_proved());

        // A different provable predicate under the same key must neither hit nor replace it.
        let original = some(db.get(key));
        ob_safe.precondition = success(ir.pred_true(alloc));
        let Err(error) = prove_or_reuse_unsafe_obligation(&mut ob_safe, &ir, key, &mut db, alloc)
            .map(|outcome| outcome.free(alloc))
        else {
            panic!("a different predicate must conflict with the cached certificate");
        };
        assert!(matches!(
            error,
            UnsafeProveError::ProofDbError(ProofDbError::ConflictingCertForKey {
                key: conflict, existing, ..
            }) if conflict == key && existing == original.cert_digest()
        ));
        assert!(ob_safe.status.is_unproven());
        assert_eq!(db.get(key), Some(original));

        // 2. Raw `*const T` has ZERO synthetic validity -> counterexample!
        let raw_nn_e = success(ir.var(raw_nn, alloc));
        let raw_goal = success(ir.eq(raw_nn_e, one, alloc));
        let raw_imp = success(ir.implies(entry, raw_goal, alloc));
        // Same item, offset, key and rule, but the actual predicate has changed.
        ob_safe_2.precondition = raw_imp;
        let stale = discharged(prove_or_reuse_unsafe_obligation(&mut ob_safe_2, &ir, key, &mut db, alloc));
        let refuted = matches!(stale, UnsafeCachedDischarge::Counterexample { .. });
        stale.free(alloc);
        assert!(refuted);
        assert!(ob_safe_2.status.is_unproven());
        let raw_key = ProofKey::derive(BodyDigest::from_bytes(b"raw_deref"), SpecDigest::from_bytes(b"fn(*const u32)"), &[], &[]);
        let mut ob_raw = UnsafeObligation::new(ItemId(2), 4, UnsafeObligationKind::PtrNonNull, raw_imp);
        let raw_out = discharged(prove_or_reuse_unsafe_obligation(&mut ob_raw, &ir, raw_key, &mut db, alloc));
        let refuted = matches!(raw_out, UnsafeCachedDischarge::Counterexample { .. });
        raw_out.free(alloc);
        assert!(refuted);
        assert!(ob_raw.status.is_unproven());

        // 3. `&UnsafeCell<T>` is non-null, but does NOT imply `no_mut_alias == 1`!
        let cell_nma_e = success(ir.var(cell_nma, alloc));
        let cell_goal = success(ir.eq(cell_nma_e, one, alloc));
        let cell_imp = success(ir.implies(entry, cell_goal, alloc));
        let cell_key = ProofKey::derive(BodyDigest::from_bytes(b"cell_mut"), SpecDigest::from_bytes(b"fn(&UnsafeCell<u32>)"), &[], &[]);
        let mut ob_cell = UnsafeObligation::new(ItemId(3), 8, UnsafeObligationKind::NoMutableAlias, cell_imp);
        let cell_out = discharged(prove_or_reuse_unsafe_obligation(&mut ob_cell, &ir, cell_key, &mut db, alloc));
        let refuted = matches!(cell_out, UnsafeCachedDischarge::Counterexample { .. });
        cell_out.free(alloc);
        assert!(refuted);
        assert!(ob_cell.status.is_unproven());
    });
}

#[test]
fn bounds_hazard_uses_requires_and_pattern_domains() -> Result<(), VerifyError> {
    assert_eq!(core::mem::size_of::<BoundsDischarge<'_>>(), 0);
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let n = ir.add_var("len", IntSort::Nat, alloc)?;
        let len = ir.var(n, alloc)?;
        let i = ir.add_var("i", IntSort::Nat, alloc)?;
        let idx = ir.var(i, alloc)?;
        let upper = ir.lt(idx, len, alloc)?;
        let j = ir.add_var("j", IntSort::Int, alloc)?;
        let signed = ir.var(j, alloc)?;
        let lo = ir.const_int(2, alloc)?;
        let lower = ir.le(lo, signed, alloc)?;
        let below_len = ir.lt(signed, len, alloc)?;
        let range = ir.and(lower, below_len, alloc)?;
        let k = ir.add_var("k", IntSort::Range { min: 0, max: 7 }, alloc)?;
        let refined = ir.var(k, alloc)?;
        let eight = ir.const_int(8, alloc)?;
        let truth = ir.pred_true(alloc)?;
        for (idx, len, facts) in [(idx, len, upper), (signed, len, range), (refined, eight, truth)] {
            let access = BoundsObligation { idx, len };
            let outcome = verify_bounds_hazard(&mut ir, access, facts, alloc, |target, proof| {
                assert_eq!(target.assumptions(), facts);
                assert!(target.ir().pred(facts).is_ok());
                *target.proven(proof)
            });
            assert_eq!(outcome.map_err(|failure| failure.free(alloc)), Ok(access));
        }
        Ok(())
    })
}

#[test]
fn bounds_hazard_counterexamples_satisfy_the_supplied_facts() -> Result<(), VerifyError> {
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let n = ir.add_var("len", IntSort::Nat, alloc)?;
        let len = ir.var(n, alloc)?;
        let i = ir.add_var("i", IntSort::Nat, alloc)?;
        let idx = ir.var(i, alloc)?;
        let truth = ir.pred_true(alloc)?;
        let inclusive = ir.le(idx, len, alloc)?;
        let j = ir.add_var("j", IntSort::Int, alloc)?;
        let signed = ir.var(j, alloc)?;
        let upper_only = ir.lt(signed, len, alloc)?;
        for (idx, facts) in [(idx, truth), (idx, inclusive), (signed, upper_only)] {
            let access = BoundsObligation { idx, len };
            let outcome = verify_bounds_hazard(&mut ir, access, facts, alloc, |_, _| ());
            let refuted = matches!(&outcome, Err(BoundsFailure::Counterexample { index: 0, model, .. })
                if ir.eval_pred(facts, model) == Some(true)
                    && matches!((ir.eval_expr(idx, model), ir.eval_expr(len, model)),
                        (Some(index), Some(length)) if index < 0 || index >= length));
            if let Err(failure) = outcome {
                failure.free(alloc);
            }
            assert!(refuted, "missing counterexample for {facts:?}");
        }
        Ok(())
    })
}

#[test]
fn bounds_scope_requires_every_access_to_be_proved() -> Result<(), VerifyError> {
    assert_eq!(core::mem::size_of::<BoundsScopeDischarge<'_>>(), 0);
    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let i = ir.add_var("i", IntSort::Nat, alloc)?;
        let idx = ir.var(i, alloc)?;
        let zero = ir.const_int(0, alloc)?;
        let one = ir.const_int(1, alloc)?;
        let two = ir.const_int(2, alloc)?;
        let facts = ir.le(idx, one, alloc)?;
        let first = BoundsObligation { idx: zero, len: one };
        let valid = [first, BoundsObligation { idx, len: two }];
        let outcome = verify_bounds_scope(&mut ir, &valid, facts, alloc, |target, proof| {
            target.proven(proof) == valid.as_slice()
        });
        assert_eq!(outcome.map_err(|failure| failure.free(alloc)), Ok(true));

        let mixed = [first, BoundsObligation { idx, len: one }];
        let mut discharged = false;
        let outcome = verify_bounds_scope(&mut ir, &mixed, facts, alloc, |_, _| discharged = true);
        let refuted = matches!(&outcome, Err(BoundsFailure::Counterexample { index: 1, model, .. })
            if ir.eval_pred(facts, model) == Some(true) && ir.eval_expr(idx, model) == Some(1));
        if let Err(failure) = outcome {
            failure.free(alloc);
        }
        assert!(!discharged && refuted);

        let empty = verify_bounds_scope(&mut ir, &[], facts, alloc, |_, _| discharged = true);
        assert!(matches!(empty, Err(BoundsFailure::EmptyScope)));
        assert!(!discharged);
        Ok(())
    })
}

fn bounds_scope_inputs<'id>(
    ir: &mut VerifyIr<'id>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<(BoundsObligation, crate::PredId), VerifyError> {
    let i = ir.add_var("i", IntSort::Nat, alloc)?;
    let idx = ir.var(i, alloc)?;
    let len = ir.const_int(1, alloc)?;
    let facts = ir.lt(idx, len, alloc)?;
    Ok((BoundsObligation { idx, len }, facts))
}

fn bounds_scope_access_cost<'id>(
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<u32, VerifyError> {
    let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
        v.free(alloc);
    });
    let (access, facts) = bounds_scope_inputs(&mut ir, alloc)?;
    let bounds = access.predicate(&mut ir, alloc)?;
    let goal = ir.implies(facts, bounds, alloc)?;
    let verdict = prove_pred(&ir, goal, alloc);
    let steps = verdict.proof().map(|proof| proof.steps_used());
    verdict.free(alloc);
    Ok(some(steps))
}

#[test]
fn bounds_scope_node_limit_preserves_previous_proof_cost() -> Result<(), VerifyError> {
    use crate::UnknownReason;

    run_leak_checked(|alloc| {
        let cost = bounds_scope_access_cost(alloc)?;
        assert!(cost > 0);
        // Three input nodes plus five for the first goal. Fail the second
        // access at its zero constant, then at its final implication.
        for max_nodes in [8, 12] {
            let limits = VerifyLimits { max_nodes, ..VerifyLimits::SHIPPED };
            let mut ir = LinearGuard::new(VerifyIr::new(limits), |v: VerifyIr<'_>| v.free(alloc));
            let (access, facts) = bounds_scope_inputs(&mut ir, alloc)?;
            let two = verify_bounds_scope(&mut ir, &[access, access], facts, alloc, |_, _| ());
            let limited = matches!(&two, Err(BoundsFailure::Unknown {
                index: 1,
                reason: UnknownReason::IrError(VerifyError::TooManyNodes { count, limit }),
                steps_used,
                ..
            }) if *count == max_nodes && *limit == max_nodes && *steps_used == cost);
            if let Err(failure) = two {
                failure.free(alloc);
            }
            assert!(limited);
        }
        Ok(())
    })
}

#[test]
fn bounds_scope_charges_pruning_against_shared_step_fuel() -> Result<(), VerifyError> {
    use crate::{ProofHint, UnknownReason};

    run_leak_checked(|alloc| {
        let cost = bounds_scope_access_cost(alloc)?;
        assert!(cost > 1);
        let twice = cost.saturating_mul(2);
        for max_steps in [cost, cost.saturating_add(1), twice] {
            let limits = VerifyLimits { max_steps, ..VerifyLimits::SHIPPED };
            let mut ir = LinearGuard::new(VerifyIr::new(limits), |v: VerifyIr<'_>| v.free(alloc));
            let (access, mut facts) = bounds_scope_inputs(&mut ir, alloc)?;
            if max_steps == twice {
                let pair = verify_bounds_scope(&mut ir, &[access, access], facts, alloc, |_, _| ());
                assert_eq!(pair.map_err(|failure| failure.free(alloc)), Ok(()));
                // The solver sees the same retained facts. Only pruning visits j.
                let j = ir.add_var("j", IntSort::Nat, alloc)?;
                let other = ir.var(j, alloc)?;
                let unrelated = ir.lt(other, access.len, alloc)?;
                facts = ir.and(facts, unrelated, alloc)?;
            }
            let one = verify_bounds_scope(&mut ir, &[access], facts, alloc, |_, _| ());
            assert_eq!(one.map_err(|failure| failure.free(alloc)), Ok(()));

            let mut discharged = false;
            let two = verify_bounds_scope(&mut ir, &[access, access], facts, alloc, |_, _| {
                discharged = true;
            });
            let fuel = u64::from(max_steps);
            let exhausted = matches!(&two, Err(BoundsFailure::Unknown {
                index: 1,
                reason: UnknownReason::StepBudgetExhausted { used, limit },
                hint: ProofHint::FuelExhausted { used_steps, limit_steps, .. },
                steps_used,
            }) if (*steps_used, *used, *limit) == (max_steps, max_steps, max_steps)
                && (*used_steps, *limit_steps) == (fuel, fuel));
            if let Err(failure) = two {
                failure.free(alloc);
            }
            assert!(!discharged && exhausted);
        }
        Ok(())
    })
}

#[test]
fn contract_discharge_reports_scope_fuel_one_step_short() -> Result<(), VerifyError> {
    use crate::{ProofHint, ProveBudget, UnknownReason, verify_contract_with_budget};

    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let truth = ir.pred_true(alloc)?;
        let body = ir.nop(alloc)?;
        let contract = ir.make_contract("noop", truth, truth, body, alloc)?;
        let full = verify_contract_with_budget(&mut ir, &contract, ProveBudget::DEFAULT, alloc)?;
        let cost = full.proof().map(|proof| proof.steps_used());
        full.free(alloc);
        let max_steps = some(cost.and_then(|steps| steps.checked_sub(1)));
        let fuel = u64::from(max_steps);
        let budget = ProveBudget { step_fuel: fuel, ..ProveBudget::DEFAULT };
        let verdict = verify_contract_with_budget(&mut ir, &contract, budget, alloc)?;
        let exhausted = matches!(&verdict, Verdict::Unknown {
            failing_vc: Some(_),
            reason: UnknownReason::StepBudgetExhausted { used, limit }
                | UnknownReason::IrError(VerifyError::StepBudgetExhausted { used, limit }),
            hint: ProofHint::FuelExhausted { used_steps, limit_steps, .. },
            steps_used,
        } if (*steps_used, *used, *limit) == (max_steps, max_steps, max_steps)
            && (*used_steps, *limit_steps) == (fuel, fuel));
        verdict.free(alloc);
        assert!(exhausted);
        Ok(())
    })
}

#[test]
fn bounds_scope_checks_vc_limit_before_building_goals() -> Result<(), VerifyError> {
    use crate::UnknownReason;

    run_leak_checked(|alloc| {
        let limits = VerifyLimits { max_vcs: 1, ..VerifyLimits::SHIPPED };
        let mut ir = LinearGuard::new(VerifyIr::new(limits), |v: VerifyIr<'_>| v.free(alloc));
        let idx = ir.const_int(0, alloc)?;
        let len = ir.const_int(1, alloc)?;
        let access = BoundsObligation { idx, len };
        let facts = ir.pred_true(alloc)?;
        let before = (ir.expr_count(), ir.pred_count());
        let outcome = verify_bounds_scope(&mut ir, &[access, access], facts, alloc, |_, _| ());
        let limited = matches!(&outcome, Err(BoundsFailure::Unknown {
            index: 1,
            reason: UnknownReason::IrError(VerifyError::TooManyVcs { count: 2, limit: 1 }),
            steps_used: 0,
            ..
        }));
        if let Err(failure) = outcome {
            failure.free(alloc);
        }
        assert!(limited);
        assert_eq!((ir.expr_count(), ir.pred_count()), before);

        let exact = verify_bounds_scope(&mut ir, &[access], facts, alloc, |_, _| ());
        assert_eq!(exact.map_err(|failure| failure.free(alloc)), Ok(()));
        Ok(())
    })
}

#[test]
fn bounds_hazard_rejects_invalid_handles_and_exhausted_fuel() -> Result<(), VerifyError> {
    use crate::{ExprId, PredId, ProveBudget, UnknownReason};

    run_leak_checked(|alloc| {
        let limits = VerifyLimits::SHIPPED.with_budget(ProveBudget::from_fuel(1, 37));
        let mut ir = LinearGuard::new(VerifyIr::new(limits), |v: VerifyIr<'_>| v.free(alloc));
        let idx = ir.const_int(0, alloc)?;
        let facts = ir.pred_true(alloc)?;
        let len = ir.const_int(1, alloc)?;
        let access = BoundsObligation { idx, len };
        // Generating the first goal would fill the stale slot of the second access.
        let missing = ExprId(ir.expr_count());
        let invalid = BoundsObligation { idx, len: missing };
        assert!(matches!(
            verify_bounds_scope(&mut ir, &[access, invalid], facts, alloc, |_, _| ()),
            Err(BoundsFailure::InvalidAccess {
                index: 1, error: VerifyError::InvalidExpr { expr, .. },
            }) if expr == missing
        ));
        assert_eq!(ir.expr_count(), missing.0);
        let stale = PredId(ir.pred_count());
        assert!(matches!(
            verify_bounds_hazard(&mut ir, access, stale, alloc, |_, _| ()),
            Err(BoundsFailure::InvalidRequires(VerifyError::InvalidPred { pred, .. })) if pred == stale
        ));
        assert_eq!((ir.expr_count(), ir.pred_count()), (missing.0, stale.0));
        assert!(matches!(
            verify_bounds_scope(&mut ir, &[access], stale, alloc, |_, _| ()),
            Err(BoundsFailure::InvalidRequires(VerifyError::InvalidPred { pred, .. })) if pred == stale
        ));
        assert_eq!((ir.expr_count(), ir.pred_count()), (missing.0, stale.0));
        let outcome = verify_bounds_scope(&mut ir, &[access], facts, alloc, |_, _| ());
        let exhausted = matches!(outcome, Err(BoundsFailure::Unknown {
            index: 0,
            reason: UnknownReason::StepBudgetExhausted { .. }
                | UnknownReason::IrError(VerifyError::StepBudgetExhausted { .. }),
            ..
        }));
        if let Err(failure) = outcome {
            failure.free(alloc);
        }
        assert!(exhausted);
        Ok(())
    })
}

#[test]
fn unsafe_digest_fuel_exhaustion_keeps_the_goal_open() {
    use crate::{
        ProofHint, ProveBudget, UnknownReason, UnsafeCachedDischarge,
        prove_or_reuse_unsafe_obligation,
    };

    run_leak_checked(|alloc| {
        let limits = VerifyLimits::SHIPPED.with_budget(ProveBudget::from_fuel(1, 37));
        let mut ir = LinearGuard::new(VerifyIr::new(limits), |v: VerifyIr<'_>| v.free(alloc));
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| {
            d.free(alloc);
        });
        let x = success(ir.add_var("x", IntSort::Nat, alloc));
        let x = success(ir.var(x, alloc));
        let goal = success(ir.eq(x, x, alloc));
        let key = ProofKey::derive(
            BodyDigest::from_bytes(b"identity"), SpecDigest::from_bytes(b"x == x"), &[], &[],
        );
        let mut ob = UnsafeObligation::new(ItemId(1), 3, UnsafeObligationKind::CustomInvariant, goal);
        let outcome = discharged(prove_or_reuse_unsafe_obligation(&mut ob, &ir, key, &mut db, alloc));
        let exhausted = matches!(outcome, UnsafeCachedDischarge::Unknown {
            reason: UnknownReason::IrError(VerifyError::StepBudgetExhausted { used: 1, limit: 1 }),
            hint: ProofHint::FuelExhausted {
                used_steps: 1, limit_steps: 1, used_conflicts: 0, limit_conflicts: 1, ..
            },
            steps_used: 1,
        });
        outcome.free(alloc);
        assert!(exhausted, "digest exhaustion must preserve the fuel hint");
        assert!(ob.status.is_unproven());
        assert!(db.is_empty());
    });
}

#[test]
fn unsafe_discharge_preserves_unknown_hint_without_caching_a_proof() {
    use crate::ProofHint;
    use crate::unsafe_prove::{UnsafeCachedDischarge, prove_or_reuse_unsafe_obligation};

    run_leak_checked(|alloc| {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| {
            d.free(alloc);
        });
        let x = success(ir.add_var("x", IntSort::Nat, alloc));
        let x = success(ir.var(x, alloc));
        let square = success(ir.mul(x, x, alloc));
        let goal = success(ir.ge(square, x, alloc));
        let key = ProofKey::derive(
            BodyDigest::from_bytes(b"read_square"),
            SpecDigest::from_bytes(b"x * x >= x"),
            &[],
            &[],
        );
        let mut ob = UnsafeObligation::new(ItemId(1), 3, UnsafeObligationKind::CustomInvariant, goal);
        let verdict = LinearGuard::new(prove_pred(&ir, goal, alloc), |v: Verdict<'_>| v.free(alloc));
        let Verdict::Unknown { reason, hint, steps_used, .. } = &*verdict else {
            panic!("expected nonlinear goal to remain open");
        };
        assert!(matches!(hint, ProofHint::OpaqueOperation { .. }));
        let outcome = discharged(prove_or_reuse_unsafe_obligation(&mut ob, &ir, key, &mut db, alloc));
        let UnsafeCachedDischarge::Unknown { reason: r, hint: h, steps_used: s } = &outcome else {
            outcome.free(alloc);
            panic!("unsafe discharge must preserve solver uncertainty");
        };
        let actual = (*r, *h, *s);
        outcome.free(alloc);
        assert_eq!(actual, (*reason, *hint, *steps_used));
        assert!(ob.status.is_unproven());
        assert!(db.get(key).is_none());
    });
}
