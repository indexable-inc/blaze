//! Deterministic `#![no_std]` unit tests for `blaze-spec-synth`.
//!
//! Zero `std`, zero OS sleeps, zero `as` casts, zero flakiness:
//! - Verifies exact Alive2 / `BlazeSemantics.Air` evaluator semantics (UB, shifts, signed/unsigned).
//! - Proves the differential oracle catches EVERY buggy decoy across all 6 built-in specs with an
//!   independently re-verified minimal `Counterexample`.
//! - Proves every valid SWAR / branchless / shift-mask / strength-reduced candidate passes the
//!   oracle and emits clean Lean 4.35.0 `BlazeSemantics.Air` equivalence modules with zero banned
//!   tokens.
//! - Proves Rule-74 BLAKE3 proof receipt tamper resistance (source mutation, version mismatch,
//!   checker failure, and candidate-swap replay).
//! - Proves end-to-end `SpecSynthPipeline` promotes ONLY Lean-verified, statistically faster
//!   winners under hostile `NoisyVmClock` thermal drift + neighbor spikes, and refuses promotion
//!   when either Lean verification or A/B benchmarking fails.

use blaze_bench::{
    BenchConfig, BenchError, BenchVerdict, DEFAULT_SEED, InterleavedBench, MicroArch, NoisyVmClock,
    NoisyVmProfile, SiliconCost, SyntheticClock,
};

use crate::builtin_specs::{
    align_up_pow2_u64_bundle, all_builtin_specs, branchless_min_u64_bundle, is_pow2_u64_bundle,
    validate_all_builtin_specs,
};
use crate::lean_proof::{
    EXPECTED_LEAN_VERSION, LeanProofModule, ProofReceiptClaim, ProofVerifyError, audit_lean_source,
    emit_lean_proof_into, verify_proof_receipt,
};
use crate::oracle::{OracleConfig, OracleVerdict, run_differential_oracle};
use crate::pipeline::{
    BenchRunner, CandidateStage, CandidateStrategy, EvalInterleavedRunner, PipelineConfig,
    RejectingProofVerifier, RejectionReason, SiliconModeledBenchRunner, SpecSynthPipeline,
    StructuralLeanReceiptVerifier, SynthesisVerdict,
};
use crate::spec::{
    BinOp, CostObjective, IntCond, SpecBuilder, UnOp, Width, estimate_silicon_cost, eval_spec,
};

fn test_pipeline_config() -> PipelineConfig {
    let mut bench = BenchConfig::standard(DEFAULT_SEED);
    bench.pairs = 64;
    bench.min_warmup_iters = 8;
    bench.max_warmup_iters = 32;
    bench.min_resolution_multiple = 20;
    bench.policy.min_pairs = 32;
    bench.policy.bootstrap_resamples = 256;

    PipelineConfig {
        oracle: OracleConfig {
            seed: 0x5EC5_2040_B1A2_E001,
            random_vectors: 512,
            max_shrink_steps: 64,
        },
        bench,
        prune_cost_regressions: true,
    }
}

#[test]
fn eval_spec_matches_air_ub_and_bitvec_semantics() {
    // 1. Division & remainder by zero produce None (BlazeSemantics.Air UB).
    let div_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let y = b.var(1);
        let r = b.udiv(x, y);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building udiv expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&div_expr, &[42, 0]), None);
    assert_eq!(eval_spec(&div_expr, &[42, 6]), Some(7));

    let rem_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let y = b.var(1);
        let r = b.urem(x, y);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building urem expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&rem_expr, &[42, 0]), None);
    assert_eq!(eval_spec(&rem_expr, &[42, 5]), Some(2));

    // 2. addNuw / subNuw unsigned overflow/underflow yield None (BlazeSemantics.Air poison/UB).
    let add_nuw_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let y = b.var(1);
        let r = b.binop(BinOp::AddNuw, x, y);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building addNuw expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&add_nuw_expr, &[u64::MAX, 1]), None);
    assert_eq!(eval_spec(&add_nuw_expr, &[u64::MAX - 1, 1]), Some(u64::MAX));

    let sub_nuw_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let y = b.var(1);
        let r = b.binop(BinOp::SubNuw, x, y);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building subNuw expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&sub_nuw_expr, &[3, 4]), None);
    assert_eq!(eval_spec(&sub_nuw_expr, &[4, 4]), Some(0));

    // 3. Arithmetic right shift sign-extends bit 63; logical right shift zero-fills.
    //    Shift amounts mask modulo 64 matching BlazeSemantics.Air.evalBinOp (AArch64 LSRV/ASRV).
    let ashr_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let r = b.ashr(x, k);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building ashr expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&ashr_expr, &[0x8000_0000_0000_0000, 1]), Some(0xC000_0000_0000_0000));
    assert_eq!(eval_spec(&ashr_expr, &[0x8000_0000_0000_0000, 65]), Some(0xC000_0000_0000_0000));

    let lshr_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let r = b.lshr(x, k);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building lshr expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&lshr_expr, &[0x8000_0000_0000_0000, 1]), Some(0x4000_0000_0000_0000));
    assert_eq!(eval_spec(&lshr_expr, &[0x8000_0000_0000_0000, 65]), Some(0x4000_0000_0000_0000));

    // 4. Truncation & zero-extension masks match Air.Width.mask exactly.
    let trunc8_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let r = b.unop(UnOp::Trunc(Width::W8), x);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building trunc expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&trunc8_expr, &[0xDEAD_BEEF_CAFE_BABE]), Some(0xBE));

    let zext8_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let r = b.unop(UnOp::ZExt(Width::W8), x);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building zext expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&zext8_expr, &[0xDEAD_BEEF_CAFE_BABE]), Some(0xBE));

    // 5. Assume(cond, body) yields None when cond == 0 even when body is well-defined (`x + 7`).
    let assume_expr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let cond = b.cmp(IntCond::Ne, x, zero);
        let seven = b.constant(7);
        let body = b.add(x, seven);
        let r = b.assume(cond, body);
        match b.finish(r) {
            Ok(e) => e,
            Err(err) => panic!("failed building assume expr: {err:?}"),
        }
    };
    assert_eq!(eval_spec(&assume_expr, &[0]), None);
    assert_eq!(eval_spec(&assume_expr, &[4]), Some(11));
}

#[test]
fn differential_oracle_catches_all_six_buggy_decoys_with_exact_counterexamples() {
    assert!(validate_all_builtin_specs(MicroArch::AppleMSeries).is_ok());

    let bundles = match all_builtin_specs(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building builtin specs: {err:?}"),
    };
    let oracle_cfg = OracleConfig::standard();
    let mut decoys_caught = 0usize;

    let mut b_idx = 0usize;
    while b_idx < bundles.len() {
        let bundle = &bundles[b_idx];
        let cands = bundle.candidates.as_slice();
        let mut c_idx = 0usize;
        while c_idx < cands.len() {
            let cand = &cands[c_idx];
            if cand.strategy == CandidateStrategy::Decoy {
                let verdict = match run_differential_oracle(&bundle.spec, &cand.expr, &oracle_cfg) {
                    Ok(v) => v,
                    Err(err) => panic!("oracle errored on decoy {}: {err:?}", cand.name),
                };
                match verdict {
                    OracleVerdict::Refuted { counterexample, vectors_tested } => {
                        assert!(vectors_tested > 0);
                        let inputs = counterexample.active_inputs();
                        assert!(
                            bundle.spec.requires.holds(inputs),
                            "counterexample for {} must satisfy precondition",
                            cand.name
                        );
                        let live_spec = eval_spec(&bundle.spec.spec_body, inputs);
                        let live_cand = eval_spec(&cand.expr, inputs);
                        assert_eq!(live_spec, counterexample.spec_out);
                        assert_eq!(live_cand, counterexample.cand_out);
                        assert_ne!(
                            counterexample.spec_out, counterexample.cand_out,
                            "counterexample for {} must witness real disagreement",
                            cand.name
                        );
                        if cand.name == "is_pow2_decoy_forgets_zero" {
                            assert_eq!(inputs, &[0]);
                            assert_eq!(counterexample.spec_out, Some(0));
                            assert_eq!(counterexample.cand_out, Some(1));
                        } else if cand.name == "align_up_pow2_decoy_off_by_one" {
                            assert_eq!(inputs, &[0, 1]);
                            assert_eq!(counterexample.spec_out, Some(0));
                            assert_eq!(counterexample.cand_out, Some(1));
                        } else if cand.name == "mod_pow2_decoy_no_minus_one" {
                            assert_eq!(inputs, &[1, 0]);
                            assert_eq!(counterexample.spec_out, Some(0));
                            assert_eq!(counterexample.cand_out, Some(1));
                        }
                        decoys_caught += 1;
                    }
                    OracleVerdict::Passed { .. } => {
                        panic!("buggy decoy {} slipped past differential oracle!", cand.name);
                    }
                }
            }
            c_idx += 1;
        }
        b_idx += 1;
    }

    assert_eq!(decoys_caught, 6);
}

#[test]
fn differential_oracle_accepts_all_valid_swar_and_branchless_candidates() {
    let bundles = match all_builtin_specs(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building builtin specs: {err:?}"),
    };
    let oracle_cfg = OracleConfig::standard();
    let mut valid_passed = 0usize;

    let mut b_idx = 0usize;
    while b_idx < bundles.len() {
        let bundle = &bundles[b_idx];
        let cands = bundle.candidates.as_slice();
        let mut c_idx = 0usize;
        while c_idx < cands.len() {
            let cand = &cands[c_idx];
            if cand.strategy != CandidateStrategy::Decoy {
                let verdict = match run_differential_oracle(&bundle.spec, &cand.expr, &oracle_cfg) {
                    Ok(v) => v,
                    Err(err) => panic!("oracle errored on valid candidate {}: {err:?}", cand.name),
                };
                match verdict {
                    OracleVerdict::Passed { vectors_tested, boundary_tested, random_tested } => {
                        assert!(vectors_tested > 0);
                        assert!(boundary_tested > 0);
                        assert!(random_tested > 0);
                        valid_passed += 1;
                    }
                    OracleVerdict::Refuted { counterexample, .. } => {
                        panic!(
                            "valid candidate {} unexpectedly refuted by {:?}!",
                            cand.name, counterexample
                        );
                    }
                }
            }
            c_idx += 1;
        }
        b_idx += 1;
    }

    assert_eq!(valid_passed, 8);
}

#[test]
fn lean_proof_emitter_produces_clean_zero_banned_token_modules_for_all_specs() {
    let bundles = match all_builtin_specs(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building builtin specs: {err:?}"),
    };

    let mut module_a = LeanProofModule::empty();
    let mut module_b = LeanProofModule::empty();

    let mut b_idx = 0usize;
    while b_idx < bundles.len() {
        let bundle = &bundles[b_idx];
        let cands = bundle.candidates.as_slice();
        let mut c_idx = 0usize;
        while c_idx < cands.len() {
            let cand = &cands[c_idx];
            if cand.strategy != CandidateStrategy::Decoy {
                if let Err(err) =
                    emit_lean_proof_into(&bundle.spec, cand.name, &cand.expr, &mut module_a)
                {
                    panic!("lean emission failed for {}: {err:?}", cand.name);
                }
                if let Err(err) =
                    emit_lean_proof_into(&bundle.spec, cand.name, &cand.expr, &mut module_b)
                {
                    panic!("second lean emission failed for {}: {err:?}", cand.name);
                }

                // Determinism: identical BLAKE3 source digest across repeated emissions.
                assert_eq!(module_a.source_digest, module_b.source_digest);
                assert_eq!(module_a.as_str(), module_b.as_str());

                let src = module_a.as_str();
                assert!(audit_lean_source(src).is_ok());
                assert!(!src.contains("sorry"));
                assert!(!src.contains("axiom"));
                assert!(!src.contains("unsafe"));
                assert!(!src.contains("admit"));
                assert!(!src.contains("native_decide"));
                assert!(src.contains("import BlazeSemantics.Air"));
                assert!(src.contains("import Std.Tactic.BVDecide"));
                assert!(src.contains("ExprRefinesAt"));
                assert!(src.contains("ExprRefines (AirExpr.assume"));
                assert!(src.contains("bv_decide"));
                assert!(src.contains(module_a.theorem_name()));
            }
            c_idx += 1;
        }
        b_idx += 1;
    }
}

#[test]
fn proof_receipt_verifier_rejects_tampered_source_wrong_version_and_candidate_swap() {
    let bundle = match is_pow2_u64_bundle(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building is_pow2 bundle: {err:?}"),
    };
    let cands = bundle.candidates.as_slice();
    let cand_winner = &cands[2]; // is_pow2_branchless_xor_ult
    let cand_other = &cands[1]; // is_pow2_branchless_and_cmp

    let mut module = LeanProofModule::empty();
    if let Err(err) = emit_lean_proof_into(&bundle.spec, cand_winner.name, &cand_winner.expr, &mut module) {
        panic!("emit failed: {err:?}");
    }

    let good_claim = ProofReceiptClaim {
        lean_version: EXPECTED_LEAN_VERSION,
        exit_ok: true,
        claimed_source_digest: module.source_digest,
        heartbeats_used: 2048,
    };

    // 1. Valid receipt succeeds and seals non-zero digest.
    let receipt = match verify_proof_receipt(&bundle.spec, &cand_winner.expr, &module, &good_claim) {
        Ok(r) => r,
        Err(err) => panic!("valid proof receipt unexpectedly rejected: {err:?}"),
    };
    assert_eq!(*receipt.lean_source_digest(), module.source_digest);
    assert!(receipt.line_count() > 20);
    assert!(receipt.byte_len() > 200);

    // 2. Non-zero Lean exit status is loudly refused.
    let failed_claim = ProofReceiptClaim { exit_ok: false, ..good_claim };
    assert_eq!(
        verify_proof_receipt(&bundle.spec, &cand_winner.expr, &module, &failed_claim),
        Err(ProofVerifyError::CheckerFailed)
    );

    // 3. Mismatched Lean toolchain version is refused.
    let bad_ver = ProofReceiptClaim {
        lean_version: "leanprover/lean4:v4.10.0",
        ..good_claim
    };
    assert_eq!(
        verify_proof_receipt(&bundle.spec, &cand_winner.expr, &module, &bad_ver),
        Err(ProofVerifyError::VersionMismatch {
            expected: EXPECTED_LEAN_VERSION,
            actual: "leanprover/lean4:v4.10.0",
        })
    );

    // 4. Replaying a valid proof for candidate A against candidate B is refused.
    assert_eq!(
        verify_proof_receipt(&bundle.spec, &cand_other.expr, &module, &good_claim),
        Err(ProofVerifyError::CandidateDigestMismatch)
    );

    // 5. Mutating a single byte of the emitted Lean source invalidates the source digest.
    let mut tampered = module;
    tampered.source.corrupt_byte_for_test(0, b'X');
    assert_eq!(
        verify_proof_receipt(&bundle.spec, &cand_winner.expr, &tampered, &good_claim),
        Err(ProofVerifyError::SourceDigestMismatch)
    );

    // 6. Banned-token scanner catches sorry/sorryAx/axiom/unsafe directly.
    assert_eq!(
        audit_lean_source("import BlazeSemantics.Air\ntheorem t : True := by sorry\n"),
        Err(ProofVerifyError::BannedTokenFound { token: "sorry" })
    );
    assert_eq!(
        audit_lean_source("import BlazeSemantics.Air\ntheorem t : False := sorryAx _ false\n"),
        Err(ProofVerifyError::BannedTokenFound { token: "sorryAx" })
    );
    assert_eq!(
        audit_lean_source("import BlazeSemantics.Air\naxiom bad : False\n"),
        Err(ProofVerifyError::BannedTokenFound { token: "axiom" })
    );
    assert_eq!(
        audit_lean_source("import BlazeSemantics.Air\nunsafe def bad := 0\n"),
        Err(ProofVerifyError::BannedTokenFound { token: "unsafe" })
    );
}

#[test]
fn pipeline_promotes_only_verified_faster_winners_across_all_six_builtin_specs() {
    let bundles = match all_builtin_specs(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building builtin specs: {err:?}"),
    };
    let pipeline = match SpecSynthPipeline::new(test_pipeline_config()) {
        Ok(p) => p,
        Err(err) => panic!("pipeline init failed: {err:?}"),
    };
    let mut verifier = StructuralLeanReceiptVerifier;
    let mut runner = SiliconModeledBenchRunner::standard();

    let mut b_idx = 0usize;
    while b_idx < bundles.len() {
        let bundle = &bundles[b_idx];
        let seed = 0xD00D_2040_0000_0001u64.wrapping_add(u64::try_from(b_idx).unwrap_or_default());
        let mut clock = NoisyVmClock::new(NoisyVmProfile::hostile_shared_vm(seed));

        let run = match pipeline.synthesize(
            &bundle.spec,
            &bundle.candidates,
            &mut verifier,
            &mut runner,
            &mut clock,
        ) {
            Ok(r) => r,
            Err(err) => panic!("pipeline failed on {}: {err:?}", bundle.spec.name),
        };

        match run.verdict {
            SynthesisVerdict::Promoted {
                winner,
                lean_theorem,
                speedup_bps,
                silicon_delta,
            } => {
                assert_eq!(winner, bundle.expected_winner);
                assert!(speedup_bps > 100, "expected >1% speedup for {}", bundle.spec.name);
                assert!(
                    silicon_delta.is_strictly_better(),
                    "expected strictly better silicon delta for {}: {:?}",
                    bundle.spec.name,
                    silicon_delta
                );
                assert!(silicon_delta.critical_path_delta < 0);
                assert!(silicon_delta.code_bytes_delta <= 0);
                assert!(silicon_delta.composite_score_delta < 0);
                let lean_mod = match run.winner_lean_module() {
                    Some(m) => m,
                    None => panic!("promoted winner missing emitted Lean module"),
                };
                assert_eq!(*lean_theorem.lean_source_digest(), lean_mod.source_digest);
                assert!(audit_lean_source(lean_mod.as_str()).is_ok());

                let bench = match run.winner_bench {
                    Some(b) => b,
                    None => panic!("promoted winner missing bench result"),
                };
                assert_eq!(bench.stats.verdict, BenchVerdict::Faster);
            }
            SynthesisVerdict::NotPromoted { reason, .. } => {
                panic!("expected {} to be promoted, got NotPromoted({reason:?})", bundle.spec.name);
            }
        }

        // Verify every decoy in this bundle was killed at OracleRefuted.
        let mut ev_idx = 0usize;
        while ev_idx < run.evaluation_count() {
            if let Some(ev) = run.evaluation(ev_idx)
                && ev.strategy == CandidateStrategy::Decoy
            {
                assert_eq!(ev.stage_reached, CandidateStage::OracleRefuted);
            }
            ev_idx += 1;
        }

        b_idx += 1;
    }
}

#[test]
fn pipeline_refuses_promotion_when_lean_verifier_fails() {
    let bundle = match is_pow2_u64_bundle(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building is_pow2 bundle: {err:?}"),
    };
    let pipeline = match SpecSynthPipeline::new(test_pipeline_config()) {
        Ok(p) => p,
        Err(err) => panic!("pipeline init failed: {err:?}"),
    };
    let mut verifier = RejectingProofVerifier;
    let mut runner = SiliconModeledBenchRunner::standard();
    let mut clock = SyntheticClock::new(1_000, 1);

    let run = match pipeline.synthesize(
        &bundle.spec,
        &bundle.candidates,
        &mut verifier,
        &mut runner,
        &mut clock,
    ) {
        Ok(r) => r,
        Err(err) => panic!("pipeline errored unexpectedly: {err:?}"),
    };

    match run.verdict {
        SynthesisVerdict::NotPromoted {
            reason,
            oracle_refuted_count,
            proof_failed_count,
            bench_rejected_count,
        } => {
            assert_eq!(reason, RejectionReason::AllProofsFailed);
            assert_eq!(oracle_refuted_count, 1);
            assert_eq!(proof_failed_count, 2);
            assert_eq!(bench_rejected_count, 0);
            assert!(run.winner_lean_module().is_none());
        }
        SynthesisVerdict::Promoted { winner, .. } => {
            panic!("candidate {winner} was promoted despite failing Lean proof verification!");
        }
    }
}

#[test]
fn pipeline_refuses_promotion_when_candidate_is_slower_in_ab_bench() {
    let bundle = match is_pow2_u64_bundle(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building is_pow2 bundle: {err:?}"),
    };
    let pipeline = match SpecSynthPipeline::new(test_pipeline_config()) {
        Ok(p) => p,
        Err(err) => panic!("pipeline init failed: {err:?}"),
    };
    let mut verifier = StructuralLeanReceiptVerifier;
    // Simulate a candidate that is 4x slower than its modeled cost despite passing oracle & Lean!
    let mut runner = SiliconModeledBenchRunner {
        ns_per_kscore: 100,
        candidate_slowdown_bps: 40_000,
    };
    let mut clock = NoisyVmClock::new(NoisyVmProfile::hostile_shared_vm(0xBEEF_2040_0001));

    let run = match pipeline.synthesize(
        &bundle.spec,
        &bundle.candidates,
        &mut verifier,
        &mut runner,
        &mut clock,
    ) {
        Ok(r) => r,
        Err(err) => panic!("pipeline errored unexpectedly: {err:?}"),
    };

    match run.verdict {
        SynthesisVerdict::NotPromoted {
            reason,
            oracle_refuted_count,
            proof_failed_count,
            bench_rejected_count,
        } => {
            assert_eq!(reason, RejectionReason::NoFasterCandidate);
            assert_eq!(oracle_refuted_count, 1);
            assert_eq!(proof_failed_count, 0);
            assert_eq!(bench_rejected_count, 2);
            assert!(run.winner_lean_module().is_none());
        }
        SynthesisVerdict::Promoted { winner, .. } => {
            panic!("slower candidate {winner} was promoted past InterleavedABBenchGate!");
        }
    }
}

#[test]
fn silicon_cost_ranking_prefers_csel_over_xor_mask_across_all_microarches() {
    let arches = [
        MicroArch::AppleMSeries,
        MicroArch::ArmNeoverse,
        MicroArch::X86_64Generic,
    ];
    let objectives = [
        CostObjective::MinCycles,
        CostObjective::MinUops,
        CostObjective::MinBytes,
        CostObjective::MaxComplexity,
    ];

    let mut a = 0usize;
    while a < arches.len() {
        let arch = arches[a];
        let bundle = match branchless_min_u64_bundle(arch) {
            Ok(b) => b,
            Err(err) => panic!("failed building min bundle: {err:?}"),
        };
        let cands = bundle.candidates.as_slice();
        let xor_cost = estimate_silicon_cost(&cands[1].expr, arch);
        let csel_cost = estimate_silicon_cost(&cands[2].expr, arch);
        let spec_cost = estimate_silicon_cost(&bundle.spec.spec_body, arch);

        let delta = match SiliconCost::diff(&spec_cost, &csel_cost) {
            Ok(d) => d,
            Err(err) => panic!("silicon diff failed: {err:?}"),
        };
        assert!(delta.is_strictly_better());
        assert!(delta.uops_delta < 0);
        assert!(delta.critical_path_delta < 0);
        assert!(delta.code_bytes_delta < 0);
        assert!(delta.composite_score_delta < 0);

        let mut o = 0usize;
        while o < objectives.len() {
            assert!(
                objectives[o].compare(&csel_cost, &xor_cost).is_lt(),
                "expected CSEL to beat XOR-mask under {:?} on {:?}",
                objectives[o],
                arch
            );
            o += 1;
        }
        a += 1;
    }
}

#[test]
fn eval_interleaved_runner_refuses_precondition_violating_sample_inputs() {
    let bundle = match align_up_pow2_u64_bundle(MicroArch::AppleMSeries) {
        Ok(b) => b,
        Err(err) => panic!("failed building align_up bundle: {err:?}"),
    };
    let cand = &bundle.candidates.as_slice()[1];
    let bench = match InterleavedBench::new(test_pipeline_config().bench) {
        Ok(b) => b,
        Err(err) => panic!("bench init failed: {err:?}"),
    };
    let spec_cost = estimate_silicon_cost(&bundle.spec.spec_body, MicroArch::AppleMSeries);
    let cand_cost = estimate_silicon_cost(&cand.expr, MicroArch::AppleMSeries);
    let mut clock = SyntheticClock::new(1_000, 1);
    // align = 3 is NOT a power of two -> violates `AlignUpNoOverflow`.
    let mut bad_runner = EvalInterleavedRunner { sample_inputs: [10, 3, 0, 0, 0, 0, 0, 0] };
    let res = bad_runner.run_pair(
        &bench,
        &mut clock,
        &bundle.spec,
        cand,
        spec_cost,
        cand_cost,
    );
    assert!(matches!(res, Err(BenchError::InvalidConfig { .. })));
}
