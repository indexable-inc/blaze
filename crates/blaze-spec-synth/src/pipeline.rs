//! End-to-End Spec Synthesis Pipeline (`src/pipeline.rs`).
//!
//! Drives the complete verified synthesis lifecycle in pure `#![no_std]` sans-IO code:
//! `SpecDecl -> CandidateSet -> DiffOracleFilter -> CostRank (blaze-bench SiliconCost) ->
//!  EmitLeanProof -> VerifyProofReceipt -> InterleavedABBenchGate -> SynthesisVerdict::Promoted`.

use blaze_bench::{
    BenchConfig, BenchError, BenchRunResult, BenchVerdict, ClockSource, DEFAULT_SEED,
    InterleavedBench, NoisyVmClock, SiliconCost, SiliconDelta, SiliconError, SyntheticClock,
};

use crate::lean_proof::{
    EXPECTED_LEAN_VERSION, LeanEmitError, LeanProofModule, ProofReceiptClaim, ProofVerifyError,
    VerifiedProofReceipt, audit_lean_source, emit_lean_proof_into, verify_proof_receipt,
};
use crate::oracle::{OracleConfig, OracleError, OracleVerdict, run_differential_oracle};
use crate::spec::{MAX_ARITY, SpecDecl, SpecError, SpecExpr, estimate_silicon_cost, eval_spec};

/// Maximum number of candidate implementations evaluated in one [`CandidateSet`].
pub const MAX_CANDIDATES: usize = 16;

/// Classification of a candidate implementation strategy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CandidateStrategy {
    /// SIMD-Within-A-Register bit-parallel arithmetic (e.g. Mycroft SWAR zero-byte scan).
    Swar,
    /// Branchless bit-manipulation or `CSEL`/`CMOV` lowering.
    Branchless,
    /// Shift + bitmask lowering replacing division/modulo/alignment arithmetic.
    ShiftMask,
    /// Strength reduction (e.g. `udiv (1 << k)` -> `lshr k`).
    StrengthReduced,
    /// Algebraic identity or reassociation rewrite.
    Algebraic,
    /// Intentionally-buggy decoy used to test differential oracle and verification gates.
    Decoy,
}

/// One candidate implementation competing to replace a [`SpecDecl::spec_body`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Candidate {
    pub name: &'static str,
    pub strategy: CandidateStrategy,
    pub expr: SpecExpr,
}

impl Candidate {
    /// Empty sentinel candidate for zero-allocation stack arrays.
    pub const fn empty() -> Self {
        Self {
            name: "",
            strategy: CandidateStrategy::Algebraic,
            expr: SpecExpr::zero(),
        }
    }
}

/// Zero-allocation fixed-capacity collection of candidate implementations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CandidateSet {
    items: [Candidate; MAX_CANDIDATES],
    len: usize,
}

impl Default for CandidateSet {
    fn default() -> Self {
        Self::new()
    }
}

impl CandidateSet {
    /// Creates an empty candidate set.
    pub const fn new() -> Self {
        Self {
            items: [Candidate::empty(); MAX_CANDIDATES],
            len: 0,
        }
    }

    /// Adds a candidate implementation to the set.
    pub fn push(&mut self, candidate: &Candidate) -> Result<(), PipelineError> {
        if self.len >= MAX_CANDIDATES {
            return Err(PipelineError::TooManyCandidates { max: MAX_CANDIDATES });
        }
        self.items[self.len] = *candidate;
        self.len += 1;
        Ok(())
    }

    /// Number of registered candidates.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True when the set contains zero candidates.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Active slice of registered candidates.
    #[inline]
    pub fn as_slice(&self) -> &[Candidate] {
        &self.items[..self.len]
    }
}

/// Final stage reached by one candidate inside [`SpecSynthPipeline::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CandidateStage {
    /// Candidate was eliminated by [`run_differential_oracle`] with a counterexample.
    OracleRefuted,
    /// Candidate passed the oracle but regressed static [`SiliconCost`] / code bytes.
    CostRegressed,
    /// Candidate passed oracle and cost filter and was queued in cost-ranked order (not needed
    /// once a higher-ranked candidate was promoted).
    PassedOracle,
    /// Candidate passed oracle and cost filter, but Lean 4 proof emission failed.
    ProofEmitFailed(LeanEmitError),
    /// Emitted Lean 4 proof failed receipt verification or checker execution.
    ProofVerifyFailed(ProofVerifyError),
    /// Candidate was Lean-verified, but did not satisfy the interleaved A/B promotion gate
    /// (either verdict was not `Faster`, or `speedup_bps < policy.min_speedup_bps`).
    BenchRejected { bench_verdict: BenchVerdict, speedup_bps: i64 },
    /// Candidate passed every gate and was promoted as winner.
    Promoted,
}

/// Per-candidate audit record captured during [`SpecSynthPipeline::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CandidateEvaluation {
    pub name: &'static str,
    pub strategy: CandidateStrategy,
    pub oracle_verdict: OracleVerdict,
    pub silicon_cost: SiliconCost,
    pub silicon_delta: SiliconDelta,
    pub stage_reached: CandidateStage,
}

/// Reason why [`SynthesisVerdict::NotPromoted`] was returned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RejectionReason {
    /// Every candidate failed the differential oracle.
    AllOracleRefuted,
    /// Sound candidates existed, but every sound candidate regressed static silicon cost.
    AllCostRegressed,
    /// Sound, cost-acceptable candidates existed, but none passed Lean 4 proof verification.
    AllProofsFailed,
    /// Verified candidates existed, but none achieved a statistically significant A/B speedup.
    NoFasterCandidate,
}

/// Final synthesis promotion decision returned inside [`SynthesisRun`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthesisVerdict {
    /// A candidate passed differential oracle, cost ranking, Lean 4 proof emission +
    /// cryptographic receipt verification, AND interleaved A/B benchmark gating.
    Promoted {
        winner: &'static str,
        lean_theorem: VerifiedProofReceipt,
        speedup_bps: i64,
        silicon_delta: SiliconDelta,
    },
    /// No candidate survived every verification and performance gate.
    NotPromoted {
        reason: RejectionReason,
        oracle_refuted_count: u16,
        proof_failed_count: u16,
        bench_rejected_count: u16,
    },
}

/// Typed pipeline error for invalid inputs or driver/clock failures.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PipelineError {
    /// Candidate set exceeded [`MAX_CANDIDATES`].
    TooManyCandidates { max: usize },
    /// Candidate set was empty.
    EmptyCandidateSet,
    /// Specification or candidate failed structural validation.
    Spec(SpecError),
    /// Differential oracle returned a validation error.
    Oracle(OracleError),
    /// Silicon cost comparison failed (e.g. mismatched microarchitecture).
    Silicon(SiliconError),
    /// Lean 4 emission failed unexpectedly before verification.
    LeanEmit(LeanEmitError),
    /// Interleaved A/B benchmark harness returned an invalid config or clock error.
    Bench(BenchError),
}

/// Pluggable sans-IO Lean 4 proof verifier seam (Rule 75 / Rule 78).
///
/// Production drivers invoke `lean` (`leanprover/lean4:v4.35.0`) on `module.as_str()` and return
/// a [`ProofReceiptClaim`]; deterministic tests can inject [`StructuralLeanReceiptVerifier`] or
/// [`RejectingProofVerifier`].
pub trait ProofVerifier {
    fn verify(&mut self, module: &LeanProofModule) -> Result<ProofReceiptClaim, ProofVerifyError>;
}

/// Offline structural Lean 4 verifier auditing syntax anchors, zero banned tokens, and live
/// BLAKE3 source digest before issuing a deterministic [`ProofReceiptClaim`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StructuralLeanReceiptVerifier;

impl ProofVerifier for StructuralLeanReceiptVerifier {
    fn verify(&mut self, module: &LeanProofModule) -> Result<ProofReceiptClaim, ProofVerifyError> {
        audit_lean_source(module.as_str())?;
        let digest = blaze_blake3::hash(module.source.as_bytes());
        Ok(ProofReceiptClaim {
            lean_version: EXPECTED_LEAN_VERSION,
            exit_ok: true,
            claimed_source_digest: digest,
            heartbeats_used: 4_096,
        })
    }
}

/// Adversarial verifier that unconditionally rejects every proof claim (used to verify that
/// [`SpecSynthPipeline`] never promotes an unverified candidate).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RejectingProofVerifier;

impl ProofVerifier for RejectingProofVerifier {
    fn verify(&mut self, module: &LeanProofModule) -> Result<ProofReceiptClaim, ProofVerifyError> {
        Ok(ProofReceiptClaim {
            lean_version: EXPECTED_LEAN_VERSION,
            exit_ok: false,
            claimed_source_digest: module.source_digest,
            heartbeats_used: 200_000,
        })
    }
}

/// Pluggable interleaved A/B benchmark runner seam over [`blaze_bench::InterleavedBench`].
pub trait BenchRunner<C: ClockSource> {
    fn run_pair(
        &mut self,
        bench: &InterleavedBench,
        clock: &mut C,
        spec: &SpecDecl,
        candidate: &Candidate,
        spec_silicon: SiliconCost,
        cand_silicon: SiliconCost,
    ) -> Result<BenchRunResult, BenchError>;
}

/// Concrete [`BenchRunner`] that directly executes [`eval_spec`] on `spec.spec_body` vs
/// `candidate.expr` over deterministic valid inputs inside [`InterleavedBench::run`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EvalInterleavedRunner {
    pub sample_inputs: [u64; MAX_ARITY],
}

impl Default for EvalInterleavedRunner {
    fn default() -> Self {
        Self { sample_inputs: [0x1234_5678_9ABC_DEF0, 8, 16, 32, 64, 128, 256, 512] }
    }
}

impl<C: ClockSource> BenchRunner<C> for EvalInterleavedRunner {
    fn run_pair(
        &mut self,
        bench: &InterleavedBench,
        clock: &mut C,
        spec: &SpecDecl,
        candidate: &Candidate,
        spec_silicon: SiliconCost,
        cand_silicon: SiliconCost,
    ) -> Result<BenchRunResult, BenchError> {
        let arity = usize::from(spec.arity).min(MAX_ARITY);
        let env = &self.sample_inputs[..arity];
        if !spec.requires.holds(env) {
            return Err(BenchError::InvalidConfig {
                reason: "EvalInterleavedRunner sample_inputs violate spec.requires",
            });
        }
        bench.run(
            clock,
            || eval_spec(&spec.spec_body, env),
            || eval_spec(&candidate.expr, env),
            Some(spec_silicon),
            Some(cand_silicon),
        )
    }
}

/// Deterministic [`BenchRunner`] for [`NoisyVmClock`] and [`SyntheticClock`] advancing virtual
/// time proportionally to each expression's exact [`SiliconCost::composite_score`] (with an exact
/// integer basis-point multiplier for negative-gate testing), exercising full counterbalanced
/// `AB/BA` noise cancellation and Wilcoxon/bootstrap statistics with zero OS sleeps.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SiliconModeledBenchRunner {
    /// Virtual nanoseconds charged per `1000` composite-score units (default `100`).
    pub ns_per_kscore: u64,
    /// Exact integer multiplier in basis points applied to candidate runtime (`10_000` = `1.00x`
    /// exact silicon ratio; `40_000` = `4.00x` slowdown for negative A/B gate tests).
    pub candidate_slowdown_bps: u64,
}

impl Default for SiliconModeledBenchRunner {
    fn default() -> Self {
        Self::standard()
    }
}

impl SiliconModeledBenchRunner {
    /// Standard deterministic silicon-proportional timing model (`100 ns / 1000 score`, `1.00x`).
    pub const fn standard() -> Self {
        Self {
            ns_per_kscore: 100,
            candidate_slowdown_bps: 10_000,
        }
    }

    /// Computes consistent `(baseline_ns, candidate_ns)` from exact composite silicon scores.
    #[inline]
    fn modeled_pair_ns(&self, spec_silicon: SiliconCost, cand_silicon: SiliconCost) -> (u64, u64) {
        let scale = self.ns_per_kscore.max(1);
        let base_score = spec_silicon.composite_score().max(1);
        let cand_score = cand_silicon.composite_score().max(1);
        let base_ns = base_score.saturating_mul(scale).div_ceil(1_000).max(1);
        let raw_cand_ns = cand_score.saturating_mul(scale).div_ceil(1_000).max(1);
        let cand_ns = raw_cand_ns
            .saturating_mul(self.candidate_slowdown_bps.max(1))
            .div_ceil(10_000)
            .max(1);
        (base_ns, cand_ns)
    }
}

/// Converts a `u64` into `f64` without `as` casts (exact for all values `< 2^53`).
fn u64_to_f64_no_cast(v: u64) -> f64 {
    let hi = u32::from_le_bytes([
        v.to_le_bytes()[4],
        v.to_le_bytes()[5],
        v.to_le_bytes()[6],
        v.to_le_bytes()[7],
    ]);
    let lo = u32::from_le_bytes([
        v.to_le_bytes()[0],
        v.to_le_bytes()[1],
        v.to_le_bytes()[2],
        v.to_le_bytes()[3],
    ]);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

impl BenchRunner<NoisyVmClock> for SiliconModeledBenchRunner {
    fn run_pair(
        &mut self,
        bench: &InterleavedBench,
        clock: &mut NoisyVmClock,
        _spec: &SpecDecl,
        _candidate: &Candidate,
        spec_silicon: SiliconCost,
        cand_silicon: SiliconCost,
    ) -> Result<BenchRunResult, BenchError> {
        let (base_u64, cand_u64) = self.modeled_pair_ns(spec_silicon, cand_silicon);
        let base_ns = u64_to_f64_no_cast(base_u64);
        let cand_ns = u64_to_f64_no_cast(cand_u64);

        bench.run_with_clock(
            clock,
            |clk| {
                clk.record_work(base_ns);
                base_u64
            },
            |clk| {
                clk.record_work(cand_ns);
                cand_u64
            },
            Some(spec_silicon),
            Some(cand_silicon),
        )
    }
}

impl BenchRunner<SyntheticClock> for SiliconModeledBenchRunner {
    fn run_pair(
        &mut self,
        bench: &InterleavedBench,
        clock: &mut SyntheticClock,
        _spec: &SpecDecl,
        _candidate: &Candidate,
        spec_silicon: SiliconCost,
        cand_silicon: SiliconCost,
    ) -> Result<BenchRunResult, BenchError> {
        let (base_ns, cand_ns) = self.modeled_pair_ns(spec_silicon, cand_silicon);

        bench.run_with_clock(
            clock,
            |clk| {
                clk.advance_ns(base_ns);
                base_ns
            },
            |clk| {
                clk.advance_ns(cand_ns);
                cand_ns
            },
            Some(spec_silicon),
            Some(cand_silicon),
        )
    }
}

/// Configuration for [`SpecSynthPipeline`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PipelineConfig {
    /// Differential oracle configuration (seed, random vector budget, shrink steps).
    pub oracle: OracleConfig,
    /// Interleaved A/B benchmark configuration and statistical/silicon gate policy.
    pub bench: BenchConfig,
    /// When `true`, candidates that regress static [`SiliconCost`] or code size are pruned
    /// before emitting Lean 4 proof obligations.
    pub prune_cost_regressions: bool,
}

impl Default for PipelineConfig {
    fn default() -> Self {
        Self::standard()
    }
}

impl PipelineConfig {
    /// Production default pipeline configuration.
    pub const fn standard() -> Self {
        Self {
            oracle: OracleConfig::standard(),
            bench: BenchConfig::standard(DEFAULT_SEED),
            prune_cost_regressions: true,
        }
    }
}

/// Complete audit trail and result returned by [`SpecSynthPipeline::synthesize`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SynthesisRun {
    pub spec_name: &'static str,
    pub spec_silicon: SiliconCost,
    pub verdict: SynthesisVerdict,
    evaluations: [Option<CandidateEvaluation>; MAX_CANDIDATES],
    evaluation_count: usize,
    has_lean_module: bool,
    lean_module: LeanProofModule,
    pub winner_bench: Option<BenchRunResult>,
}

impl SynthesisRun {
    /// Number of candidate evaluations recorded in this run.
    #[inline]
    pub const fn evaluation_count(&self) -> usize {
        self.evaluation_count
    }

    /// Looks up the per-candidate evaluation record at `index`.
    #[inline]
    pub fn evaluation(&self, index: usize) -> Option<&CandidateEvaluation> {
        if index < self.evaluation_count {
            self.evaluations[index].as_ref()
        } else {
            None
        }
    }

    /// Emitted and verified Lean 4 proof module for the promoted winner, if any.
    #[inline]
    pub fn winner_lean_module(&self) -> Option<&LeanProofModule> {
        if self.has_lean_module {
            Some(&self.lean_module)
        } else {
            None
        }
    }
}

/// End-to-end Spec-First Verified Synthesis Engine.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SpecSynthPipeline {
    config: PipelineConfig,
}

impl SpecSynthPipeline {
    /// Constructs a validated synthesis pipeline from `config`.
    pub fn new(config: PipelineConfig) -> Result<Self, PipelineError> {
        config.bench.validate().map_err(PipelineError::Bench)?;
        Ok(Self { config })
    }

    /// Accesses the validated [`PipelineConfig`].
    #[inline]
    pub const fn config(&self) -> &PipelineConfig {
        &self.config
    }

    /// Executes the full 6-stage synthesis pipeline:
    /// 1. Validate `spec` and `candidates`
    /// 2. `DiffOracleFilter`: reject unsound candidates with minimal counterexamples
    /// 3. `CostRank`: score with [`blaze_bench::SiliconCost`] and sort by `spec.objective`
    /// 4. `EmitLeanProof`: emit self-contained Lean 4.35.0 `BlazeSemantics.Air` theorem module
    /// 5. `VerifyProofReceipt`: check Lean receipt + BLAKE3 binding + zero banned tokens
    /// 6. `InterleavedABBenchGate`: prove statistically significant runtime speedup via
    ///    [`blaze_bench::InterleavedBench`] before returning [`SynthesisVerdict::Promoted`]
    pub fn synthesize<C, V, R>(
        &self,
        spec: &SpecDecl,
        candidates: &CandidateSet,
        verifier: &mut V,
        runner: &mut R,
        clock: &mut C,
    ) -> Result<SynthesisRun, PipelineError>
    where
        C: ClockSource,
        V: ProofVerifier,
        R: BenchRunner<C>,
    {
        spec.validate().map_err(PipelineError::Spec)?;
        if candidates.is_empty() {
            return Err(PipelineError::EmptyCandidateSet);
        }

        let spec_silicon = estimate_silicon_cost(&spec.spec_body, spec.chip);
        let bench = InterleavedBench::new(self.config.bench).map_err(PipelineError::Bench)?;

        let cand_slice = candidates.as_slice();
        let mut evaluations: [Option<CandidateEvaluation>; MAX_CANDIDATES] =
            [None; MAX_CANDIDATES];
        let mut cand_costs = [SiliconCost::empty(spec.chip); MAX_CANDIDATES];
        let mut cand_deltas = [SiliconDelta {
            arch: spec.chip,
            inst_delta: 0,
            uops_delta: 0,
            critical_path_delta: 0,
            throughput_milli_delta: 0,
            code_bytes_delta: 0,
            composite_score_delta: 0,
        }; MAX_CANDIDATES];
        let mut survivors = [0usize; MAX_CANDIDATES];
        let mut survivor_count = 0usize;
        let mut oracle_refuted_count = 0u16;
        let mut cost_regressed_count = 0u16;

        // Stage 1: DiffOracleFilter + static SiliconCost evaluation.
        let mut i = 0usize;
        while i < cand_slice.len() {
            let cand = &cand_slice[i];
            cand.expr.validate(spec.arity).map_err(PipelineError::Spec)?;

            let oracle_verdict =
                run_differential_oracle(spec, &cand.expr, &self.config.oracle)
                    .map_err(PipelineError::Oracle)?;
            let cand_silicon = estimate_silicon_cost(&cand.expr, spec.chip);
            let silicon_delta = SiliconCost::diff(&spec_silicon, &cand_silicon)
                .map_err(PipelineError::Silicon)?;
            cand_costs[i] = cand_silicon;
            cand_deltas[i] = silicon_delta;

            let stage_reached = match oracle_verdict {
                OracleVerdict::Refuted { .. } => {
                    oracle_refuted_count = oracle_refuted_count.saturating_add(1);
                    CandidateStage::OracleRefuted
                }
                OracleVerdict::Passed { .. } => {
                    if self.config.prune_cost_regressions
                        && !silicon_delta
                            .is_non_worse(self.config.bench.policy.max_code_bytes_regression)
                    {
                        cost_regressed_count = cost_regressed_count.saturating_add(1);
                        CandidateStage::CostRegressed
                    } else {
                        survivors[survivor_count] = i;
                        survivor_count += 1;
                        CandidateStage::PassedOracle
                    }
                }
            };

            evaluations[i] = Some(CandidateEvaluation {
                name: cand.name,
                strategy: cand.strategy,
                oracle_verdict,
                silicon_cost: cand_silicon,
                silicon_delta,
                stage_reached,
            });
            i += 1;
        }

        // Stage 2: CostRank — deterministic insertion sort of oracle survivors under spec.objective.
        let mut a = 1usize;
        while a < survivor_count {
            let key_idx = survivors[a];
            let key_cost = cand_costs[key_idx];
            let mut b = a;
            while b > 0 {
                let prev_idx = survivors[b - 1];
                let prev_cost = cand_costs[prev_idx];
                if spec.objective.compare(&key_cost, &prev_cost).is_lt() {
                    survivors[b] = prev_idx;
                    b -= 1;
                } else {
                    break;
                }
            }
            survivors[b] = key_idx;
            a += 1;
        }

        // Stages 3..5: EmitLeanProof -> VerifyProofReceipt -> InterleavedABBenchGate.
        let mut proof_failed_count = 0u16;
        let mut bench_rejected_count = 0u16;
        let mut lean_module = LeanProofModule::empty();

        let mut s = 0usize;
        while s < survivor_count {
            let idx = survivors[s];
            let cand = &cand_slice[idx];
            let cand_silicon = cand_costs[idx];
            let silicon_delta = cand_deltas[idx];

            // Stage 3: EmitLeanProof.
            if let Err(emit_err) =
                emit_lean_proof_into(spec, cand.name, &cand.expr, &mut lean_module)
            {
                proof_failed_count = proof_failed_count.saturating_add(1);
                if let Some(ev) = evaluations[idx].as_mut() {
                    ev.stage_reached = CandidateStage::ProofEmitFailed(emit_err);
                }
                s += 1;
                continue;
            }

            // Stage 4: VerifyProofReceipt.
            let claim = match verifier.verify(&lean_module) {
                Ok(c) => c,
                Err(verify_err) => {
                    proof_failed_count = proof_failed_count.saturating_add(1);
                    if let Some(ev) = evaluations[idx].as_mut() {
                        ev.stage_reached = CandidateStage::ProofVerifyFailed(verify_err);
                    }
                    s += 1;
                    continue;
                }
            };
            let receipt = match verify_proof_receipt(spec, &cand.expr, &lean_module, &claim) {
                Ok(r) => r,
                Err(verify_err) => {
                    proof_failed_count = proof_failed_count.saturating_add(1);
                    if let Some(ev) = evaluations[idx].as_mut() {
                        ev.stage_reached = CandidateStage::ProofVerifyFailed(verify_err);
                    }
                    s += 1;
                    continue;
                }
            };

            // Stage 5: InterleavedABBenchGate via blaze-bench.
            let bench_res =
                runner
                    .run_pair(&bench, clock, spec, cand, spec_silicon, cand_silicon)
                    .map_err(PipelineError::Bench)?;

            if bench_res.stats.verdict == BenchVerdict::Faster
                && bench_res.stats.speedup_bps >= self.config.bench.policy.min_speedup_bps
            {
                if let Some(ev) = evaluations[idx].as_mut() {
                    ev.stage_reached = CandidateStage::Promoted;
                }
                return Ok(SynthesisRun {
                    spec_name: spec.name,
                    spec_silicon,
                    verdict: SynthesisVerdict::Promoted {
                        winner: cand.name,
                        lean_theorem: receipt,
                        speedup_bps: bench_res.stats.speedup_bps,
                        silicon_delta,
                    },
                    evaluations,
                    evaluation_count: cand_slice.len(),
                    has_lean_module: true,
                    lean_module,
                    winner_bench: Some(bench_res),
                });
            }

            bench_rejected_count = bench_rejected_count.saturating_add(1);
            if let Some(ev) = evaluations[idx].as_mut() {
                ev.stage_reached = CandidateStage::BenchRejected {
                    bench_verdict: bench_res.stats.verdict,
                    speedup_bps: bench_res.stats.speedup_bps,
                };
            }
            s += 1;
        }

        let reason = if bench_rejected_count > 0 {
            RejectionReason::NoFasterCandidate
        } else if proof_failed_count > 0 {
            RejectionReason::AllProofsFailed
        } else if cost_regressed_count > 0 {
            RejectionReason::AllCostRegressed
        } else {
            RejectionReason::AllOracleRefuted
        };

        Ok(SynthesisRun {
            spec_name: spec.name,
            spec_silicon,
            verdict: SynthesisVerdict::NotPromoted {
                reason,
                oracle_refuted_count,
                proof_failed_count,
                bench_rejected_count,
            },
            evaluations,
            evaluation_count: cand_slice.len(),
            has_lean_module: false,
            lean_module: LeanProofModule::empty(),
            winner_bench: None,
        })
    }
}
