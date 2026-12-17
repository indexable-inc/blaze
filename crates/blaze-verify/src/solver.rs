//! Fast in-process deductive solver combining:
//!
//! 1. **Exact Integer Difference Logic (`QF_IDL`)** via Bellman-Ford negative-cycle detection
//!    over a bounded difference graph (`v - u <= w`, `i128` weights, sound & complete over `ℤ`).
//! 2. **0-Slack Tarjan/Kosaraju SCC Equality Detection + Congruence Closure** (`a == b ==> f(a) == f(b)`,
//!    `a == b ==> len(a) == len(b)`, `a == b && c == d ==> g(a, c) == g(b, d)`) with Ackermann
//!    split-on-demand.
//! 3. **Disequality Propagation & Complete Split-on-Demand** (`x != y` contradiction detection via
//!    entailed equalities + exact integer split `x <= y - 1 || y <= x - 1`).
//! 4. **Sound Interval Arithmetic & Backward Interval Tightening** for multi-variable linear sums
//!    (`0 <= a <= 1000 && 0 <= b <= 1000 ==> a + b <= 2000`) and bounded non-linear terms.
//! 5. **Self-Checking Counterexamples & Proof Witnesses**:
//!    - Every [`Verdict::Counterexample`] is evaluated directly against the original predicate via
//!      [`VerifyIr::eval_pred`] before being returned (zero spurious counterexamples).
//!    - Every [`Verdict::Proved`] carries a private-constructor [`VerifiedProof`] (Rule 74
//!      `verify-once`) with a BLAKE3 [`ProofDigest`] and zero-cost [`AssumeWitness`] for `Op::Assume`.
//!    - Non-linear or budget-exceeded obligations ALWAYS return [`Verdict::Unknown`] (Rule 3).

#![blaze::sans_io]

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, Vec as OwnVec, replace_linear};

use crate::hint::{ProofHint, loop_hint, synthesize_proof_hint};
use crate::ir::{
    CmpOp, Expr, ExprId, FnContract, FuncSymId, Model, ModelBinding, ModelKey, Pred, PredId,
    ProveBudget, StepBudget, VarId, VerifyError, VerifyIr, VerifyLimits,
};
use crate::plant::VerifyPlant;
use crate::proof_db::SpecDigest;
use crate::spec::{SpecDef, SpecEnv, UnfoldFuel, first_opaque, instantiate_spec_definitions};
use crate::rewrite::{Node, children, lower_ite_and_bool_terms};
pub use crate::vc::{PruneStats, TheorySlice};
use crate::vc::{
    PrunedObligation, TheoryPartition, VcKind, VcObligation, VcSet, generate_vcs_budgeted,
    partition_obligations_by_theory, prune_and_isolate_context,
};

const DOMAIN_PROOF_DIGEST: &str = "blaze-verify v1 verified-proof";

/// Content-addressed BLAKE3 digest of a verified obligation or function contract.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ProofDigest(pub [u8; 32]);

impl ProofDigest {
    /// The same standalone goal commitment is used at proof creation and replay.
    pub(crate) fn predicate(ir: &VerifyIr<'_>, pred: PredId) -> Result<Self, VerifyError> {
        let mut hasher = blaze_blake3::Hasher::new_derive_key(DOMAIN_PROOF_DIGEST);
        ir.hash_pred_into(pred, &mut hasher, 0)?;
        Ok(Self(hasher.finalize()))
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Zero-cost witness derived exclusively from a [`VerifiedProof`], ready to feed LIR `Op::Assume`
/// (Rule 74 `verify-once`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AssumeWitness {
    digest: ProofDigest,
    pub(crate) contract: Option<SpecDigest>,
    pub(crate) requires: Option<ProofDigest>,
    pub(crate) ensures: Option<ProofDigest>,
}

impl AssumeWitness {
    /// Digest binding this witness to the proved obligation/contract.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Unforgeable proof token constructed ONLY by `blaze-verify`'s solver when every branch of
/// every verification condition is mathematically refuted (Rule 74 `verify-once`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedProof {
    digest: ProofDigest,
    binding: Option<(SpecDigest, ProofDigest, ProofDigest)>,
    vc_count: u32,
    steps_used: u32,
    prune_stats: PruneStats,
}

impl VerifiedProof {
    #[inline]
    const fn mint(
        digest: ProofDigest,
        vc_count: u32,
        steps_used: u32,
        prune_stats: PruneStats,
    ) -> VerifiedProof {
        VerifiedProof { digest, binding: None, vc_count, steps_used, prune_stats }
    }

    /// Content-addressed BLAKE3 digest of the proved predicate(s).
    #[inline]
    pub const fn digest(&self) -> ProofDigest {
        self.digest
    }

    /// Number of verification conditions discharged by this proof.
    #[inline]
    pub const fn vc_count(&self) -> u32 {
        self.vc_count
    }

    /// Total deterministic step-budget units consumed.
    #[inline]
    pub const fn steps_used(&self) -> u32 {
        self.steps_used
    }

    /// Aggregate unreachable-context pruning statistics recorded while proving.
    #[inline]
    pub const fn prune_stats(&self) -> PruneStats {
        self.prune_stats
    }

    /// Extracts a zero-cost [`AssumeWitness`] for downstream `Op::Assume` lowering.
    #[inline]
    pub const fn assume_witness(&self) -> AssumeWitness {
        let (contract, requires, ensures) = match self.binding {
            Some((c, r, e)) => (Some(c), Some(r), Some(e)),
            None => (None, None, None),
        };
        AssumeWitness { digest: self.digest, contract, requires, ensures }
    }
}

/// Explicit reason why the solver returned [`Verdict::Unknown`] (Rule 3 `no-fallback`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnknownReason {
    /// A remaining spec application prevents validating the model at this depth.
    SpecFuelExhausted { fuel_tried: u8, residual_spec: FuncSymId },
    /// Formula contains non-linear arithmetic not decidable by interval bounds.
    NonLinear,
    /// Formula contains general multi-variable linear arithmetic outside the difference/interval fragment.
    NonDifferenceIncomplete,
    /// Unified step budget exhausted (Rule 18 `bounded-progress`).
    StepBudgetExhausted { used: u32, limit: u32 },
    /// Tableau/case-split branch cap exhausted (Rule 18 `bounded-progress`).
    BranchBudgetExhausted { branches: u32, limit: u32 },
    /// AST depth cap exceeded.
    DepthExceeded { depth: u32, limit: u32 },
    /// Difference-graph edge weight or potential overflowed `i128`.
    WeightOverflow,
    /// Backing allocator refused an allocation.
    AllocFailure,
    /// Underlying IR or VC error.
    IrError(VerifyError),
}

impl UnknownReason {
    /// Short static name for diagnostics and simulation reports.
    #[inline]
    pub const fn tag(self) -> &'static str {
        match self {
            UnknownReason::SpecFuelExhausted { .. } => "spec_fuel_exhausted",
            UnknownReason::NonLinear => "non_linear",
            UnknownReason::NonDifferenceIncomplete => "non_difference_incomplete",
            UnknownReason::StepBudgetExhausted { .. } => "step_budget_exhausted",
            UnknownReason::BranchBudgetExhausted { .. } => "branch_budget_exhausted",
            UnknownReason::DepthExceeded { .. } => "depth_exceeded",
            UnknownReason::WeightOverflow => "weight_overflow",
            UnknownReason::AllocFailure => "alloc_failure",
            UnknownReason::IrError(_) => "ir_error",
        }
    }
}

/// Result of verifying a single predicate or an entire [`FnContract`].
///
/// Stores zero allocators; call [`Verdict::free`] or [`DropWith::drop_with`] to release any
/// counterexample [`Model`].
#[derive(Debug)]
pub enum Verdict<'id> {
    /// Proved valid for ALL integer assignments within variable sorts (unbounded over `ℤ`).
    Proved(VerifiedProof),
    /// Concrete self-verified counterexample falsifying `failing_vc` (or the standalone predicate).
    Counterexample {
        failing_vc: Option<VcObligation>,
        model: Model<'id>,
        steps_used: u32,
    },
    /// Solver could not soundly decide the obligation (never silently assumed true).
    Unknown {
        failing_vc: Option<VcObligation>,
        reason: UnknownReason,
        hint: ProofHint,
        steps_used: u32,
    },
}

impl<'id> Verdict<'id> {
    /// Actionable guidance for an undecided obligation.
    pub fn proof_hint(&self) -> Option<&ProofHint> {
        match self {
            Verdict::Unknown { hint, .. } => Some(hint),
            Verdict::Proved(_) | Verdict::Counterexample { .. } => None,
        }
    }

    /// Returns `Some(&VerifiedProof)` if proved.
    #[inline]
    pub fn proof(&self) -> Option<&VerifiedProof> {
        match self {
            Verdict::Proved(p) => Some(p),
            Verdict::Counterexample { .. } | Verdict::Unknown { .. } => None,
        }
    }

    /// Returns `true` if `Verdict::Proved`.
    #[inline]
    pub fn is_proved(&self) -> bool {
        matches!(self, Verdict::Proved(_))
    }

    /// Returns `true` if `Verdict::Counterexample`.
    #[inline]
    pub fn is_counterexample(&self) -> bool {
        matches!(self, Verdict::Counterexample { .. })
    }

    /// Returns `true` if `Verdict::Unknown`.
    #[inline]
    pub fn is_unknown(&self) -> bool {
        matches!(self, Verdict::Unknown { .. })
    }

    /// Releases any counterexample allocation explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        match self {
            Verdict::Proved(_) | Verdict::Unknown { .. } => {}
            Verdict::Counterexample { model, .. } => model.free(alloc),
        }
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for Verdict<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Result of a modular proof. Only definitions actually opened by a query
/// contribute to its cache dependencies, in deterministic first-use order.
#[must_use]
pub struct SpecVerdict<'id> {
    pub verdict: Verdict<'id>,
    pub fuel: UnfoldFuel,
    pub unfolded_spec_digests: CompactVec<SpecDigest>,
    // Only a completed contract discharge can bind a signature to the proof
    // and its ordered dependencies. Standalone and termination queries cannot.
    contract: Option<(SpecDigest, ProofDigest)>,
}

impl<'id> SpecVerdict<'id> {
    fn commitment(proof: &VerifiedProof, definitions: &[SpecDigest]) -> ProofDigest {
        let mut hash = blaze_blake3::Hasher::new_derive_key("blaze-verify v1 contract discharge");
        hash.update(proof.digest().as_bytes());
        for digest in definitions {
            hash.update(digest.as_bytes());
        }
        ProofDigest(hash.finalize())
    }

    pub(crate) fn checked_contract(&self) -> Option<(SpecDigest, &VerifiedProof)> {
        let (signature, commitment) = self.contract?;
        let proof = self.verdict.proof()?;
        (Self::commitment(proof, self.unfolded_spec_digests.as_slice()) == commitment)
            .then_some((signature, proof))
    }

    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.verdict.free(alloc);
        self.unfolded_spec_digests.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for SpecVerdict<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// The module driver checks termination before admitting definitions here.
pub fn prove_pred_with_specs<'id>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<SpecVerdict<'id>, VerifyError> {
    let limits = ir.limits().with_budget(budget);
    let budget = ProveBudget::from_limits(limits, budget.seed);
    let mut steps = StepBudget::new(limits.max_steps);
    let mut conflicts = 0;
    let mut fuel = UnfoldFuel::One;
    loop {
        let attempt: Result<Option<SpecVerdict<'id>>, VerifyError> = (|| {
            let inst = instantiate_spec_definitions(ir, pred, env, fuel, &mut steps, alloc)?;
            let inst = LinearGuard::new(inst, |i: crate::SpecInstantiation<'id>| i.free(alloc));
            let lowered = lower_ite_and_bool_terms(ir, inst.pred, &mut steps, alloc)?;
            let answer = solve_pred(ir, lowered, budget, &mut steps, &mut conflicts, alloc, NoPlant).0;
            let mut answer = LinearGuard::new(answer, |v: Verdict<'id>| v.free(alloc));
            let residual = inst.residual_spec_sym;
            // A deeper unfolding can refine an incomplete arithmetic result
            // or a candidate model. Never mask a resource or IR failure as
            // spec fuel exhaustion, or repeat a query with no residual calls.
            let refinable = matches!(
                &*answer,
                Verdict::Counterexample { .. }
                    | Verdict::Unknown {
                        reason: UnknownReason::NonLinear | UnknownReason::NonDifferenceIncomplete,
                        ..
                    }
            );
            if fuel == UnfoldFuel::One && residual.is_some() && refinable {
                return Ok(None);
            }
            if refinable {
                // Guarded equations leave out-of-domain applications free even
                // when every definition was opened. Replay the original goal
                // before publishing a witness from the lowered formula.
                let valid = match &*answer {
                    Verdict::Counterexample { model, .. } => inst.unfold_count == 0
                        || ir.refutes_with_specs(pred, model, env, &mut steps)?,
                    Verdict::Unknown { .. } | Verdict::Proved(_) => false,
                };
                let problem = if let Some(sym) = residual {
                    if valid {
                        None
                    } else {
                        let reason = UnknownReason::SpecFuelExhausted {
                            fuel_tried: 2, residual_spec: sym,
                        };
                        let hint = synthesize_proof_hint(
                            ir, pred, reason, budget, u64::from(steps.used()), conflicts, alloc,
                        );
                        Some((reason, hint))
                    }
                } else if let Some(sym) = first_opaque(ir, inst.pred, env, &mut steps, alloc)? {
                    let reason = match &*answer {
                        Verdict::Unknown { reason, .. } => *reason,
                        Verdict::Counterexample { .. } | Verdict::Proved(_) =>
                            UnknownReason::NonDifferenceIncomplete,
                    };
                    Some((reason, ProofHint::missing_callee_contract(
                        ir.func_name(sym), "Add an ensures clause relating this result to its arguments.",
                    )))
                } else if answer.is_counterexample() && !valid {
                    Some((UnknownReason::NonDifferenceIncomplete, ProofHint::opaque_operation(
                        "specification counterexample could not be replayed",
                        "Check that each argument is in the domain of its specification.",
                    )))
                } else {
                    None
                };
                if let Some((reason, hint)) = problem {
                    let old = replace_linear(&mut *answer, Verdict::Unknown {
                        failing_vc: None, reason, hint, steps_used: steps.used(),
                    });
                    old.free(alloc);
                } else if let Verdict::Counterexample { steps_used, .. } = &mut *answer {
                    *steps_used = steps.used();
                }
            }
            let mut inst = LinearGuard::dismiss(inst);
            let unfolded_spec_digests = replace_linear(
                &mut inst.unfolded_spec_digests, CompactVec::new(),
            );
            inst.free(alloc);
            Ok(Some(SpecVerdict {
                verdict: LinearGuard::dismiss(answer), fuel, unfolded_spec_digests, contract: None,
            }))
        })();
        match attempt {
            Ok(Some(result)) => return Ok(result),
            Ok(None) => fuel = UnfoldFuel::Two,
            Err(VerifyError::StepBudgetExhausted { used, limit }) => {
                let reason = UnknownReason::StepBudgetExhausted { used, limit };
                let hint = synthesize_proof_hint(
                    ir, pred, reason, budget, u64::from(used), conflicts, alloc,
                );
                return Ok(SpecVerdict {
                    verdict: Verdict::Unknown { failing_vc: None, reason, hint, steps_used: used },
                    fuel,
                    unfolded_spec_digests: CompactVec::new(),
                    contract: None,
                });
            }
            Err(error) => return Err(error),
        }
    }
}

/// Discharge all obligations with a common dependency list, retaining the
/// precise precondition/decrease/continuation label on failure.
pub fn verify_contract_with_specs<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    env: &SpecEnv<'id>,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<SpecVerdict<'id>, VerifyError> {
    let limit = ir.limits().with_budget(budget).max_steps;
    let vcs = generate_vcs_budgeted(ir, contract, limit, alloc, NoPlant, Some(env))?;
    let mut digests = LinearGuard::new(CompactVec::new(), |v: CompactVec<SpecDigest>| {
        v.drop_with(*alloc.alloc());
    });
    let mut fuel = UnfoldFuel::Zero;
    let verdict = discharge_vcs(ir, vcs, Some(contract), limit, alloc, |ir, pred, remaining| {
        let budget = ProveBudget { step_fuel: u64::from(remaining), ..budget };
        let result = prove_pred_with_specs(ir, pred, env, budget, alloc)?;
        let result = LinearGuard::new(result, |r: SpecVerdict<'id>| r.free(alloc));
        fuel = fuel.max(result.fuel);
        for &digest in result.unfolded_spec_digests.as_slice() {
            if !digests.as_slice().contains(&digest) {
                with alloc = *alloc.alloc() { digests.try_push(digest) }
                    .map_err(|_| VerifyError::AllocFailure)?;
            }
        }
        let result = LinearGuard::dismiss(result);
        result.unfolded_spec_digests.drop_with(*alloc.alloc());
        Ok(result.verdict)
    })?;
    let verdict = LinearGuard::new(verdict, |v: Verdict<'id>| v.free(alloc));
    let binding = if let Some(proof) = verdict.proof() {
        let signature = SpecDigest::from_proof_contract(
            ir, ir.contract_params(contract), contract.requires, contract.ensures, contract.decreases,
        )?;
        Some((signature, SpecVerdict::commitment(proof, digests.as_slice())))
    } else {
        None
    };
    Ok(SpecVerdict {
        verdict: LinearGuard::dismiss(verdict),
        fuel,
        unfolded_spec_digests: LinearGuard::dismiss(digests),
        contract: binding,
    })
}

/// Termination must not depend on assuming the very recursive equations
/// whose consistency this proof establishes. Keep applications opaque here.
pub fn verify_spec_def_termination<'id>(
    ir: &mut VerifyIr<'id>,
    def: SpecDef,
    env: &SpecEnv<'id>,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<SpecVerdict<'id>, VerifyError> {
    let limits = ir.limits().with_budget(budget);
    let vcs = crate::vc::generate_spec_termination_vcs_budgeted(
        ir, def, env, limits.max_steps, alloc,
    )?;
    let budget = ProveBudget::from_limits(limits, budget.seed);
    let verdict = discharge_vcs(ir, vcs, None, limits.max_steps, alloc, |ir, pred, remaining| {
        let mut steps = StepBudget::new(remaining);
        let lowered = lower_ite_and_bool_terms(ir, pred, &mut steps, alloc)?;
        Ok(solve_pred(ir, lowered, budget, &mut steps, &mut 0, alloc, NoPlant).0)
    })?;
    Ok(SpecVerdict {
        verdict, fuel: UnfoldFuel::Zero, unfolded_spec_digests: CompactVec::new(), contract: None,
    })
}

/// Verifies an entire [`FnContract`] by generating all unbounded inductive VCs and discharging
/// every single obligation.
pub fn verify_contract<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Verdict<'id>, VerifyError> {
    verify_contract_planted(ir, contract, alloc, NoPlant)
}

/// Verifies a [`FnContract`] with an optional planted-bug seam for `blaze-sim` controls.
pub fn verify_contract_planted<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Result<Verdict<'id>, VerifyError> {
    let budget = ProveBudget::from_limits(ir.limits(), 0);
    verify_contract_budgeted(ir, contract, budget, alloc, plant)
}

/// Bound VC generation and each individual proof query without changing the IR's limits.
pub fn verify_contract_with_budget<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Verdict<'id>, VerifyError> {
    let budget = ProveBudget::from_limits(ir.limits().with_budget(budget), budget.seed);
    match verify_contract_budgeted(ir, contract, budget, alloc, NoPlant) {
        Err(e @ VerifyError::StepBudgetExhausted { used, .. }) => {
            let reason = UnknownReason::IrError(e);
            let hint = synthesize_proof_hint(
                ir, contract.ensures, reason, budget, u64::from(used), 0, alloc,
            );
            Ok(Verdict::Unknown { failing_vc: None, reason, hint, steps_used: used })
        }
        Ok(verdict) => Ok(verdict),
        Err(error) => Err(error),
    }
}

fn verify_contract_budgeted<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Result<Verdict<'id>, VerifyError> {
    let max_steps = ir.limits().with_budget(budget).max_steps;
    let vcs = generate_vcs_budgeted(ir, contract, max_steps, alloc, plant, None)?;
    discharge_vcs(ir, vcs, Some(contract), max_steps, alloc, |ir, pred, remaining| {
        let budget = ProveBudget { step_fuel: u64::from(remaining), ..budget };
        Ok(prove_pred_budgeted(ir, pred, budget, alloc, plant).0)
    })
}

fn discharge_vcs<'id>(
    ir: &mut VerifyIr<'id>,
    vcs: VcSet<'id>,
    contract: Option<&FnContract>,
    limit: u32,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    mut prove: impl FnMut(&mut VerifyIr<'id>, PredId, u32) -> Result<Verdict<'id>, VerifyError>,
) -> Result<Verdict<'id>, VerifyError> {
    let vcs_guard = LinearGuard::new(vcs, move |v: VcSet<'id>| v.free(alloc));

    let mut total_steps = vcs_guard.steps_used();
    let mut total_prune = PruneStats::ZERO;
    let mut hasher = blaze_blake3::Hasher::new_derive_key("blaze-verify v2 VC discharge");
    let binding = if let Some(contract) = contract {
        let signature = SpecDigest::from_ir_contract(ir, contract.requires, contract.ensures)?;
        hasher.update(b"contract");
        hasher.update(signature.as_bytes());
        hasher.update(&contract.name_len.to_le_bytes());
        hasher.update(ir.name_str(contract.name_offset, contract.name_len).as_bytes());
        Some((
            signature,
            ProofDigest::predicate(ir, contract.requires)?,
            ProofDigest::predicate(ir, contract.ensures)?,
        ))
    } else {
        hasher.update(b"spec-termination");
        None
    };
    let obs = vcs_guard.obligations();
    let obligation_count = u32::try_from(obs.len()).map_err(|_| VerifyError::TooManyVcs {
        count: u32::MAX, limit: ir.limits().max_vcs,
    })?;
    hasher.update(&obligation_count.to_le_bytes());

    // Sound Theory Isolation (Verus SOSP '24): partition obligations into isolated theory
    // slices (`LinearInt` -> `BitVector` -> `NonlinearArith`) so fast linear obligations are
    // discharged in pure linear/difference logic without dragging nonlinear/BV axioms in.
    let part = partition_obligations_by_theory(ir, obs, alloc)?;
    let part = LinearGuard::new(part, move |p: TheoryPartition<'id>| p.free(alloc));
    let slices: [&[VcObligation]; 3] = [
        part.linear_int.as_slice(),
        part.bit_vector.as_slice(),
        part.nonlinear_arith.as_slice(),
    ];

    let mut first_unknown = None;

    for slice_obs in slices {
        for &ob in slice_obs {
            let remaining = limit.checked_sub(total_steps)
                .ok_or(VerifyError::StepBudgetExhausted { used: total_steps, limit })?;
            let v = prove(ir, ob.pred, remaining)?;
            match v {
                Verdict::Proved(proof) => {
                    total_steps = total_steps.checked_add(proof.steps_used())
                        .filter(|&used| used <= limit)
                        .ok_or(VerifyError::StepBudgetExhausted { used: total_steps, limit })?;
                    total_prune = total_prune.add(proof.prune_stats());
                    hasher.update(proof.digest().as_bytes());
                }
                Verdict::Counterexample { model, steps_used, .. } => {
                    total_steps = total_steps.saturating_add(steps_used);
                    return Ok(Verdict::Counterexample {
                        failing_vc: Some(ob),
                        model,
                        steps_used: total_steps,
                    });
                }
                Verdict::Unknown { reason, steps_used, hint, .. } => {
                    total_steps = total_steps.saturating_add(steps_used);
                    if first_unknown.is_none() {
                        first_unknown = Some((ob, reason, hint));
                    }
                }
            }
        }
    }

    if let Some((ob, reason, hint)) = first_unknown {
        let loop_vc = matches!(
            ob.kind,
            VcKind::LoopBaseCase { .. } | VcKind::LoopInductiveStep { .. }
        );
        let hint = match hint {
            ProofHint::FuelExhausted { .. } => hint,
            ProofHint::MissingCalleeContract { .. } if !loop_vc => hint,
            ProofHint::MissingLoopInvariant { .. }
            | ProofHint::MissingCalleeContract { .. }
            | ProofHint::OpaqueOperation { .. } => contract
                .and_then(|c| loop_hint(ir, c, ob, alloc)).unwrap_or(hint),
        };
        return Ok(Verdict::Unknown { failing_vc: Some(ob), reason, hint, steps_used: total_steps });
    }

    let digest = ProofDigest(hasher.finalize());
    let mut proof = VerifiedProof::mint(digest, obligation_count, total_steps, total_prune);
    proof.binding = binding;
    Ok(Verdict::Proved(proof))
}

/// Proves a single predicate `pred` valid for ALL assignments within variable sorts.
pub fn prove_pred<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Verdict<'id> {
    prove_pred_planted(ir, pred, alloc, NoPlant)
}

/// Proves a predicate with a deterministic allowance shared by both solving passes.
pub fn prove_pred_with_budget<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Verdict<'id> {
    let budget = ProveBudget::from_limits(ir.limits().with_budget(budget), budget.seed);
    prove_pred_budgeted(ir, pred, budget, alloc, NoPlant).0
}

/// Proves a single predicate `pred`, returning its [`Verdict`] alongside Verus-style
/// [`PruneStats`] and the isolated [`TheorySlice`] of its goal formula.
pub fn prove_pred_with_stats<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> (Verdict<'id>, PruneStats, TheorySlice) {
    prove_pred_with_stats_planted(ir, pred, alloc, NoPlant)
}

/// Proves a single predicate with an optional planted-bug seam for `blaze-sim` controls.
pub fn prove_pred_planted<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Verdict<'id> {
    prove_pred_with_stats_planted(ir, pred, alloc, plant).0
}

/// Proves a single predicate with unreachable-context pruning + sound theory isolation
/// (Verus SOSP '24), returning `(Verdict, PruneStats, TheorySlice)`.
pub fn prove_pred_with_stats_planted<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> (Verdict<'id>, PruneStats, TheorySlice) {
    prove_pred_budgeted(ir, pred, ProveBudget::from_limits(ir.limits(), 0), alloc, plant)
}

fn prove_pred_budgeted<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> (Verdict<'id>, PruneStats, TheorySlice) {
    let mut steps = StepBudget::new(ir.limits().with_budget(budget).max_steps);
    solve_pred(ir, pred, budget, &mut steps, &mut 0, alloc, plant)
}

fn solve_pred<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    budget: ProveBudget,
    steps: &mut StepBudget,
    conflicts: &mut u64,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> (Verdict<'id>, PruneStats, TheorySlice) {
    let unknown = |reason, steps_used, conflicts| Verdict::Unknown {
        failing_vc: None,
        reason,
        hint: synthesize_proof_hint(
            ir, pred, reason, budget, u64::from(steps_used), conflicts, alloc,
        ),
        steps_used,
    };
    let pruned = match prune_and_isolate_context(ir, pred, alloc) {
        Ok(p) => LinearGuard::new(p, move |p: PrunedObligation<'id>| p.free(alloc)),
        Err(e) => {
            // Pruning walks have their own arena bound. Account for an
            // exhausted walk within the remaining shared query allowance.
            let reason = if let VerifyError::StepBudgetExhausted { used, .. } = e {
                match steps.charge(used) {
                    Ok(()) => UnknownReason::IrError(e),
                    Err((used, limit)) => UnknownReason::StepBudgetExhausted { used, limit },
                }
            } else {
                UnknownReason::IrError(e)
            };
            return (
                unknown(reason, steps.used(), *conflicts),
                PruneStats::ZERO,
                TheorySlice::LinearInt,
            );
        }
    };
    let stats = pruned.stats;
    let slice = pruned.slice;
    let pruned_mode = stats.pruned_assumptions > 0;

    // A full-context retry spends the remainder of the same deterministic allowance.
    let mut solve = |assumptions: &[PredId], goal, pruned| {
        solve_query_planted(
            ir, pred, assumptions, goal, pruned, stats, budget, steps, conflicts,
            alloc, plant,
        )
    };
    let first = solve(pruned.kept_assumptions.as_slice(), pruned.goal, pruned_mode);
    let result = if pruned_mode {
        match first {
            // Proving (H_kept ==> G) proves (H_all ==> G).
            Ok(QueryAnswer::Proved(proof)) => Ok(QueryAnswer::Proved(proof)),
            Ok(QueryAnswer::Counterexample(model)) => {
                // A partial model may violate a pruned assumption. Recheck every hypothesis.
                model.free(alloc);
                solve(&[], pred, false)
            }
            Err(UnknownReason::NonLinear | UnknownReason::NonDifferenceIncomplete) => {
                solve(&[], pred, false)
            }
            Err(reason @ (UnknownReason::StepBudgetExhausted { .. }
            | UnknownReason::SpecFuelExhausted { .. }
            | UnknownReason::BranchBudgetExhausted { .. }
            | UnknownReason::DepthExceeded { .. }
            | UnknownReason::WeightOverflow
            | UnknownReason::AllocFailure
            | UnknownReason::IrError(_))) => Err(reason),
        }
    } else {
        first
    };
    let verdict = match result {
        Ok(QueryAnswer::Proved(proof)) => Verdict::Proved(proof),
        Ok(QueryAnswer::Counterexample(model)) => {
            Verdict::Counterexample { failing_vc: None, model, steps_used: steps.used() }
        }
        Err(reason) => unknown(reason, steps.used(), *conflicts),
    };
    (verdict, stats, slice)
}

enum QueryAnswer<'id> {
    Proved(VerifiedProof),
    Counterexample(Model<'id>),
}

fn solve_query_planted<'id>(
    ir: &VerifyIr<'id>,
    original_pred: PredId,
    assumptions: &[PredId],
    goal: PredId,
    pruned_mode: bool,
    prune_stats: PruneStats,
    budget: ProveBudget,
    steps: &mut StepBudget,
    conflicts: &mut u64,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Result<QueryAnswer<'id>, UnknownReason> {
    let scratch = *alloc.alloc();
    let mut terms = TermTable::new(scratch)?;
    for &assumption in assumptions {
        terms.collect_pred(ir, assumption, 0, steps)?;
    }
    terms.collect_pred(ir, goal, 0, steps)?;

    // Background edges encode variable sorts, length non-negativity and alias definitions.
    let mut base_edges: OwnVec<DiffEdge, Alloc<'_>> = OwnVec::new_in(scratch);
    terms.emit_background_edges(ir, &mut base_edges)?;

    let mut ctx = SolverCtx {
        ir,
        limits: ir.limits().with_budget(budget),
        terms: &terms,
        budget: steps,
        branches_used: conflicts,
        plant_skip_neg_cycle: plant.has(VerifyPlant::SkipNegativeCycleCheck),
        plant_ignore_diseq: plant.has(VerifyPlant::IgnoreDisequality),
        plant_skip_congruence: plant.has(VerifyPlant::SkipCongruencePropagation),
        root_pred: original_pred,
        assumptions,
        goal_pred: goal,
        pruned_mode,
    };

    let init_state = BranchState::from_base(base_edges.as_slice(), scratch)?;
    // Push the negated goal first so hypotheses constrain the graph before goal splits.
    let mut queue: OwnVec<TableauTask<'_>, Alloc<'_>> = OwnVec::new_in(scratch);
    let mut init_goals: OwnVec<(PredId, bool), Alloc<'_>> = OwnVec::new_in(scratch);
    init_goals.try_push((goal, true)).map_err(|_| UnknownReason::AllocFailure)?;
    for &assumption in assumptions.iter().rev() {
        init_goals.try_push((assumption, false)).map_err(|_| UnknownReason::AllocFailure)?;
    }
    queue
        .try_push(TableauTask { goals: init_goals, state: init_state })
        .map_err(|_| UnknownReason::AllocFailure)?;

    let mut saw_unknown = None;
    while let Some(task) = queue.pop() {
        ctx.charge(1)?;
        match ctx.expand_tableau_task(task, &mut queue, alloc) {
            TaskOutcome::Unsat | TaskOutcome::Expanded => {}
            TaskOutcome::Sat(model) => return Ok(QueryAnswer::Counterexample(model)),
            // Only incomplete theories are refinable. A later hard failure
            // must survive even when a prior branch was already incomplete.
            TaskOutcome::Unknown(reason @ (UnknownReason::NonLinear
                | UnknownReason::NonDifferenceIncomplete)) => {
                saw_unknown.get_or_insert(reason);
            }
            TaskOutcome::Unknown(reason) => return Err(reason),
        }
    }

    if let Some(reason) = saw_unknown {
        return Err(reason);
    }

    let digest = ProofDigest::predicate(ir, original_pred).map_err(UnknownReason::IrError)?;
    Ok(QueryAnswer::Proved(VerifiedProof::mint(digest, 1, ctx.budget.used(), prune_stats)))
}

// ============================================================================
// Term table & canonical affine forms
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
struct TermId(usize);

impl TermId {
    #[inline]
    fn index(self) -> usize {
        self.0
    }
}

const ZERO_TERM: TermId = TermId(0);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Zero,
    Var(VarId),
    Len(VarId),
    ConstAlias(i128),
    ShiftAlias { base: TermId, offset: i128 },
    App { func: FuncSymId, args_start: u32, args_len: u16 },
    Opaque(ExprId),
}

enum CollectTermTask {
    Visit(Node, u32),
    FinishApp(ExprId, u32),
}

enum ArithmeticTask {
    Visit(ExprId, u32),
    Apply(ExprId, Expr),
}

struct TermTable<'alloc> {
    terms: OwnVec<Term, Alloc<'alloc>>,
    app_args: OwnVec<TermId, Alloc<'alloc>>,
    applications: OwnVec<(ExprId, TermId), Alloc<'alloc>>,
}

impl<'alloc> TermTable<'alloc> {
    fn new(alloc: Alloc<'alloc>) -> Result<TermTable<'alloc>, UnknownReason> {
        let mut terms = OwnVec::new_in(alloc);
        terms.try_push(Term::Zero).map_err(|_| UnknownReason::AllocFailure)?;
        Ok(TermTable {
            terms,
            app_args: OwnVec::new_in(alloc),
            applications: OwnVec::new_in(alloc),
        })
    }

    #[inline]
    fn len(&self) -> usize {
        self.terms.len()
    }

    fn intern(&mut self, term: Term, limit: u32) -> Result<TermId, UnknownReason> {
        if let Some(id) = self.find_term(term) {
            return Ok(id);
        }
        // Keep a generous term cap derived from `max_nodes`.
        let max_terms = limit.saturating_mul(2).max(64);
        let count = u32::try_from(self.terms.len()).map_err(|_| UnknownReason::AllocFailure)?;
        if count >= max_terms {
            return Err(UnknownReason::IrError(VerifyError::TooManyNodes {
                count,
                limit: max_terms,
            }));
        }
        let id = TermId(self.terms.len());
        self.terms.try_push(term).map_err(|_| UnknownReason::AllocFailure)?;
        Ok(id)
    }

    fn collect_pred(
        &mut self,
        ir: &VerifyIr<'_>,
        pred: PredId,
        depth: u32,
        budget: &mut StepBudget,
    ) -> Result<(), UnknownReason> {
        let max_depth = ir.limits().max_depth;
        let max_nodes = ir.limits().max_nodes;
        let mut work = OwnVec::new_in(*self.terms.allocator());
        work.try_push(CollectTermTask::Visit(Node::Pred(pred), depth)).map_err(|_| UnknownReason::AllocFailure)?;
        while let Some(task) = work.pop() {
            match task {
                CollectTermTask::Visit(node, depth) => {
                    if depth > max_depth {
                        return Err(UnknownReason::DepthExceeded { depth, limit: max_depth });
                    }
                    budget.charge(1)
                        .map_err(|(used, limit)| UnknownReason::StepBudgetExhausted { used, limit })?;
                    if let Node::Expr(expr) = node {
                        match ir.expr(expr).map_err(UnknownReason::IrError)? {
                            Expr::Const(_) | Expr::Add(..) | Expr::Sub(..) | Expr::Mul(..) | Expr::Neg(_) => {}
                            Expr::Var(v) => {
                                self.intern(Term::Var(v), max_nodes)?;
                            }
                            Expr::Len(v) => {
                                self.intern(Term::Var(v), max_nodes)?;
                                self.intern(Term::Len(v), max_nodes)?;
                            }
                            Expr::Ite { .. } | Expr::Bool(_) => {
                                return Err(UnknownReason::NonDifferenceIncomplete);
                            }
                            Expr::App { func, .. } => {
                                // Integer congruence treats applications as total.
                                // It cannot certify partial machine operations or
                                // their bit widths, even for a reflexive equality.
                                if crate::vc::is_bitvector_func_name(ir.func_name(func)) {
                                    return Err(UnknownReason::NonDifferenceIncomplete);
                                }
                                if self.application(expr).is_some() {
                                    continue;
                                }
                                work.try_push(CollectTermTask::FinishApp(expr, depth))
                                    .map_err(|_| UnknownReason::AllocFailure)?;
                            }
                        }
                    }
                    children(ir, node, |child| {
                        work.try_push(CollectTermTask::Visit(child, depth.saturating_add(1)))
                            .map_err(|_| VerifyError::AllocFailure)
                    }).map_err(UnknownReason::IrError)?;
                }
                CollectTermTask::FinishApp(expr, depth) => {
                    self.collect_application(ir, expr, depth.saturating_add(1), budget)?;
                }
            }
        }
        Ok(())
    }

    // Nested applications are interned before the parent starts its contiguous tuple.
    fn collect_application(
        &mut self,
        ir: &VerifyIr<'_>,
        expr: ExprId,
        arg_depth: u32,
        budget: &mut StepBudget,
    ) -> Result<(), UnknownReason> {
        let Expr::App { func, args_start, args_len } = ir.expr(expr).map_err(UnknownReason::IrError)?
        else {
            return Err(UnknownReason::NonDifferenceIncomplete);
        };
        let args = ir.app_args(args_start, args_len);
        if args.len() != usize::from(args_len) {
            return Err(UnknownReason::NonDifferenceIncomplete);
        }
        let start = self.app_args.len();
        let args_start = u32::try_from(start).map_err(|_| UnknownReason::AllocFailure)?;
        args_start.checked_add(u32::from(args_len)).ok_or(UnknownReason::AllocFailure)?;
        for &arg in args {
            let term = self.intern_arg_term(ir, arg, arg_depth, budget)?;
            self.app_args.try_push(term).map_err(|_| UnknownReason::AllocFailure)?;
        }
        let mut existing = None;
        let tuple = self.arguments(args_start, args_len)?;
        for (i, &term) in self.terms.as_slice().iter().enumerate() {
            if let Term::App { func: other, args_start: offset, args_len: len } = term {
                if other == func && len == args_len && self.arguments(offset, len)? == tuple {
                    existing = Some(TermId(i));
                    break;
                }
            }
        }
        let id = match existing {
            Some(id) => {
                self.app_args.truncate(start);
                id
            }
            None => self.intern(Term::App { func, args_start, args_len }, ir.limits().max_nodes)?,
        };
        self.applications.try_push((expr, id)).map_err(|_| UnknownReason::AllocFailure)
    }

    fn arguments(&self, start: u32, len: u16) -> Result<&[TermId], UnknownReason> {
        let start = usize::try_from(start).map_err(|_| UnknownReason::AllocFailure)?;
        let end = start.checked_add(usize::from(len)).ok_or(UnknownReason::AllocFailure)?;
        self.app_args.as_slice().get(start..end).ok_or(UnknownReason::NonDifferenceIncomplete)
    }

    fn application(&self, expr: ExprId) -> Option<TermId> {
        self.applications.as_slice().iter().find(|(id, _)| *id == expr).map(|&(_, term)| term)
    }

    fn intern_arg_term(
        &mut self,
        ir: &VerifyIr<'_>,
        expr: ExprId,
        depth: u32,
        budget: &mut StepBudget,
    ) -> Result<TermId, UnknownReason> {
        let max_nodes = ir.limits().max_nodes;
        match self.expr_to_affine_ro(ir, expr, depth, budget)? {
            Some(aff) => match aff.active_terms() {
                [] if aff.constant == 0 => Ok(ZERO_TERM),
                [] => self.intern(Term::ConstAlias(aff.constant), max_nodes),
                &[(base, 1)] if aff.constant == 0 => Ok(base),
                &[(base, 1)] => self.intern(Term::ShiftAlias { base, offset: aff.constant }, max_nodes),
                [..] => self.intern(Term::Opaque(expr), max_nodes),
            },
            None => self.intern(Term::Opaque(expr), max_nodes),
        }
    }

    fn find_term(&self, term: Term) -> Option<TermId> {
        self.terms.as_slice().iter().position(|&entry| entry == term).map(TermId)
    }

    /// Postorder arithmetic fold. Applications are atomic after term collection.
    /// A leaf root needs neither a pending task nor a stored intermediate value.
    fn fold_arithmetic<T>(
        &self,
        ir: &VerifyIr<'_>,
        expr: ExprId,
        depth: u32,
        budget: &mut StepBudget,
        mut evaluate: impl FnMut(
            ExprId,
            Expr,
            &mut OwnVec<T, Alloc<'alloc>>,
        ) -> Result<Option<T>, UnknownReason>,
    ) -> Result<Option<T>, UnknownReason> {
        let scratch = *self.terms.allocator();
        let mut pending = OwnVec::new_in(scratch);
        let mut values = OwnVec::new_in(scratch);
        let mut task = ArithmeticTask::Visit(expr, depth);
        let limit = ir.limits().max_depth;
        loop {
            let (id, op) = match task {
                ArithmeticTask::Visit(id, depth) => {
                    if depth > limit {
                        return Err(UnknownReason::DepthExceeded { depth, limit });
                    }
                    budget.charge(1)
                        .map_err(|(used, limit)| UnknownReason::StepBudgetExhausted { used, limit })?;
                    let op = ir.expr(id).map_err(UnknownReason::IrError)?;
                    let next = depth.saturating_add(1);
                    match op {
                        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
                            pending.try_push(ArithmeticTask::Apply(id, op)).map_err(|_| UnknownReason::AllocFailure)?;
                            pending.try_push(ArithmeticTask::Visit(b, next)).map_err(|_| UnknownReason::AllocFailure)?;
                            task = ArithmeticTask::Visit(a, next);
                            continue;
                        }
                        Expr::Neg(a) => {
                            pending.try_push(ArithmeticTask::Apply(id, op)).map_err(|_| UnknownReason::AllocFailure)?;
                            task = ArithmeticTask::Visit(a, next);
                            continue;
                        }
                        Expr::Ite { .. } | Expr::Bool(_) => return Err(UnknownReason::NonDifferenceIncomplete),
                        Expr::Const(_) | Expr::Var(_) | Expr::Len(_) | Expr::App { .. } => (id, op),
                    }
                }
                ArithmeticTask::Apply(id, op) => (id, op),
            };
            let Some(value) = evaluate(id, op, &mut values)? else {
                return Ok(None);
            };
            let Some(next) = pending.pop() else {
                return Ok(Some(value));
            };
            values.try_push(value).map_err(|_| UnknownReason::AllocFailure)?;
            task = next;
        }
    }

    fn expr_to_affine_ro(
        &self,
        ir: &VerifyIr<'_>,
        expr: ExprId,
        depth: u32,
        budget: &mut StepBudget,
    ) -> Result<Option<AffineExpr>, UnknownReason> {
        self.fold_arithmetic::<AffineExpr>(ir, expr, depth, budget, |id, op, values| {
            let missing = UnknownReason::NonDifferenceIncomplete;
            let result = match op {
                Expr::Const(c) => AffineExpr::constant(c),
                Expr::Var(v) => AffineExpr::single(self.find_term(Term::Var(v)).ok_or(missing)?, 1),
                Expr::Len(v) => AffineExpr::single(self.find_term(Term::Len(v)).ok_or(missing)?, 1),
                Expr::App { .. } => AffineExpr::single(self.application(id).ok_or(missing)?, 1),
                Expr::Ite { .. } | Expr::Bool(_) => return Err(missing),
                Expr::Add(..) | Expr::Sub(..) => {
                    let rhs = values.pop().ok_or(missing)?;
                    let mut lhs = values.pop().ok_or(missing)?;
                    lhs.add_scaled(&rhs, if matches!(op, Expr::Add(..)) { 1 } else { -1 })?;
                    lhs
                }
                Expr::Neg(_) => {
                    let mut arg = values.pop().ok_or(missing)?;
                    arg.scale(-1)?;
                    arg
                }
                Expr::Mul(..) => {
                    let mut rhs = values.pop().ok_or(missing)?;
                    let mut lhs = values.pop().ok_or(missing)?;
                    if lhs.len == 0 {
                        rhs.scale(lhs.constant)?;
                        rhs
                    } else if rhs.len == 0 {
                        lhs.scale(rhs.constant)?;
                        lhs
                    } else {
                        return Ok(None);
                    }
                }
            };
            Ok(Some(result))
        })
    }

    fn emit_background_edges(
        &self,
        ir: &VerifyIr<'_>,
        edges: &mut OwnVec<DiffEdge, Alloc<'alloc>>,
    ) -> Result<(), UnknownReason> {
        for (i, &term) in self.terms.as_slice().iter().enumerate() {
            let tid = TermId(i);
            match term {
                Term::Zero | Term::App { .. } | Term::Opaque(_) => {}
                Term::Var(v) => {
                    let info = ir.var_info(v).map_err(UnknownReason::IrError)?;
                    let (lo, hi) = info.sort.bounds();
                    if let Some(l) = lo {
                        let neg_l = l.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
                        // `v >= l` <=> `ZERO - v <= -l`
                        edges
                            .try_push(DiffEdge { from: tid, to: ZERO_TERM, weight: neg_l })
                            .map_err(|_| UnknownReason::AllocFailure)?;
                    }
                    if let Some(h) = hi {
                        // `v <= h` <=> `v - ZERO <= h`
                        edges
                            .try_push(DiffEdge { from: ZERO_TERM, to: tid, weight: h })
                            .map_err(|_| UnknownReason::AllocFailure)?;
                    }
                }
                Term::Len(_) => {
                    // `len(arr) >= 0` <=> `ZERO - len(arr) <= 0`
                    edges
                        .try_push(DiffEdge { from: tid, to: ZERO_TERM, weight: 0 })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                }
                Term::ConstAlias(c) => {
                    let neg_c = c.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
                    edges
                        .try_push(DiffEdge { from: ZERO_TERM, to: tid, weight: c })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                    edges
                        .try_push(DiffEdge { from: tid, to: ZERO_TERM, weight: neg_c })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                }
                Term::ShiftAlias { base, offset } => {
                    let neg_o = offset.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
                    // `alias - base == offset`
                    edges
                        .try_push(DiffEdge { from: base, to: tid, weight: offset })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                    edges
                        .try_push(DiffEdge { from: tid, to: base, weight: neg_o })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                }
            }
        }
        Ok(())
    }
}

/// Fixed-capacity inline canonical affine expression `constant + Σ coeff_i * term_i`.
///
/// Zero heap allocation (`Copy`), up to 16 distinct linear terms per atomic comparison.
const MAX_AFFINE_TERMS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
struct AffineExpr {
    constant: i128,
    len: usize,
    terms: [(TermId, i128); MAX_AFFINE_TERMS],
}

impl AffineExpr {
    #[inline]
    const fn constant(c: i128) -> AffineExpr {
        AffineExpr { constant: c, len: 0, terms: [(ZERO_TERM, 0); MAX_AFFINE_TERMS] }
    }

    #[inline]
    fn single(term: TermId, coeff: i128) -> AffineExpr {
        let mut terms = [(ZERO_TERM, 0); MAX_AFFINE_TERMS];
        if coeff == 0 || term.0 == 0 {
            AffineExpr { constant: 0, len: 0, terms }
        } else {
            let [first, ..] = &mut terms;
            *first = (term, coeff);
            AffineExpr { constant: 0, len: 1, terms }
        }
    }

    #[inline]
    fn active_terms(&self) -> &[(TermId, i128)] {
        // The private length grows only after inserting into a free slot.
        self.terms.split_at(self.len.min(MAX_AFFINE_TERMS)).0
    }

    fn scale(&mut self, factor: i128) -> Result<(), UnknownReason> {
        if factor == 0 {
            self.constant = 0;
            self.len = 0;
            return Ok(());
        }
        self.constant =
            self.constant.checked_mul(factor).ok_or(UnknownReason::WeightOverflow)?;
        for (_, coefficient) in self.terms.iter_mut().take(self.len) {
            *coefficient = coefficient.checked_mul(factor).ok_or(UnknownReason::WeightOverflow)?;
        }
        Ok(())
    }

    fn add_scaled(&mut self, other: &AffineExpr, factor: i128) -> Result<(), UnknownReason> {
        let dc = other.constant.checked_mul(factor).ok_or(UnknownReason::WeightOverflow)?;
        self.constant = self.constant.checked_add(dc).ok_or(UnknownReason::WeightOverflow)?;
        for &(tid, oc) in other.active_terms() {
            let delta = oc.checked_mul(factor).ok_or(UnknownReason::WeightOverflow)?;
            self.add_term(tid, delta)?;
        }
        Ok(())
    }

    fn add_term(&mut self, tid: TermId, delta: i128) -> Result<(), UnknownReason> {
        if delta == 0 || tid == ZERO_TERM {
            return Ok(());
        }
        let i = self.active_terms().partition_point(|&(id, _)| id < tid);
        let tail = self.terms.get_mut(i..).ok_or(UnknownReason::NonDifferenceIncomplete)?;
        let Some(first) = tail.first_mut() else {
            return Err(UnknownReason::NonDifferenceIncomplete);
        };
        if i < self.len && first.0 == tid {
            first.1 = first.1.checked_add(delta).ok_or(UnknownReason::WeightOverflow)?;
            if first.1 == 0 {
                tail.rotate_left(1);
                self.len -= 1;
            }
            return Ok(());
        }
        if self.len >= MAX_AFFINE_TERMS {
            return Err(UnknownReason::NonDifferenceIncomplete);
        }
        let mut incoming = (tid, delta);
        for slot in tail.iter_mut().take(self.len - i + 1) {
            core::mem::swap(slot, &mut incoming);
        }
        self.len += 1;
        Ok(())
    }
}

// ============================================================================
// Difference graph, disequalities, and general linear/non-linear literals
// ============================================================================

/// Directed edge `from -> to` with weight `w`, encoding `val(to) - val(from) <= w`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct DiffEdge {
    from: TermId,
    to: TermId,
    weight: i128,
}

/// Difference disequality encoding `val(to) - val(from) != diff`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct DiffDiseq {
    from: TermId,
    to: TermId,
    diff: i128,
}

/// General (non-difference or non-linear) atomic literal kept alongside the difference graph.
#[derive(Clone, Copy)]
enum GeneralLit {
    /// Linear inequality `Σ coeff_i * term_i <= rhs_bound` (`affine.constant` is always 0).
    LinearLe { affine: AffineExpr, rhs_bound: i128 },
    /// Linear disequality `Σ coeff_i * term_i != rhs_val` (`affine.constant` is always 0).
    LinearNe { affine: AffineExpr, rhs_val: i128 },
    /// Non-linear atomic comparison `lhs op rhs` (evaluated via sound intervals).
    NonLinear { op: CmpOp, lhs: ExprId, rhs: ExprId },
}

struct EliminationRow {
    lhs: AffineExpr,
    rhs: i128,
    diseq: bool,
    derived: bool,
}

struct BranchState<'alloc> {
    edges: OwnVec<DiffEdge, Alloc<'alloc>>,
    diseqs: OwnVec<DiffDiseq, Alloc<'alloc>>,
    generals: OwnVec<GeneralLit, Alloc<'alloc>>,
}

impl<'alloc> BranchState<'alloc> {
    fn from_base(
        base_edges: &[DiffEdge],
        alloc: Alloc<'alloc>,
    ) -> Result<BranchState<'alloc>, UnknownReason> {
        let mut edges = OwnVec::new_in(alloc);
        edges.try_extend_from_slice(base_edges).map_err(|_| UnknownReason::AllocFailure)?;
        Ok(BranchState {
            edges,
            diseqs: OwnVec::new_in(alloc),
            generals: OwnVec::new_in(alloc),
        })
    }

    fn clone_in(&self, alloc: Alloc<'alloc>) -> Result<BranchState<'alloc>, UnknownReason> {
        let mut edges = OwnVec::new_in(alloc);
        edges.try_extend_from_slice(self.edges.as_slice()).map_err(|_| UnknownReason::AllocFailure)?;
        let mut diseqs = OwnVec::new_in(alloc);
        diseqs
            .try_extend_from_slice(self.diseqs.as_slice())
            .map_err(|_| UnknownReason::AllocFailure)?;
        let mut generals = OwnVec::new_in(alloc);
        generals
            .try_extend_from_slice(self.generals.as_slice())
            .map_err(|_| UnknownReason::AllocFailure)?;
        Ok(BranchState { edges, diseqs, generals })
    }
}

struct TableauTask<'alloc> {
    /// Remaining `(pred, negated)` goals to assert into `state`.
    goals: OwnVec<(PredId, bool), Alloc<'alloc>>,
    state: BranchState<'alloc>,
}

enum TaskOutcome<'id> {
    Unsat,
    Expanded,
    Sat(Model<'id>),
    Unknown(UnknownReason),
}

// ============================================================================
// Sound interval arithmetic (`[lo, hi]` with optional ±∞ endpoints)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
struct Interval {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Interval {
    const TOP: Interval = Interval { lo: None, hi: None };

    #[inline]
    const fn exact(c: i128) -> Interval {
        Interval { lo: Some(c), hi: Some(c) }
    }

    // None denotes an unbounded endpoint only. Preserve finite endpoint
    // overflow as a hard failure even if the other endpoint refutes a branch.
    fn add(self, other: Interval) -> Result<Interval, UnknownReason> {
        let sum = |a: Option<i128>, b: Option<i128>| {
            a.zip(b).map(|(x, y)| x.checked_add(y).ok_or(UnknownReason::WeightOverflow)).transpose()
        };
        Ok(Interval { lo: sum(self.lo, other.lo)?, hi: sum(self.hi, other.hi)? })
    }

    fn sub(self, other: Interval) -> Result<Interval, UnknownReason> {
        let diff = |a: Option<i128>, b: Option<i128>| {
            a.zip(b).map(|(x, y)| x.checked_sub(y).ok_or(UnknownReason::WeightOverflow)).transpose()
        };
        Ok(Interval { lo: diff(self.lo, other.hi)?, hi: diff(self.hi, other.lo)? })
    }

    fn scale(self, c: i128) -> Result<Interval, UnknownReason> {
        if c == 0 {
            return Ok(Interval::exact(0));
        }
        let scaled = |bound: Option<i128>| {
            bound.map(|x| x.checked_mul(c).ok_or(UnknownReason::WeightOverflow)).transpose()
        };
        let (lo, hi) = if c > 0 { (self.lo, self.hi) } else { (self.hi, self.lo) };
        Ok(Interval { lo: scaled(lo)?, hi: scaled(hi)? })
    }

    fn mul(self, other: Interval) -> Result<Interval, UnknownReason> {
        let product = |x: i128, y| x.checked_mul(y).ok_or(UnknownReason::WeightOverflow);
        Ok(match (self.lo, self.hi, other.lo, other.hi) {
            (Some(a), Some(b), Some(c), Some(d)) => {
                let (p1, p2, p3, p4) =
                    (product(a, c)?, product(a, d)?, product(b, c)?, product(b, d)?);
                let lo = p1.min(p2).min(p3).min(p4);
                let hi = p1.max(p2).max(p3).max(p4);
                Interval { lo: Some(lo), hi: Some(hi) }
            }
            (Some(a), None, Some(c), None) if a >= 0 && c >= 0 => {
                Interval { lo: Some(product(a, c)?), hi: None }
            }
            (None, None | Some(_), None | Some(_), None | Some(_))
            | (Some(_), None, None | Some(_), None | Some(_))
            | (Some(_), Some(_), None, None | Some(_))
            | (Some(_), Some(_), Some(_), None) => Interval::TOP,
        })
    }
}

// ============================================================================
// Core tableau & theory solver
// ============================================================================

struct SolverCtx<'a, 'id, 'alloc> {
    ir: &'a VerifyIr<'id>,
    limits: VerifyLimits,
    terms: &'a TermTable<'alloc>,
    budget: &'a mut StepBudget,
    branches_used: &'a mut u64,
    plant_skip_neg_cycle: bool,
    plant_ignore_diseq: bool,
    plant_skip_congruence: bool,
    root_pred: PredId,
    assumptions: &'a [PredId],
    goal_pred: PredId,
    pruned_mode: bool,
}

impl<'a, 'id, 'alloc> SolverCtx<'a, 'id, 'alloc> {
    fn charge(&mut self, cost: u32) -> Result<(), UnknownReason> {
        self.budget
            .charge(cost)
            .map_err(|(used, limit)| UnknownReason::StepBudgetExhausted { used, limit })
    }

    fn reserve_branch(&mut self) -> Result<(), UnknownReason> {
        if *self.branches_used >= u64::from(self.limits.max_branches) {
            return Err(UnknownReason::BranchBudgetExhausted {
                branches: self.limits.max_branches,
                limit: self.limits.max_branches,
            });
        }
        *self.branches_used += 1;
        Ok(())
    }

    fn expand_tableau_task(
        &mut self,
        mut task: TableauTask<'alloc>,
        queue: &mut OwnVec<TableauTask<'alloc>, Alloc<'alloc>>,
        alloc: &BrandedAlloc<'id, Alloc<'alloc>>,
    ) -> TaskOutcome<'id> {
        let scratch = *alloc.alloc();
        while let Some((pred_id, negated)) = task.goals.pop() {
            if let Err(reason) = self.charge(1) {
                return TaskOutcome::Unknown(reason);
            }
            let pred = match self.ir.pred(pred_id) {
                Ok(p) => p,
                Err(e) => return TaskOutcome::Unknown(UnknownReason::IrError(e)),
            };
            match (pred, negated) {
                (Pred::True, false) | (Pred::False, true) => {}
                (Pred::False, false) | (Pred::True, true) => return TaskOutcome::Unsat,
                (Pred::Not(inner), neg) => {
                    if task.goals.try_push((inner, !neg)).is_err() {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::And(a, b), false) => {
                    if task.goals.try_push((b, false)).is_err()
                        || task.goals.try_push((a, false)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::Or(a, b), true) => {
                    // `!(a || b)` <=> `!a && !b`
                    if task.goals.try_push((b, true)).is_err()
                        || task.goals.try_push((a, true)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::Implies(a, b), true) => {
                    // `!(a ==> b)` <=> `a && !b`
                    if task.goals.try_push((b, true)).is_err()
                        || task.goals.try_push((a, false)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::Or(a, b), false) => {
                    // Disjunction split: branch `a` and branch `b`.
                    if let Err(reason) = self.reserve_branch() {
                        return TaskOutcome::Unknown(reason);
                    }
                    let right_state = match task.state.clone_in(scratch) {
                        Ok(s) => s,
                        Err(reason) => return TaskOutcome::Unknown(reason),
                    };
                    let mut right_goals: OwnVec<(PredId, bool), Alloc<'alloc>> =
                        OwnVec::new_in(scratch);
                    if right_goals.try_extend_from_slice(task.goals.as_slice()).is_err()
                        || right_goals.try_push((b, false)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if queue
                        .try_push(TableauTask { goals: right_goals, state: right_state })
                        .is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if task.goals.try_push((a, false)).is_err() {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::And(a, b), true) => {
                    // `!(a && b)` <=> `!a || !b`
                    if let Err(reason) = self.reserve_branch() {
                        return TaskOutcome::Unknown(reason);
                    }
                    let right_state = match task.state.clone_in(scratch) {
                        Ok(s) => s,
                        Err(reason) => return TaskOutcome::Unknown(reason),
                    };
                    let mut right_goals: OwnVec<(PredId, bool), Alloc<'alloc>> =
                        OwnVec::new_in(scratch);
                    if right_goals.try_extend_from_slice(task.goals.as_slice()).is_err()
                        || right_goals.try_push((b, true)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if queue
                        .try_push(TableauTask { goals: right_goals, state: right_state })
                        .is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if task.goals.try_push((a, true)).is_err() {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::Implies(a, b), false) => {
                    // `a ==> b` <=> `!a || b`
                    if let Err(reason) = self.reserve_branch() {
                        return TaskOutcome::Unknown(reason);
                    }
                    let right_state = match task.state.clone_in(scratch) {
                        Ok(s) => s,
                        Err(reason) => return TaskOutcome::Unknown(reason),
                    };
                    let mut right_goals: OwnVec<(PredId, bool), Alloc<'alloc>> =
                        OwnVec::new_in(scratch);
                    if right_goals.try_extend_from_slice(task.goals.as_slice()).is_err()
                        || right_goals.try_push((b, false)).is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if queue
                        .try_push(TableauTask { goals: right_goals, state: right_state })
                        .is_err()
                    {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                    if task.goals.try_push((a, true)).is_err() {
                        return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                    }
                }
                (Pred::Cmp { op, lhs, rhs }, neg) => {
                    let eff_op = if neg { op.negate() } else { op };
                    match self.add_atomic_cmp(eff_op, lhs, rhs, &mut task.state) {
                        Ok(true) => {}
                        Ok(false) => return TaskOutcome::Unsat,
                        Err(reason) => return TaskOutcome::Unknown(reason),
                    }
                }
            }
        }

        // All boolean goals reduced to atomic constraints in `task.state`: run the T-solver!
        self.solve_branch(task.state, queue, alloc)
    }

    /// Adds `lhs <op> rhs` into `state`. Returns `Ok(false)` on immediate contradiction.
    fn add_atomic_cmp(
        &mut self,
        op: CmpOp,
        lhs: ExprId,
        rhs: ExprId,
        state: &mut BranchState<'alloc>,
    ) -> Result<bool, UnknownReason> {
        match op {
            CmpOp::Eq => {
                if !self.add_le_constraint(lhs, rhs, 0, state)? {
                    return Ok(false);
                }
                self.add_le_constraint(rhs, lhs, 0, state)
            }
            CmpOp::Le => self.add_le_constraint(lhs, rhs, 0, state),
            CmpOp::Lt => self.add_le_constraint(lhs, rhs, 1, state),
            CmpOp::Ge => self.add_le_constraint(rhs, lhs, 0, state),
            CmpOp::Gt => self.add_le_constraint(rhs, lhs, 1, state),
            CmpOp::Ne => self.add_ne_constraint(lhs, rhs, state),
        }
    }

    /// Encodes `lhs - rhs + strict_delta <= 0`. Returns `Ok(false)` on immediate contradiction.
    fn add_le_constraint(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        strict_delta: i128,
        state: &mut BranchState<'alloc>,
    ) -> Result<bool, UnknownReason> {
        let la = self.terms.expr_to_affine_ro(self.ir, lhs, 0, self.budget)?;
        let ra = self.terms.expr_to_affine_ro(self.ir, rhs, 0, self.budget)?;
        let (Some(mut diff), Some(rb)) = (la, ra) else {
            let op = if strict_delta == 0 { CmpOp::Le } else { CmpOp::Lt };
            state
                .generals
                .try_push(GeneralLit::NonLinear { op, lhs, rhs })
                .map_err(|_| UnknownReason::AllocFailure)?;
            return Ok(true);
        };
        diff.add_scaled(&rb, -1)?;
        let lhs_const =
            diff.constant.checked_add(strict_delta).ok_or(UnknownReason::WeightOverflow)?;
        let rhs_bound = lhs_const.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
        diff.constant = 0;

        self.add_linear(state, diff, rhs_bound, false)
    }

    /// Encodes `lhs != rhs`. Returns `Ok(false)` on immediate contradiction.
    fn add_ne_constraint(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        state: &mut BranchState<'alloc>,
    ) -> Result<bool, UnknownReason> {
        let la = self.terms.expr_to_affine_ro(self.ir, lhs, 0, self.budget)?;
        let ra = self.terms.expr_to_affine_ro(self.ir, rhs, 0, self.budget)?;
        let (Some(mut diff), Some(rb)) = (la, ra) else {
            state
                .generals
                .try_push(GeneralLit::NonLinear { op: CmpOp::Ne, lhs, rhs })
                .map_err(|_| UnknownReason::AllocFailure)?;
            return Ok(true);
        };
        diff.add_scaled(&rb, -1)?;
        let rhs_val = diff.constant.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
        diff.constant = 0;

        self.add_linear(state, diff, rhs_val, true)
    }

    /// Normalize both asserted and derived integer comparisons before graph insertion.
    fn add_linear(
        &mut self,
        state: &mut BranchState<'alloc>,
        mut affine: AffineExpr,
        mut rhs: i128,
        diseq: bool,
    ) -> Result<bool, UnknownReason> {
        if affine.len == 0 {
            return Ok(if diseq { rhs != 0 } else { rhs >= 0 });
        }
        let g = gcd_coeffs(affine.active_terms())?;
        if g > 1 {
            if diseq && rhs.rem_euclid(g) != 0 {
                return Ok(true);
            }
            for (_, c) in affine.terms.iter_mut().take(affine.len) {
                *c /= g;
            }
            rhs = rhs.div_euclid(g);
        }

        let endpoints = match affine.active_terms() {
            &[(t, 1)] => Some((ZERO_TERM, t)),
            &[(t, -1)] => Some((t, ZERO_TERM)),
            &[(a, 1), (b, -1)] => Some((b, a)),
            &[(a, -1), (b, 1)] => Some((a, b)),
            [..] => None,
        };
        if let Some((from, to)) = endpoints {
            if diseq {
                let dq = DiffDiseq { from, to, diff: rhs };
                state.diseqs.try_push(dq).map_err(|_| UnknownReason::AllocFailure)?;
            } else {
                let edge = DiffEdge { from, to, weight: rhs };
                state.edges.try_push(edge).map_err(|_| UnknownReason::AllocFailure)?;
            }
        } else {
            let lit = if diseq {
                GeneralLit::LinearNe { affine, rhs_val: rhs }
            } else {
                GeneralLit::LinearLe { affine, rhs_bound: rhs }
            };
            state.generals.try_push(lit).map_err(|_| UnknownReason::AllocFailure)?;
        }
        Ok(true)
    }

    /// Use opposite bounds A <= b, -A <= -b as an integer equality. Work on
    /// copies so skipped derivations and model checks retain every original literal.
    fn eliminate_equalities(
        &mut self,
        state: &mut BranchState<'alloc>,
        scratch: Alloc<'alloc>,
    ) -> Result<bool, UnknownReason> {
        let mut rows = OwnVec::new_in(scratch);
        for lit in state.generals.as_slice() {
            self.charge(1)?;
            let (lhs, rhs, diseq) = match *lit {
                GeneralLit::LinearLe { affine, rhs_bound } => (affine, rhs_bound, false),
                GeneralLit::LinearNe { affine, rhs_val } => (affine, rhs_val, true),
                GeneralLit::NonLinear { .. } => continue,
            };
            rows.try_push(EliminationRow { lhs, rhs, diseq, derived: false })
                .map_err(|_| UnknownReason::AllocFailure)?;
        }
        // The graph already decides pure difference pairs. Only materialize
        // graph rows when there is a general equality to substitute.
        let general_count = rows.len();
        // The inline term cap applies to a single row. A system can need
        // more pivots, so stop only at a fixpoint or a charged failure.
        let mut graph_pending = true;
        loop {
            let mut pivot = None;
            for (i, left) in rows.as_slice().iter().enumerate() {
                self.charge(1)?;
                if left.diseq || left.lhs.len == 0 || (i >= general_count && !left.derived) {
                    continue;
                }
                for right in rows.as_slice().iter().skip(i + 1) {
                    self.charge(1)?;
                    if right.diseq || left.lhs.len != right.lhs.len {
                        continue;
                    }
                    let opposite = left.lhs.active_terms().iter()
                        .zip(right.lhs.active_terms())
                        .all(|(&(a, x), &(b, y))| a == b && x.checked_neg() == Some(y));
                    if opposite {
                        let gap = left.rhs.checked_add(right.rhs)
                            .ok_or(UnknownReason::WeightOverflow)?;
                        if gap < 0 {
                            return Ok(false);
                        }
                        if gap == 0 && pivot.is_none() {
                            if let Some(&(term, unit)) = left.lhs.active_terms().iter()
                                .find(|&&(_, c)| c == 1 || c == -1)
                            {
                                pivot = Some((term, unit, left.lhs, left.rhs));
                            }
                        }
                    }
                }
            }
            let Some((term, unit, eq, bound)) = pivot else { break };
            let mut rest = eq;
            rest.add_term(term, -unit)?;
            if graph_pending {
                graph_pending = false;
                let edges = state.edges.as_slice().iter().map(|e| (e.from, e.to, e.weight, false));
                let diseqs = state.diseqs.as_slice().iter().map(|d| (d.from, d.to, d.diff, true));
                for (from, to, rhs, diseq) in edges.chain(diseqs) {
                    self.charge(1)?;
                    let mut lhs = AffineExpr::single(to, 1);
                    lhs.add_term(from, -1)?;
                    rows.try_push(EliminationRow { lhs, rhs, diseq, derived: false })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                }
            }
            for row in rows.as_mut_slice() {
                self.charge(1)?;
                let Some(&(_, c)) = row.lhs.active_terms().iter().find(|&&(t, _)| t == term)
                else {
                    continue;
                };
                // Add -c/unit times the equality to both sides. A unit pivot
                // preserves integrality, even when c is negative.
                // The pivot cancels on both sides. Skip any larger expansion
                // before mutating scratch, leaving the original row intact.
                if row.lhs.len + rest.len > MAX_AFFINE_TERMS + 1 {
                    let added = rest.active_terms().iter().filter(|&&(t, _)| {
                        !row.lhs.active_terms().iter().any(|&(u, _)| t == u)
                    }).count();
                    if row.lhs.len + added > MAX_AFFINE_TERMS + 1 {
                        continue;
                    }
                }
                let mut lhs = row.lhs;
                let factor = c.checked_mul(-unit).ok_or(UnknownReason::WeightOverflow)?;
                lhs.add_term(term, c.checked_neg().ok_or(UnknownReason::WeightOverflow)?)?;
                lhs.add_scaled(&rest, factor)?;
                let rhs = bound.checked_mul(factor).and_then(|v| row.rhs.checked_add(v))
                    .ok_or(UnknownReason::WeightOverflow)?;
                if !self.add_linear(state, lhs, rhs, row.diseq)? {
                    return Ok(false);
                }
                row.lhs = lhs;
                row.rhs = rhs;
                row.derived = true;
            }
        }
        Ok(true)
    }

    fn solve_branch(
        &mut self,
        mut state: BranchState<'alloc>,
        queue: &mut OwnVec<TableauTask<'alloc>, Alloc<'alloc>>,
        alloc: &BrandedAlloc<'id, Alloc<'alloc>>,
    ) -> TaskOutcome<'id> {
        let scratch = *alloc.alloc();
        if !state.generals.is_empty() {
            match self.eliminate_equalities(&mut state, scratch) {
                Ok(true) => {}
                Ok(false) => return TaskOutcome::Unsat,
                Err(reason) => return TaskOutcome::Unknown(reason),
            }
        }
        let n = self.terms.len();
        let mut dist: OwnVec<i128, Alloc<'alloc>> = OwnVec::new_in(scratch);
        let mut scc: OwnVec<u32, Alloc<'alloc>> = OwnVec::new_in(scratch);
        if dist.try_reserve(n).is_err() || scc.try_reserve(n).is_err() {
            return TaskOutcome::Unknown(UnknownReason::AllocFailure);
        }
        let mut i = 0;
        while i < n {
            if dist.try_push(0).is_err() || scc.try_push(0).is_err() {
                return TaskOutcome::Unknown(UnknownReason::AllocFailure);
            }
            i += 1;
        }

        // Fixpoint: Bellman-Ford -> 0-slack SCC -> Diseq refutation -> Congruence -> Interval tightening.
        loop {
            if let Err(reason) = self.charge(1) {
                return TaskOutcome::Unknown(reason);
            }
            match self.run_bellman_ford(state.edges.as_slice(), dist.as_mut_slice()) {
                Ok(true) => {}
                Ok(false) => return TaskOutcome::Unsat,
                Err(reason) => return TaskOutcome::Unknown(reason),
            }

            if let Err(reason) = self.compute_zero_slack_sccs(
                state.edges.as_slice(),
                dist.as_slice(),
                scc.as_mut_slice(),
                scratch,
            ) {
                return TaskOutcome::Unknown(reason);
            }

            // Disequality contradiction check against entailed equalities.
            if !self.plant_ignore_diseq {
                for &dq in state.diseqs.as_slice() {
                    let u = dq.from.index();
                    let v = dq.to.index();
                    let (Some(su), Some(sv), Some(du), Some(dv)) = (
                        scc.as_slice().get(u), scc.as_slice().get(v),
                        dist.as_slice().get(u), dist.as_slice().get(v),
                    ) else {
                        return TaskOutcome::Unknown(UnknownReason::NonDifferenceIncomplete);
                    };
                    if su == sv {
                        let Some(actual) = dv.checked_sub(*du) else {
                            return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                        };
                        if actual == dq.diff {
                            return TaskOutcome::Unsat;
                        }
                    }
                }
            }

            // Congruence closure propagation over entailed equalities.
            let mut changed = false;
            if !self.plant_skip_congruence {
                match self.propagate_congruence(
                    dist.as_slice(),
                    scc.as_slice(),
                    &mut state.edges,
                ) {
                    Ok(c) => changed |= c,
                    Err(reason) => return TaskOutcome::Unknown(reason),
                }
            }

            // Exact interval extraction + general constraint refutation / tightening.
            if !state.generals.is_empty() {
                match self.propagate_intervals(&mut state, scratch) {
                    Ok(IntervalOutcome::Unsat) => return TaskOutcome::Unsat,
                    Ok(IntervalOutcome::Tightened) => changed = true,
                    Ok(IntervalOutcome::Stable) => {}
                    Err(reason) => return TaskOutcome::Unknown(reason),
                }
            }

            if !changed {
                break;
            }
        }

        // Construct shifted candidate assignment `val[t] = dist[t] - dist[ZERO]`.
        let mut vals: OwnVec<i128, Alloc<'alloc>> = OwnVec::new_in(scratch);
        if vals.try_reserve(n).is_err() {
            return TaskOutcome::Unknown(UnknownReason::AllocFailure);
        }
        let Some(&zero_d) = dist.as_slice().get(ZERO_TERM.index()) else {
            return TaskOutcome::Unknown(UnknownReason::NonDifferenceIncomplete);
        };
        for &distance in dist.as_slice() {
            let Some(v) = distance.checked_sub(zero_d) else {
                return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
            };
            if vals.try_push(v).is_err() {
                return TaskOutcome::Unknown(UnknownReason::AllocFailure);
            }
        }

        // Split-on-demand for any disequality violated by the candidate model.
        if !self.plant_ignore_diseq {
            for &dq in state.diseqs.as_slice() {
                let (Some(to), Some(from)) = (
                    vals.as_slice().get(dq.to.index()), vals.as_slice().get(dq.from.index()),
                ) else {
                    return TaskOutcome::Unknown(UnknownReason::NonDifferenceIncomplete);
                };
                let actual = match to.checked_sub(*from) {
                    Some(x) => x,
                    None => return TaskOutcome::Unknown(UnknownReason::WeightOverflow),
                };
                if actual == dq.diff {
                    // Split: `(to - from <= diff - 1) || (from - to <= -(diff + 1))`.
                    let Some(w_lt) = dq.diff.checked_sub(1) else {
                        return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                    };
                    let Some(w_gt) = dq.diff.checked_add(1).and_then(|x| x.checked_neg()) else {
                        return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                    };
                    return self.enqueue_edge_splits(
                        state,
                        &[
                            DiffEdge { from: dq.from, to: dq.to, weight: w_lt },
                            DiffEdge { from: dq.to, to: dq.from, weight: w_gt },
                        ],
                        queue,
                        scratch,
                    );
                }
            }
        }

        // Split-on-demand for Ackermann functional consistency on candidate model.
        if !self.plant_skip_congruence {
            match self.find_congruence_model_conflict(vals.as_slice(), scc.as_slice()) {
                Ok(Some((a, b))) => return self.enqueue_multi_edge_splits(state, a, b, queue, scratch),
                Ok(None) => {}
                Err(reason) => return TaskOutcome::Unknown(reason),
            }
        }

        // Check candidate model (and extremal interval models) against ALL general constraints
        // and self-verify against `self.root_pred`.
        let Some(satisfied) = self.model_satisfies_generals(vals.as_slice(), state.generals.as_slice()) else {
            return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
        };
        if satisfied {
            match self.build_and_verify_model(vals.as_slice(), alloc) {
                Ok(Some(model)) => return TaskOutcome::Sat(model),
                Ok(None) => {}
                Err(reason) => return TaskOutcome::Unknown(reason),
            }
        }

        // Probe extremal valid difference-graph potentials (`hi` and `lo` shortest paths) to
        // find concrete counterexamples for bounded linear sums (e.g., `a = 1000, b = 1000`).
        if !state.generals.is_empty() {
            if let Some(outcome) = self.probe_extremal_models(&state, scc.as_slice(), alloc) {
                return outcome;
            }
            // If there is a linear `!=` literal, split it into `<` and `>` when feasible.
            for (gi, &literal) in state.generals.as_slice().iter().enumerate() {
                if let GeneralLit::LinearNe { affine, rhs_val } = literal {
                    // Evaluate under current vals; if violated, split `aff <= rhs-1` vs `-aff <= -(rhs+1)`.
                    let Some(value) = eval_affine(affine, vals.as_slice()) else {
                        return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                    };
                    if value == rhs_val {
                        let Some(hi_b) = rhs_val.checked_sub(1) else {
                            return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                        };
                        let mut neg_aff = affine;
                        if neg_aff.scale(-1).is_err() {
                            return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                        }
                        let Some(lo_b) = rhs_val.checked_add(1).and_then(|x| x.checked_neg()) else {
                            return TaskOutcome::Unknown(UnknownReason::WeightOverflow);
                        };
                        if let Err(reason) = self.reserve_branch() {
                            return TaskOutcome::Unknown(reason);
                        }
                        let mut s1 = match state.clone_in(scratch) {
                            Ok(s) => s,
                            Err(reason) => return TaskOutcome::Unknown(reason),
                        };
                        let mut s2 = state;
                        let (Some(left), Some(right)) = (
                            s1.generals.as_mut_slice().get_mut(gi),
                            s2.generals.as_mut_slice().get_mut(gi),
                        ) else {
                            return TaskOutcome::Unknown(UnknownReason::NonDifferenceIncomplete);
                        };
                        *left = GeneralLit::LinearLe { affine, rhs_bound: hi_b };
                        *right = GeneralLit::LinearLe { affine: neg_aff, rhs_bound: lo_b };
                        if queue
                            .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: s2 })
                            .is_err()
                            || queue
                                .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: s1 })
                                .is_err()
                        {
                            return TaskOutcome::Unknown(UnknownReason::AllocFailure);
                        }
                        return TaskOutcome::Expanded;
                    }
                }
            }
        }

        // Sound fallback: never falsely claim Proved or return an unverified counterexample!
        let has_nonlinear = state.generals.as_slice().iter()
            .any(|literal| matches!(literal, GeneralLit::NonLinear { .. }));
        if has_nonlinear {
            TaskOutcome::Unknown(UnknownReason::NonLinear)
        } else {
            TaskOutcome::Unknown(UnknownReason::NonDifferenceIncomplete)
        }
    }

    /// Runs Bellman-Ford over `edges`. Returns `Ok(true)` if feasible (`dist` holds valid
    /// potentials), `Ok(false)` if a negative cycle exists (UNSAT).
    fn run_bellman_ford(
        &mut self,
        edges: &[DiffEdge],
        dist: &mut [i128],
    ) -> Result<bool, UnknownReason> {
        let n = dist.len();
        dist.fill(0);
        if edges.is_empty() {
            return Ok(true);
        }

        let mut round = 0;
        while round < n {
            let mut relaxed = false;
            for e in edges {
                self.charge(1)?;
                let u = e.from.index();
                let v = e.to.index();
                let cand = dist.get(u).ok_or(UnknownReason::NonDifferenceIncomplete)?
                    .checked_add(e.weight).ok_or(UnknownReason::WeightOverflow)?;
                let dst = dist.get_mut(v).ok_or(UnknownReason::NonDifferenceIncomplete)?;
                if cand < *dst {
                    if round + 1 == n {
                        // Negative cycle detected on the `|V|`-th iteration!
                        if self.plant_skip_neg_cycle {
                            return Ok(true);
                        }
                        return Ok(false);
                    }
                    *dst = cand;
                    relaxed = true;
                }
            }
            if !relaxed {
                return Ok(true);
            }
            round += 1;
        }
        Ok(true)
    }

    /// Computes strongly connected components of the 0-slack subgraph (`dist[u] + w == dist[v]`)
    /// using iterative Kosaraju's algorithm (zero recursion!).
    fn compute_zero_slack_sccs(
        &mut self,
        edges: &[DiffEdge],
        dist: &[i128],
        scc_out: &mut [u32],
        scratch: Alloc<'alloc>,
    ) -> Result<(), UnknownReason> {
        let n = dist.len();
        let missing = UnknownReason::NonDifferenceIncomplete;
        // u32::MAX marks unvisited vertices, so component IDs must stay below it.
        u32::try_from(n).map_err(|_| UnknownReason::AllocFailure)?;
        if scc_out.len() != n {
            return Err(missing);
        }
        let slots = n.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
        // Build CSR adjacency for forward & reverse 0-slack edges.
        let mut fwd_deg: OwnVec<u32, Alloc<'alloc>> = OwnVec::new_in(scratch);
        let mut rev_deg: OwnVec<u32, Alloc<'alloc>> = OwnVec::new_in(scratch);
        fwd_deg.try_reserve(slots).map_err(|_| UnknownReason::AllocFailure)?;
        rev_deg.try_reserve(slots).map_err(|_| UnknownReason::AllocFailure)?;
        let mut i = 0;
        while i <= n {
            fwd_deg.try_push(0).map_err(|_| UnknownReason::AllocFailure)?;
            rev_deg.try_push(0).map_err(|_| UnknownReason::AllocFailure)?;
            i += 1;
        }

        // Every degree, prefix and cursor is bounded by the total tight edge count.
        let mut tight_count = 0u32;
        for e in edges {
            let u = e.from.index();
            let v = e.to.index();
            if dist.get(u).ok_or(missing)?.checked_add(e.weight)
                .ok_or(UnknownReason::WeightOverflow)? == *dist.get(v).ok_or(missing)? {
                tight_count = tight_count.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
                let fwd = fwd_deg.as_mut_slice().get_mut(u + 1).ok_or(missing)?;
                let rev = rev_deg.as_mut_slice().get_mut(v + 1).ok_or(missing)?;
                *fwd = fwd.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
                *rev = rev.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
            }
        }

        // Prefix sums.
        for degrees in [fwd_deg.as_mut_slice(), rev_deg.as_mut_slice()] {
            let mut sum = 0u32;
            for degree in degrees {
                sum = sum.checked_add(*degree).ok_or(UnknownReason::AllocFailure)?;
                *degree = sum;
            }
        }

        let tight_count = usize::try_from(tight_count).map_err(|_| UnknownReason::AllocFailure)?;
        let mut fwd_adj: OwnVec<TermId, Alloc<'alloc>> = OwnVec::new_in(scratch);
        let mut rev_adj: OwnVec<TermId, Alloc<'alloc>> = OwnVec::new_in(scratch);
        fwd_adj.try_reserve(tight_count).map_err(|_| UnknownReason::AllocFailure)?;
        rev_adj.try_reserve(tight_count).map_err(|_| UnknownReason::AllocFailure)?;
        let mut fill = 0;
        while fill < tight_count {
            fwd_adj.try_push(ZERO_TERM).map_err(|_| UnknownReason::AllocFailure)?;
            rev_adj.try_push(ZERO_TERM).map_err(|_| UnknownReason::AllocFailure)?;
            fill += 1;
        }

        let mut fwd_cur: OwnVec<u32, Alloc<'alloc>> = OwnVec::new_in(scratch);
        let mut rev_cur: OwnVec<u32, Alloc<'alloc>> = OwnVec::new_in(scratch);
        fwd_cur.try_extend_from_slice(fwd_deg.as_slice().get(..n).ok_or(missing)?)
            .map_err(|_| UnknownReason::AllocFailure)?;
        rev_cur.try_extend_from_slice(rev_deg.as_slice().get(..n).ok_or(missing)?)
            .map_err(|_| UnknownReason::AllocFailure)?;

        for e in edges {
            let u = e.from.index();
            let v = e.to.index();
            if dist.get(u).ok_or(missing)?.checked_add(e.weight)
                .ok_or(UnknownReason::WeightOverflow)? == *dist.get(v).ok_or(missing)? {
                let cursor = fwd_cur.as_mut_slice().get_mut(u).ok_or(missing)?;
                let fp = usize::try_from(*cursor).map_err(|_| UnknownReason::AllocFailure)?;
                *fwd_adj.as_mut_slice().get_mut(fp).ok_or(missing)? = e.to;
                *cursor = cursor.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
                let cursor = rev_cur.as_mut_slice().get_mut(v).ok_or(missing)?;
                let rp = usize::try_from(*cursor).map_err(|_| UnknownReason::AllocFailure)?;
                *rev_adj.as_mut_slice().get_mut(rp).ok_or(missing)? = e.from;
                *cursor = cursor.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
            }
        }

        // Pass 1: iterative DFS on forward graph to compute finish order.
        let mut visited: OwnVec<u8, Alloc<'alloc>> = OwnVec::new_in(scratch);
        visited.try_reserve(n).map_err(|_| UnknownReason::AllocFailure)?;
        let mut k = 0;
        while k < n {
            visited.try_push(0).map_err(|_| UnknownReason::AllocFailure)?;
            k += 1;
        }

        let mut order: OwnVec<TermId, Alloc<'alloc>> = OwnVec::new_in(scratch);
        order.try_reserve(n).map_err(|_| UnknownReason::AllocFailure)?;
        let mut stack: OwnVec<(TermId, u32), Alloc<'alloc>> = OwnVec::new_in(scratch);

        let mut start = 0;
        while start < n {
            let mark = visited.as_mut_slice().get_mut(start).ok_or(missing)?;
            if *mark == 0 {
                *mark = 1;
                stack
                    .try_push((TermId(start), *fwd_deg.as_slice().get(start).ok_or(missing)?))
                    .map_err(|_| UnknownReason::AllocFailure)?;
                while let Some((node, edge_pos)) = stack.pop() {
                    self.charge(1)?;
                    let end = *fwd_deg.as_slice().get(node.index() + 1).ok_or(missing)?;
                    if edge_pos < end {
                        let offset = usize::try_from(edge_pos)
                            .map_err(|_| UnknownReason::AllocFailure)?;
                        let next = *fwd_adj.as_slice().get(offset).ok_or(missing)?;
                        stack
                            .try_push((node, edge_pos + 1))
                            .map_err(|_| UnknownReason::AllocFailure)?;
                        let next_index = next.index();
                        let mark = visited.as_mut_slice().get_mut(next_index).ok_or(missing)?;
                        if *mark == 0 {
                            *mark = 1;
                            stack
                                .try_push((next, *fwd_deg.as_slice().get(next_index).ok_or(missing)?))
                                .map_err(|_| UnknownReason::AllocFailure)?;
                        }
                    } else {
                        order.try_push(node).map_err(|_| UnknownReason::AllocFailure)?;
                    }
                }
            }
            start += 1;
        }

        // Pass 2: iterative DFS on reversed graph in reverse finish order.
        scc_out.fill(u32::MAX);
        let mut comp_id = 0u32;
        let mut rev_stack: OwnVec<TermId, Alloc<'alloc>> = OwnVec::new_in(scratch);
        for &root in order.as_slice().iter().rev() {
            let root_index = root.index();
            let mark = scc_out.get_mut(root_index).ok_or(missing)?;
            if *mark == u32::MAX {
                *mark = comp_id;
                rev_stack.try_push(root).map_err(|_| UnknownReason::AllocFailure)?;
                while let Some(u) = rev_stack.pop() {
                    self.charge(1)?;
                    let u_index = u.index();
                    let mut pos = *rev_deg.as_slice().get(u_index).ok_or(missing)?;
                    let end = *rev_deg.as_slice().get(u_index + 1).ok_or(missing)?;
                    while pos < end {
                        let offset =
                            usize::try_from(pos).map_err(|_| UnknownReason::AllocFailure)?;
                        let nb = *rev_adj.as_slice().get(offset).ok_or(missing)?;
                        let nb_index = nb.index();
                        let mark = scc_out.get_mut(nb_index).ok_or(missing)?;
                        if *mark == u32::MAX {
                            *mark = comp_id;
                            rev_stack.try_push(nb).map_err(|_| UnknownReason::AllocFailure)?;
                        }
                        pos += 1;
                    }
                }
                comp_id = comp_id.checked_add(1).ok_or(UnknownReason::AllocFailure)?;
            }
        }
        Ok(())
    }

    #[inline]
    fn entailed_equal(a: TermId, b: TermId, dist: &[i128], scc: &[u32]) -> Result<bool, UnknownReason> {
        let entry = |id: TermId| scc.get(id.index()).zip(dist.get(id.index()))
            .ok_or(UnknownReason::NonDifferenceIncomplete);
        Ok(entry(a)? == entry(b)?)
    }

    /// Propagates congruence equalities (`a == b ==> len(a) == len(b)`, `f(a) == f(b)`,
    /// `g(a, c) == g(b, d)`). Returns `true` if any new equality edges were added.
    fn propagate_congruence(
        &mut self,
        dist: &[i128],
        scc: &[u32],
        edges: &mut OwnVec<DiffEdge, Alloc<'alloc>>,
    ) -> Result<bool, UnknownReason> {
        let n = self.terms.len();
        let mut changed = false;
        let mut i = 0;
        while i < n {
            let ti = *self.terms.terms.as_slice().get(i).ok_or(UnknownReason::NonDifferenceIncomplete)?;
            if !matches!(ti, Term::Len(_) | Term::App { .. }) {
                i += 1;
                continue;
            }
            let mut j = i + 1;
            while j < n {
                self.charge(1)?;
                let tj = *self.terms.terms.as_slice().get(j).ok_or(UnknownReason::NonDifferenceIncomplete)?;
                let congruent = match (ti, tj) {
                    (Term::Len(va), Term::Len(vb)) => {
                        match (
                            self.terms.find_term(Term::Var(va)),
                            self.terms.find_term(Term::Var(vb)),
                        ) {
                            (Some(ta), Some(tb)) => Self::entailed_equal(ta, tb, dist, scc)?,
                            (None, None | Some(_)) | (Some(_), None) => false,
                        }
                    }
                    (
                        Term::App { func: f1, args_start: a, args_len: n1 },
                        Term::App { func: f2, args_start: b, args_len: n2 },
                    ) if f1 == f2 && n1 == n2 => {
                        self.charge(u32::from(n1))?;
                        let mut equal = true;
                        for (&x, &y) in self.terms.arguments(a, n1)?.iter().zip(self.terms.arguments(b, n2)?) {
                            if !Self::entailed_equal(x, y, dist, scc)? {
                                equal = false;
                                break;
                            }
                        }
                        equal
                    }
                    (
                        Term::Zero | Term::Var(_) | Term::ConstAlias(_) | Term::ShiftAlias { .. }
                        | Term::Opaque(_) | Term::Len(_) | Term::App { .. },
                        Term::Zero | Term::Var(_) | Term::ConstAlias(_) | Term::ShiftAlias { .. }
                        | Term::Opaque(_) | Term::Len(_) | Term::App { .. },
                    ) => false,
                };
                if congruent
                    && !Self::entailed_equal(TermId(i), TermId(j), dist, scc)?
                {
                    self.charge(1)?;
                    let a = TermId(i);
                    let b = TermId(j);
                    edges
                        .try_push(DiffEdge { from: a, to: b, weight: 0 })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                    edges
                        .try_push(DiffEdge { from: b, to: a, weight: 0 })
                        .map_err(|_| UnknownReason::AllocFailure)?;
                    changed = true;
                }
                j += 1;
            }
            i += 1;
        }
        Ok(changed)
    }

    /// Computes exact per-term intervals `[lo, hi]` from `ZERO_TERM` shortest paths, checks
    /// general linear/non-linear constraints for refutation, and performs sound backward interval
    /// tightening into the difference graph.
    fn propagate_intervals(
        &mut self,
        state: &mut BranchState<'alloc>,
        scratch: Alloc<'alloc>,
    ) -> Result<IntervalOutcome, UnknownReason> {
        let intervals = self.compute_term_intervals(state.edges.as_slice(), scratch)?;
        let mut tightened = false;

        for &literal in state.generals.as_slice() {
            self.charge(1)?;
            match literal {
                GeneralLit::LinearLe { affine, rhs_bound } => {
                    let iv = eval_affine_interval(affine, intervals.as_slice())?;
                    if let Some(lo) = iv.lo {
                        if lo > rhs_bound {
                            return Ok(IntervalOutcome::Unsat);
                        }
                    }
                    // Backward tightening for each term `c_j * t_j <= rhs_bound - Σ_{i!=j} c_i * t_i`.
                    let active = affine.active_terms();
                    for (j, &(tj, cj)) in active.iter().enumerate() {
                        let mut rest_lo: Option<i128> = Some(0);
                        for (k, &(tk, ck)) in active.iter().enumerate() {
                            if k != j {
                                let term_iv = intervals.as_slice().get(tk.index())
                                    .ok_or(UnknownReason::NonDifferenceIncomplete)?.scale(ck)?;
                                rest_lo = match (rest_lo, term_iv.lo) {
                                    (Some(acc), Some(tlo)) => Some(acc.checked_add(tlo)
                                        .ok_or(UnknownReason::WeightOverflow)?),
                                    (None, None | Some(_)) | (Some(_), None) => None,
                                };
                                if rest_lo.is_none() {
                                    break;
                                }
                            }
                        }
                        if let Some(rlo) = rest_lo {
                            let rem = rhs_bound.checked_sub(rlo).ok_or(UnknownReason::WeightOverflow)?;
                            let cur = intervals.as_slice().get(tj.index())
                                .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                            // A negative coefficient yields -t <= floor(rem / -cj).
                            // Keep the quotient as the edge weight in either direction.
                            let magnitude = cj.checked_abs().ok_or(UnknownReason::WeightOverflow)?;
                            let weight = rem.checked_div_euclid(magnitude)
                                .ok_or(UnknownReason::WeightOverflow)?;
                            let (from, to, improves) = if cj > 0 {
                                (ZERO_TERM, tj, cur.hi.map_or(true, |h| weight < h))
                            } else {
                                let lo = weight.checked_neg().ok_or(UnknownReason::WeightOverflow)?;
                                (tj, ZERO_TERM, cur.lo.map_or(true, |l| lo > l))
                            };
                            if improves {
                                state.edges.try_push(DiffEdge { from, to, weight })
                                    .map_err(|_| UnknownReason::AllocFailure)?;
                                tightened = true;
                            }
                        }
                    }
                }
                GeneralLit::LinearNe { affine, rhs_val } => {
                    let iv = eval_affine_interval(affine, intervals.as_slice())?;
                    if iv.lo == Some(rhs_val) && iv.hi == Some(rhs_val) {
                        return Ok(IntervalOutcome::Unsat);
                    }
                }
                GeneralLit::NonLinear { op, lhs, rhs } => {
                    let il = self.eval_expr_interval(lhs, intervals.as_slice(), 0)?;
                    let ir_iv = self.eval_expr_interval(rhs, intervals.as_slice(), 0)?;
                    let diff = il.sub(ir_iv)?;
                    let unsat = match op {
                        CmpOp::Lt => diff.lo.is_some_and(|l| l >= 0),
                        CmpOp::Le => diff.lo.is_some_and(|l| l > 0),
                        CmpOp::Gt => diff.hi.is_some_and(|h| h <= 0),
                        CmpOp::Ge => diff.hi.is_some_and(|h| h < 0),
                        CmpOp::Eq => {
                            diff.lo.is_some_and(|l| l > 0) || diff.hi.is_some_and(|h| h < 0)
                        }
                        CmpOp::Ne => diff.lo == Some(0) && diff.hi == Some(0),
                    };
                    if unsat {
                        return Ok(IntervalOutcome::Unsat);
                    }
                }
            }
        }

        if tightened { Ok(IntervalOutcome::Tightened) } else { Ok(IntervalOutcome::Stable) }
    }

    fn compute_term_intervals(
        &mut self,
        edges: &[DiffEdge],
        scratch: Alloc<'alloc>,
    ) -> Result<OwnVec<Interval, Alloc<'alloc>>, UnknownReason> {
        let n = self.terms.len();
        let mut hi: OwnVec<Option<i128>, Alloc<'alloc>> = OwnVec::new_in(scratch);
        let mut neg_lo: OwnVec<Option<i128>, Alloc<'alloc>> = OwnVec::new_in(scratch);
        hi.try_reserve(n).map_err(|_| UnknownReason::AllocFailure)?;
        neg_lo.try_reserve(n).map_err(|_| UnknownReason::AllocFailure)?;
        let mut i = 0;
        while i < n {
            hi.try_push(if i == ZERO_TERM.index() { Some(0) } else { None })
                .map_err(|_| UnknownReason::AllocFailure)?;
            neg_lo
                .try_push(if i == ZERO_TERM.index() { Some(0) } else { None })
                .map_err(|_| UnknownReason::AllocFailure)?;
            i += 1;
        }

        // Forward Bellman-Ford from `ZERO_TERM` -> exact upper bounds `hi[v]`.
        let mut r = 0;
        while r < n {
            let mut changed = false;
            for e in edges {
                self.charge(1)?;
                if let Some(du) = *hi.as_slice().get(e.from.index())
                    .ok_or(UnknownReason::NonDifferenceIncomplete)? {
                    let cand = du.checked_add(e.weight).ok_or(UnknownReason::WeightOverflow)?;
                    let dst = hi.as_mut_slice().get_mut(e.to.index())
                        .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                    if dst.map_or(true, |cur| cand < cur) {
                        *dst = Some(cand);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
            r += 1;
        }

        // Reverse Bellman-Ford to `ZERO_TERM` -> exact lower bounds `-neg_lo[u]`.
        r = 0;
        while r < n {
            let mut changed = false;
            for e in edges {
                self.charge(1)?;
                if let Some(dv) = *neg_lo.as_slice().get(e.to.index())
                    .ok_or(UnknownReason::NonDifferenceIncomplete)? {
                    let cand = dv.checked_add(e.weight).ok_or(UnknownReason::WeightOverflow)?;
                    let dst = neg_lo.as_mut_slice().get_mut(e.from.index())
                        .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                    if dst.map_or(true, |cur| cand < cur) {
                        *dst = Some(cand);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
            r += 1;
        }

        let mut out: OwnVec<Interval, Alloc<'alloc>> = OwnVec::new_in(scratch);
        out.try_reserve(n).map_err(|_| UnknownReason::AllocFailure)?;
        for (&neg, &upper) in neg_lo.as_slice().iter().zip(hi.as_slice()) {
            let lo = neg.map(|nl| nl.checked_neg().ok_or(UnknownReason::WeightOverflow))
                .transpose()?;
            out.try_push(Interval { lo, hi: upper }).map_err(|_| UnknownReason::AllocFailure)?;
        }
        Ok(out)
    }

    fn eval_expr_interval(
        &mut self,
        expr: ExprId,
        intervals: &[Interval],
        depth: u32,
    ) -> Result<Interval, UnknownReason> {
        let terms = self.terms;
        let missing = UnknownReason::NonDifferenceIncomplete;
        let bounds = |term: Option<TermId>| {
            term.and_then(|t| intervals.get(t.index()).copied()).ok_or(missing)
        };
        terms.fold_arithmetic::<Interval>(self.ir, expr, depth, self.budget, |id, op, values| {
            let result = match op {
                Expr::Const(c) => Interval::exact(c),
                Expr::Var(v) => bounds(terms.find_term(Term::Var(v)))?,
                Expr::Len(v) => bounds(terms.find_term(Term::Len(v)))?,
                Expr::App { .. } => bounds(terms.application(id))?,
                Expr::Ite { .. } | Expr::Bool(_) => return Err(missing),
                Expr::Neg(_) => values.pop().ok_or(missing)?.scale(-1)?,
                Expr::Add(..) => {
                    let rhs = values.pop().ok_or(missing)?;
                    values.pop().ok_or(missing)?.add(rhs)?
                }
                Expr::Sub(..) => {
                    let rhs = values.pop().ok_or(missing)?;
                    values.pop().ok_or(missing)?.sub(rhs)?
                }
                Expr::Mul(..) => {
                    let rhs = values.pop().ok_or(missing)?;
                    values.pop().ok_or(missing)?.mul(rhs)?
                }
            };
            Ok(Some(result))
        })?.ok_or(missing)
    }

    /// For a conflicting model, split one argument pair whose equality is still open.
    /// On the equality branch the next SCC pass merges that pair, so subsequent splits
    /// advance through the tuple until congruence forces equal outputs.
    fn find_congruence_model_conflict(
        &mut self,
        vals: &[i128],
        scc: &[u32],
    ) -> Result<Option<(TermId, TermId)>, UnknownReason> {
        let value = |t: TermId| vals.get(t.index()).copied().ok_or(UnknownReason::NonDifferenceIncomplete);
        for (i, &ti) in self.terms.terms.as_slice().iter().enumerate() {
            if !matches!(ti, Term::Len(_) | Term::App { .. }) {
                continue;
            }
            for (j, &tj) in self.terms.terms.as_slice().iter().enumerate().skip(i + 1) {
                self.budget.charge(1).map_err(|(used, limit)| {
                    UnknownReason::StepBudgetExhausted { used, limit }
                })?;
                if value(TermId(i))? != value(TermId(j))? {
                    match (ti, tj) {
                        (Term::Len(va), Term::Len(vb)) => {
                            let a = self.terms.find_term(Term::Var(va))
                                .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                            let b = self.terms.find_term(Term::Var(vb))
                                .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                            if value(a)? == value(b)? {
                                return Ok(Some((a, b)));
                            }
                        }
                        (
                            Term::App { func: f1, args_start: a, args_len: n1 },
                            Term::App { func: f2, args_start: b, args_len: n2 },
                        ) if f1 == f2 && n1 == n2 => {
                            self.budget.charge(u32::from(n1)).map_err(|(used, limit)| {
                                UnknownReason::StepBudgetExhausted { used, limit }
                            })?;
                            let mut split = None;
                            let mut equal = true;
                            for (&x, &y) in self.terms.arguments(a, n1)?.iter().zip(self.terms.arguments(b, n2)?) {
                                if value(x)? != value(y)? {
                                    equal = false;
                                    break;
                                }
                                if split.is_none() && !Self::entailed_equal(x, y, vals, scc)? {
                                    split = Some((x, y));
                                }
                            }
                            if equal {
                                return split.map(Some).ok_or(UnknownReason::NonDifferenceIncomplete);
                            }
                        }
                        (
                            Term::Zero | Term::Var(_) | Term::ConstAlias(_) | Term::ShiftAlias { .. }
                            | Term::Opaque(_) | Term::Len(_) | Term::App { .. },
                            Term::Zero | Term::Var(_) | Term::ConstAlias(_) | Term::ShiftAlias { .. }
                            | Term::Opaque(_) | Term::Len(_) | Term::App { .. },
                        ) => {}
                    }
                }
            }
        }
        Ok(None)
    }

    fn enqueue_edge_splits(
        &mut self,
        state: BranchState<'alloc>,
        choices: &[DiffEdge],
        queue: &mut OwnVec<TableauTask<'alloc>, Alloc<'alloc>>,
        scratch: Alloc<'alloc>,
    ) -> TaskOutcome<'id> {
        for (idx, &choice) in choices.iter().enumerate() {
            if idx + 1 < choices.len() {
                if let Err(reason) = self.reserve_branch() {
                    return TaskOutcome::Unknown(reason);
                }
            }
            let mut branch = match state.clone_in(scratch) {
                Ok(s) => s,
                Err(reason) => return TaskOutcome::Unknown(reason),
            };
            if branch.edges.try_push(choice).is_err() {
                return TaskOutcome::Unknown(UnknownReason::AllocFailure);
            }
            if queue
                .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: branch })
                .is_err()
            {
                return TaskOutcome::Unknown(UnknownReason::AllocFailure);
            }
        }
        TaskOutcome::Expanded
    }

    fn enqueue_multi_edge_splits(
        &mut self,
        state: BranchState<'alloc>,
        a: TermId,
        b: TermId,
        queue: &mut OwnVec<TableauTask<'alloc>, Alloc<'alloc>>,
        scratch: Alloc<'alloc>,
    ) -> TaskOutcome<'id> {
        // The three exhaustive cases are a < b, b < a, and a == b.
        if let Err(reason) = self.reserve_branch() {
            return TaskOutcome::Unknown(reason);
        }
        if let Err(reason) = self.reserve_branch() {
            return TaskOutcome::Unknown(reason);
        }

        let mut b1 = match state.clone_in(scratch) {
            Ok(s) => s,
            Err(reason) => return TaskOutcome::Unknown(reason),
        };
        let mut b2 = match state.clone_in(scratch) {
            Ok(s) => s,
            Err(reason) => return TaskOutcome::Unknown(reason),
        };
        let mut b3 = state;
        if b1.edges.try_push(DiffEdge { from: b, to: a, weight: -1 }).is_err()
            || b2.edges.try_push(DiffEdge { from: a, to: b, weight: -1 }).is_err()
            || b3.edges.try_push(DiffEdge { from: a, to: b, weight: 0 }).is_err()
            || b3.edges.try_push(DiffEdge { from: b, to: a, weight: 0 }).is_err()
        {
            return TaskOutcome::Unknown(UnknownReason::AllocFailure);
        }

        if queue
            .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: b3 })
            .is_err()
            || queue
                .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: b2 })
                .is_err()
            || queue
                .try_push(TableauTask { goals: OwnVec::new_in(scratch), state: b1 })
                .is_err()
        {
            return TaskOutcome::Unknown(UnknownReason::AllocFailure);
        }
        TaskOutcome::Expanded
    }

    fn model_satisfies_generals(&self, vals: &[i128], generals: &[GeneralLit]) -> Option<bool> {
        for &lit in generals {
            let satisfied = match lit {
                GeneralLit::LinearLe { affine, rhs_bound } => eval_affine(affine, vals)? <= rhs_bound,
                GeneralLit::LinearNe { affine, rhs_val } => eval_affine(affine, vals)? != rhs_val,
                // Nonlinear terms are rechecked by build_and_verify_model.
                GeneralLit::NonLinear { .. } => true,
            };
            if !satisfied {
                return Some(false);
            }
        }
        Some(true)
    }

    fn probe_extremal_models(
        &mut self,
        state: &BranchState<'alloc>,
        scc: &[u32],
        alloc: &BrandedAlloc<'id, Alloc<'alloc>>,
    ) -> Option<TaskOutcome<'id>> {
        let scratch = *alloc.alloc();
        let intervals = match self.compute_term_intervals(state.edges.as_slice(), scratch) {
            Ok(intervals) => intervals,
            Err(reason) => return Some(TaskOutcome::Unknown(reason)),
        };
        let n = self.terms.len();

        // Try upper-bound assignment (`hi[t]`) and lower-bound assignment (`lo[t]`) if all terms
        // have finite bounds and all difference edges & disequalities & congruence hold.
        for use_hi in [true, false] {
            let mut vals: OwnVec<i128, Alloc<'alloc>> = OwnVec::new_in(scratch);
            if vals.try_reserve(n).is_err() {
                return Some(TaskOutcome::Unknown(UnknownReason::AllocFailure));
            }
            let mut all_finite = true;
            for interval in intervals.as_slice() {
                let v = if use_hi { interval.hi } else { interval.lo };
                match v {
                    Some(x) => {
                        if vals.try_push(x).is_err() {
                            return Some(TaskOutcome::Unknown(UnknownReason::AllocFailure));
                        }
                    }
                    None => {
                        all_finite = false;
                        break;
                    }
                }
            }
            if !all_finite {
                continue;
            }
            let candidate = || {
                let value = |term: TermId| vals.as_slice().get(term.index()).copied()
                    .ok_or(UnknownReason::NonDifferenceIncomplete);
                let difference = |to, from| value(to)?.checked_sub(value(from)?)
                    .ok_or(UnknownReason::WeightOverflow);
                for edge in state.edges.as_slice() {
                    if difference(edge.to, edge.from)? > edge.weight {
                        return Ok(false);
                    }
                }
                if !self.plant_ignore_diseq {
                    for dq in state.diseqs.as_slice() {
                        if difference(dq.to, dq.from)? == dq.diff {
                            return Ok(false);
                        }
                    }
                }
                self.model_satisfies_generals(vals.as_slice(), state.generals.as_slice())
                    .ok_or(UnknownReason::WeightOverflow)
            };
            match candidate() {
                Err(reason) => return Some(TaskOutcome::Unknown(reason)),
                Ok(false) => continue,
                Ok(true) => {}
            }
            if !self.plant_skip_congruence {
                match self.find_congruence_model_conflict(vals.as_slice(), scc) {
                    Ok(Some(_)) => continue,
                    Ok(None) => {}
                    Err(reason) => return Some(TaskOutcome::Unknown(reason)),
                }
            }
            match self.build_and_verify_model(vals.as_slice(), alloc) {
                Ok(Some(model)) => return Some(TaskOutcome::Sat(model)),
                Ok(None) => {}
                Err(reason) => return Some(TaskOutcome::Unknown(reason)),
            }
        }
        None
    }

    /// Builds a sorted, deterministic [`Model`] from `vals` and **self-verifies** that
    /// `ir.eval_pred(root_pred, &model) == Some(false)` AND all sort/len/congruence invariants hold.
    fn build_and_verify_model(
        &self,
        vals: &[i128],
        alloc: &BrandedAlloc<'id, Alloc<'alloc>>,
    ) -> Result<Option<Model<'id>>, UnknownReason> {
        let mut bindings =
            LinearGuard::new(CompactVec::new(), |v: CompactVec<ModelBinding>| {
                v.drop_with(*alloc.alloc());
            });
        let mut app_args = LinearGuard::new(CompactVec::new(), |v: CompactVec<i128>| {
            v.drop_with(*alloc.alloc());
        });

        if vals.len() != self.terms.len() {
            return Err(UnknownReason::NonDifferenceIncomplete);
        }
        'terms: for (&term, &v) in self.terms.terms.as_slice().iter().zip(vals) {
            let key = match term {
                Term::Zero | Term::ConstAlias(_) | Term::ShiftAlias { .. } | Term::Opaque(_) => {
                    continue;
                }
                Term::Var(var) => {
                    let info = self.ir.var_info(var).map_err(UnknownReason::IrError)?;
                    if !info.sort.contains(v) {
                        return Ok(None);
                    }
                    ModelKey::Var(var)
                }
                Term::Len(var) => {
                    if v < 0 {
                        return Ok(None);
                    }
                    ModelKey::Len(var)
                }
                Term::App { func, args_start, args_len } => {
                    let start = app_args.len();
                    for arg in self.terms.arguments(args_start, args_len)? {
                        let value = *vals.get(arg.index()).ok_or(UnknownReason::NonDifferenceIncomplete)?;
                        with alloc = *alloc.alloc() { app_args.try_push(value) }
                            .map_err(|_| UnknownReason::AllocFailure)?;
                    }
                    // Different symbolic tuples can coincide in the candidate model.
                    // Compare concrete arguments before publishing a unique binding.
                    let tuple = app_args.as_slice().get(start..)
                        .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                    for binding in bindings.as_slice() {
                        let ModelKey::App { func: other, args_start: offset, args_len: len } = binding.key
                        else {
                            continue;
                        };
                        if func == other && args_len == len {
                            let offset = usize::try_from(offset).map_err(|_| UnknownReason::AllocFailure)?;
                            let previous = app_args.as_slice().get(offset..)
                                .and_then(|tail| tail.get(..usize::from(len)))
                                .ok_or(UnknownReason::NonDifferenceIncomplete)?;
                            if previous == tuple {
                                if binding.value != v {
                                    return Ok(None);
                                }
                                app_args.truncate(start);
                                continue 'terms;
                            }
                        }
                    }
                    let args_start = u32::try_from(start).map_err(|_| UnknownReason::AllocFailure)?;
                    ModelKey::App { func, args_start, args_len }
                }
            };

            with alloc = *alloc.alloc() { bindings.try_push(ModelBinding { key, value: v }) }
                .map_err(|_| UnknownReason::AllocFailure)?;
        }

        bindings.as_mut_slice().sort_unstable_by_key(|binding| binding.key);
        let model = Model::from_bindings(
            LinearGuard::dismiss(bindings),
            LinearGuard::dismiss(app_args),
        );

        // Self-verify: the counterexample MUST genuinely falsify the active obligation!
        let falsifies = if self.pruned_mode {
            eval_pruned_falsifies(self.ir, self.assumptions, self.goal_pred, &model)
        } else {
            self.ir.eval_pred(self.root_pred, &model) == Some(false)
        };
        if falsifies {
            Ok(Some(model))
        } else {
            model.free(alloc);
            Ok(None)
        }
    }
}

fn eval_pruned_falsifies(
    ir: &VerifyIr<'_>,
    assumptions: &[PredId],
    goal: PredId,
    model: &Model<'_>,
) -> bool {
    for &assumption in assumptions {
        if ir.eval_pred(assumption, model) != Some(true) {
            return false;
        }
    }
    ir.eval_pred(goal, model) == Some(false)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IntervalOutcome {
    Unsat,
    Tightened,
    Stable,
}

fn eval_affine(affine: AffineExpr, vals: &[i128]) -> Option<i128> {
    let mut acc = affine.constant;
    for &(tid, c) in affine.active_terms() {
        let term = vals.get(tid.index())?.checked_mul(c)?;
        acc = acc.checked_add(term)?;
    }
    Some(acc)
}

fn eval_affine_interval(affine: AffineExpr, intervals: &[Interval]) -> Result<Interval, UnknownReason> {
    let mut acc = Interval::exact(affine.constant);
    for &(tid, c) in affine.active_terms() {
        acc = acc.add(intervals.get(tid.index()).ok_or(UnknownReason::NonDifferenceIncomplete)?.scale(c)?)?;
    }
    Ok(acc)
}

fn gcd_coeffs(terms: &[(TermId, i128)]) -> Result<i128, UnknownReason> {
    let mut g = 0i128;
    for &(_, coefficient) in terms {
        // Validate every coefficient even after the common divisor reaches one.
        let mut b = coefficient.checked_abs().ok_or(UnknownReason::WeightOverflow)?;
        if g != 1 {
            while b != 0 {
                let remainder = g % b;
                g = b;
                b = remainder;
            }
        }
    }
    Ok(g)
}
