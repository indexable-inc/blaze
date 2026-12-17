//! Gradual `unsafe` proof obligation escalation and functional `refines` checker (Rules 3, 18,
//! 21, 30, 71, 73, 74).
//!
//! - [`UnsafeObligationKind`] & [`UnsafeObligation`]: item-relative (`span_offset`, Rule 71)
//!   obligations for every `unsafe` precondition (`PtrInBounds`, `PtrAligned`, `PtrNonNull`,
//!   `NoMutableAlias`, `ValidBitPattern`, `CustomInvariant`), graduating from
//!   [`UnsafeProofStatus::Unproven`] to [`UnsafeProofStatus::Proved`] via [`ProofKernel`] or
//!   explicitly audited [`UnsafeProofStatus::TrustedAxiom`].
//! - [`write_unproven_diagnostic`]: writes an actionable diagnostic without storing an allocator.
//! - [`RefinementSpec`] & [`check_refinement`]: proves that an imperative / SIMD / `unsafe`
//!   kernel matches a pure functional reference specification across bounded algebraic/interval
//!   preconditions using `blaze-verify`'s existing unbounded inductive solver and [`ProofKernel`],
//!   emitting a sealed [`ProofCert`] on success and a self-verified concrete counterexample on
//!   mismatch.

#![blaze::sans_io]

use blaze_own::brand::Brand;
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith};

use crate::ProofHint;
use crate::hint::synthesize_proof_hint;
use crate::ir::{
    ExprId, IntSort, Model, PredId, ProveBudget, StepBudget, StmtId, VarId, VerifyError, VerifyIr,
    format_u32_decimal,
};
use crate::proof_db::{
    BodyDigest, CertDigest, DigestComponent, ItemId, KernelReject, ObligationDigest, ObligationKind, ProofCert,
    ProofDb, ProofDbError, ProofKernel, ProofKey, ProofObligation, ProofWitness,
    RefinementWitnessData, SpecDigest, TaggedHasher, UnsafeDischargeWitnessData, rule_bits,
    domain_point_count, witness_tags,
};
use crate::solver::{
    ProofDigest, UnknownReason, Verdict, VerifiedProof, prove_pred, prove_pred_with_step_budget,
    verify_contract,
};
use crate::vc::{BoundsObligation, VcObligation};

const DOMAIN_UNSAFE_OBLIGATION: &str = "blaze-verify v1 unsafe-obligation";
const DOMAIN_AXIOM_REASON: &str = "blaze-verify v1 trusted-axiom-reason";

/// Content-addressed BLAKE3 digest of an explicit human-audited axiom justification string.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AxiomReasonDigest(pub [u8; 32]);

impl AxiomReasonDigest {
    /// Computes a deterministic digest of an axiom justification string.
    pub fn from_reason(reason: &str) -> AxiomReasonDigest {
        let mut w = TaggedHasher::new(DOMAIN_AXIOM_REASON);
        w.write_bytes(reason.as_bytes());
        AxiomReasonDigest(w.finish())
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Classification of the safety invariant required by an `unsafe` operation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnsafeObligationKind {
    PtrInBounds,
    PtrAligned,
    PtrNonNull,
    NoMutableAlias,
    ValidBitPattern,
    CustomInvariant,
}

impl UnsafeObligationKind {
    /// Wire tag used inside deterministic obligation digests.
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        match self {
            UnsafeObligationKind::PtrInBounds => 1,
            UnsafeObligationKind::PtrAligned => 2,
            UnsafeObligationKind::PtrNonNull => 3,
            UnsafeObligationKind::NoMutableAlias => 4,
            UnsafeObligationKind::ValidBitPattern => 5,
            UnsafeObligationKind::CustomInvariant => 6,
        }
    }

    /// Stable static diagnostic name.
    #[inline]
    pub const fn tag(self) -> &'static str {
        match self {
            UnsafeObligationKind::PtrInBounds => "ptr_in_bounds",
            UnsafeObligationKind::PtrAligned => "ptr_aligned",
            UnsafeObligationKind::PtrNonNull => "ptr_non_null",
            UnsafeObligationKind::NoMutableAlias => "no_mutable_alias",
            UnsafeObligationKind::ValidBitPattern => "valid_bit_pattern",
            UnsafeObligationKind::CustomInvariant => "custom_invariant",
        }
    }

    /// Concise guidance naming what must be proven to discharge this obligation.
    #[inline]
    pub const fn guidance(self) -> &'static str {
        match self {
            UnsafeObligationKind::PtrInBounds => {
                "prove live && 0 <= offset && offset + width <= len for dereferenced pointer"
            }
            UnsafeObligationKind::PtrAligned => "prove address is aligned to target layout",
            UnsafeObligationKind::PtrNonNull => "prove pointer address is strictly non-zero",
            UnsafeObligationKind::NoMutableAlias => "prove disjointness of mutable references",
            UnsafeObligationKind::ValidBitPattern => "prove bit pattern satisfies target type invariant",
            UnsafeObligationKind::CustomInvariant => "prove item-specific safety precondition",
        }
    }

    /// Required [`rule_bits`] bit for discharging this obligation via [`ProofKernel`].
    #[inline]
    pub const fn required_rule_mask(self) -> u32 {
        match self {
            UnsafeObligationKind::PtrInBounds => rule_bits::UNSAFE_PTR_BOUNDS,
            UnsafeObligationKind::PtrAligned => rule_bits::UNSAFE_PTR_ALIGN,
            UnsafeObligationKind::PtrNonNull => rule_bits::UNSAFE_PTR_NON_NULL,
            UnsafeObligationKind::NoMutableAlias => rule_bits::UNSAFE_NO_ALIAS,
            UnsafeObligationKind::ValidBitPattern => rule_bits::UNSAFE_BIT_PATTERN,
            UnsafeObligationKind::CustomInvariant => rule_bits::UNSAFE_CUSTOM_INV,
        }
    }
}

/// Gradual verification state of an [`UnsafeObligation`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnsafeProofStatus {
    /// Obligation has not yet been discharged or audited.
    Unproven,
    /// Discharged by [`ProofKernel::check_witness`] with sealed certificate `cert_digest`.
    Proved { cert_digest: CertDigest },
    /// Explicitly marked as an audited trusted axiom (never silent).
    TrustedAxiom { reason_digest: AxiomReasonDigest },
}

impl UnsafeProofStatus {
    #[inline]
    pub const fn is_unproven(self) -> bool {
        matches!(self, UnsafeProofStatus::Unproven)
    }

    #[inline]
    pub const fn is_proved(self) -> bool {
        matches!(self, UnsafeProofStatus::Proved { .. })
    }

    #[inline]
    pub const fn is_trusted_axiom(self) -> bool {
        matches!(self, UnsafeProofStatus::TrustedAxiom { .. })
    }
}

/// One item-relative `unsafe` proof obligation (Rule 71).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnsafeObligation {
    pub item_id: ItemId,
    /// Item-relative byte offset (Rule 71 `item-relative-positions`).
    pub span_offset: u32,
    pub kind: UnsafeObligationKind,
    pub precondition: PredId,
    pub status: UnsafeProofStatus,
}

impl UnsafeObligation {
    /// Creates a fresh [`UnsafeProofStatus::Unproven`] obligation.
    #[inline]
    pub const fn new(
        item_id: ItemId,
        span_offset: u32,
        kind: UnsafeObligationKind,
        precondition: PredId,
    ) -> UnsafeObligation {
        UnsafeObligation {
            item_id,
            span_offset,
            kind,
            precondition,
            status: UnsafeProofStatus::Unproven,
        }
    }

    /// Computes a deterministic BLAKE3 digest over `(item_id, span_offset, kind, precondition)`.
    pub fn obligation_digest(&self, ir: &VerifyIr<'_>) -> Result<ObligationDigest, VerifyError> {
        let mut w = TaggedHasher::new(DOMAIN_UNSAFE_OBLIGATION);
        w.write_u32(self.item_id.0);
        w.write_u32(self.span_offset);
        w.write_u8(self.kind.wire_tag());
        w.write_pred(ir, self.precondition)?;
        Ok(ObligationDigest(w.finish()))
    }

    /// Discharges this obligation by proving `self.precondition` in `blaze-verify`'s solver and
    /// verifying the resulting [`ProofWitness::UnsafeDischargeWitness`] through [`ProofKernel`].
    ///
    /// Transitions `self.status` to [`UnsafeProofStatus::Proved`] ONLY after [`ProofKernel`]
    /// seals the [`ProofCert`] (Rule 74).
    pub fn prove_and_discharge<'id>(
        &mut self,
        ir: &VerifyIr<'id>,
        proof_key: ProofKey,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnsafeDischargeOutcome<'id>, UnsafeProveError> {
        self.status = UnsafeProofStatus::Unproven;
        // Hashing walks the predicate under the same arena cap as the solver.
        // Exhaustion here is an open goal, before the kernel sees any witness.
        let ob_digest = match self.obligation_digest(ir) {
            Ok(digest) => digest,
            Err(error @ VerifyError::StepBudgetExhausted { used, .. }) => {
                let reason = UnknownReason::IrError(error);
                let hint = synthesize_proof_hint(
                    ir, self.precondition, reason, ProveBudget::from_limits(ir.limits(), 0),
                    u64::from(used), 0, alloc,
                );
                return Ok(UnsafeDischargeOutcome::Unknown { reason, hint, steps_used: used });
            }
            Err(error) => return Err(UnsafeProveError::IrError(error)),
        };
        self.prove_goal(ir, proof_key, ob_digest, alloc)
    }

    fn prove_goal<'id>(
        &mut self,
        ir: &VerifyIr<'id>,
        proof_key: ProofKey,
        ob_digest: ObligationDigest,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnsafeDischargeOutcome<'id>, UnsafeProveError> {
        let verdict = prove_pred(ir, self.precondition, alloc);
        match verdict {
            Verdict::Proved(backing_proof) => {
                let required_mask = self.kind.required_rule_mask();
                let obligation = ProofObligation {
                    proof_key,
                    kind: ObligationKind::UnsafeDischarge {
                        obligation_digest: ob_digest,
                        required_rule_mask: required_mask,
                        required_backing_digest: backing_proof.digest(),
                    },
                };
                let witness = ProofWitness::UnsafeDischargeWitness(UnsafeDischargeWitnessData {
                    proof_key,
                    obligation_digest: ob_digest,
                    discharged_rule_mask: required_mask,
                    backing_proof,
                });
                let cert = ProofKernel::check_witness(&obligation, &witness)
                    .map_err(UnsafeProveError::KernelRejected)?;
                self.status = UnsafeProofStatus::Proved { cert_digest: cert.cert_digest() };
                Ok(UnsafeDischargeOutcome::Discharged { cert, backing_proof })
            }
            Verdict::Counterexample { model, steps_used, .. } => {
                Ok(UnsafeDischargeOutcome::Counterexample { model, steps_used })
            }
            Verdict::Unknown { reason, hint, steps_used, .. } => {
                Ok(UnsafeDischargeOutcome::Unknown { reason, hint, steps_used })
            }
        }
    }

    /// Discharges this obligation with an out-of-band [`ProofWitness`] verified by
    /// [`ProofKernel::check_witness`], transitioning `self.status` to `Proved` on acceptance.
    pub fn discharge_with_witness(
        &mut self,
        ir: &VerifyIr<'_>,
        obligation: &ProofObligation,
        witness: &ProofWitness,
    ) -> Result<ProofCert, UnsafeProveError> {
        self.status = UnsafeProofStatus::Unproven;
        let cert = ProofKernel::check_witness(obligation, witness)
            .map_err(UnsafeProveError::KernelRejected)?;
        // A witness and its own obligation can agree while describing a different goal.
        let backing = ProofDigest::predicate(ir, self.precondition)
            .map_err(UnsafeProveError::IrError)?;
        match witness {
            ProofWitness::BoundsWitness(data) if self.kind == UnsafeObligationKind::PtrInBounds => {
                if data.solver_proof.map(|proof| proof.digest()) != Some(backing) {
                    return Err(UnsafeProveError::KernelRejected(KernelReject::DigestMismatch {
                        component: DigestComponent::BoundsSolver,
                    }));
                }
            }
            ProofWitness::UnsafeDischargeWitness(_) => {
                let digest = self.obligation_digest(ir).map_err(UnsafeProveError::IrError)?;
                if !cert.matches_unsafe_goal(digest, self.kind.required_rule_mask(), backing) {
                    return Err(UnsafeProveError::KernelRejected(KernelReject::DigestMismatch {
                        component: DigestComponent::UnsafeObligation,
                    }));
                }
            }
            ProofWitness::BoundsWitness(_)
            | ProofWitness::InductiveInvariantWitness(_)
            | ProofWitness::RefinementWitness(_)
            | ProofWitness::SmtUnsatCoreWitness(_) => {
                return Err(UnsafeProveError::KernelRejected(KernelReject::WitnessKindMismatch {
                    expected_tag: witness_tags::UNSAFE_DISCHARGE,
                    got_tag: witness.tag(),
                }));
            }
        }
        self.status = UnsafeProofStatus::Proved { cert_digest: cert.cert_digest() };
        Ok(cert)
    }

    /// Explicitly marks this obligation as an audited [`UnsafeProofStatus::TrustedAxiom`].
    /// Refuses empty justification strings loudly (Rule 3).
    pub fn mark_trusted_axiom(
        &mut self,
        reason: &str,
    ) -> Result<AxiomReasonDigest, UnsafeProveError> {
        if reason.trim().is_empty() {
            self.status = UnsafeProofStatus::Unproven;
            return Err(UnsafeProveError::EmptyAxiomReason);
        }
        let digest = AxiomReasonDigest::from_reason(reason);
        self.status = UnsafeProofStatus::TrustedAxiom { reason_digest: digest };
        Ok(digest)
    }
}

/// Typed error returned by `unsafe_prove` operations (Rules 3, 19).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnsafeProveError {
    AllocFailure,
    EmptyAxiomReason,
    InvalidDomainRange { min: i128, max: i128 },
    IrError(VerifyError),
    KernelRejected(KernelReject),
    ProofDbError(ProofDbError),
}

/// Zero-sized evidence for the access returned by `target.proven(proof)` under
/// `target.assumptions()`. All `ExprId` and `PredId` handles must belong to `target.ir()`.
#[derive(Debug)]
pub struct BoundsDischarge<'id> {
    _brand: Brand<'id>,
}

/// Evidence for every obligation in the nonempty slice returned by `target.proven(proof)`.
/// All `ExprId` and `PredId` handles must belong to `target.ir()`. Callers lowering
/// an `unsafe(bounds)` block must supply every bounds access in that block.
#[derive(Debug)]
pub struct BoundsScopeDischarge<'id> {
    _brand: Brand<'id>,
}

/// The exact input of one verification call. Each callback gets a fresh brand
/// independent of the arena lifetime, even for repeated calls on the same IR.
///
/// This example illustrates how the compiler rejects a proof with a mismatched
/// brand. `blaze-verify` sets `doctest = false`, so the example is not run.
///
/// ```compile_fail
/// use blaze_verify::{BoundsObligation, BoundsDischarge, BoundsTarget};
/// fn substitute<'a, 'b, 'arena>(
///     target: BoundsTarget<'a, 'arena, BoundsObligation>, other: BoundsDischarge<'b>,
/// ) {
///     let _ = target.proven(other);
/// }
/// ```
pub struct BoundsTarget<'id, 'arena, T: ?Sized> {
    _brand: Brand<'id>,
    ir: &'id VerifyIr<'arena>,
    requires: PredId,
    accesses: &'id T,
}

impl<'id, 'arena, T: ?Sized> BoundsTarget<'id, 'arena, T> {
    pub fn ir(&self) -> &'id VerifyIr<'arena> {
        self.ir
    }

    pub fn assumptions(&self) -> PredId {
        self.requires
    }
}

impl<'id> BoundsTarget<'id, '_, BoundsObligation> {
    pub fn proven(self, _proof: BoundsDischarge<'id>) -> &'id BoundsObligation {
        self.accesses
    }
}

impl<'id> BoundsTarget<'id, '_, [BoundsObligation]> {
    pub fn proven(self, _proof: BoundsScopeDischarge<'id>) -> &'id [BoundsObligation] {
        self.accesses
    }
}

/// Access indices are zero-based. A counterexample owns its model until released.
/// `steps_used` includes every preceding access in the scope.
#[must_use]
#[derive(Debug)]
pub enum BoundsFailure<'arena> {
    EmptyScope,
    InvalidRequires(VerifyError),
    InvalidAccess { index: usize, error: VerifyError },
    Counterexample { index: usize, model: Model<'arena>, steps_used: u32 },
    Unknown { index: usize, reason: UnknownReason, hint: ProofHint, steps_used: u32 },
}

impl<'arena> BoundsFailure<'arena> {
    pub fn free(self, alloc: &BrandedAlloc<'arena, Alloc<'_>>) {
        match self {
            Self::EmptyScope | Self::InvalidRequires(_) | Self::InvalidAccess { .. }
            | Self::Unknown { .. } => {}
            Self::Counterexample { model, .. } => model.free(alloc),
        }
    }
}

impl<'arena> DropWith<&BrandedAlloc<'arena, Alloc<'_>>> for BoundsFailure<'arena> {
    fn drop_with(self, alloc: &BrandedAlloc<'arena, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Prove `requires ==> (0 <= idx && idx < len)` for one access. Use
/// [`VerifyIr::pred_true`] to rely solely on variable domains.
/// All `ExprId` and `PredId` handles must belong to `ir`.
pub fn verify_bounds_hazard<'arena, R>(
    ir: &mut VerifyIr<'arena>,
    obligation: BoundsObligation,
    requires: PredId,
    alloc: &BrandedAlloc<'arena, Alloc<'_>>,
    on_proved: impl for<'id> FnOnce(
        BoundsTarget<'id, 'arena, BoundsObligation>, BoundsDischarge<'id>,
    ) -> R,
) -> Result<R, BoundsFailure<'arena>> {
    check_bounds(ir, core::slice::from_ref(&obligation), requires, alloc)?;
    let target = BoundsTarget { _brand: Brand::PHANTOM, ir, requires, accesses: &obligation };
    Ok(on_proved(target, BoundsDischarge { _brand: Brand::PHANTOM }))
}

/// Prove every obligation in `accesses` under facts valid at every access.
/// Across all accesses, theory classification, context pruning, and solving share
/// one cumulative `StepBudget` capped by `ir.limits().max_steps`, as in `prove_pred`
/// and `discharge_vcs`. Proof digest hashing uses `VerifyIr`'s own per-digest bound.
/// All `ExprId` and `PredId` handles must belong to `ir`. Callers lowering an
/// `unsafe(bounds)` block must include every bounds access in that block.
/// Only a complete successful walk invokes the callback. Other hazards remain open.
pub fn verify_bounds_scope<'arena, R>(
    ir: &mut VerifyIr<'arena>,
    accesses: &[BoundsObligation],
    requires: PredId,
    alloc: &BrandedAlloc<'arena, Alloc<'_>>,
    on_proved: impl for<'id> FnOnce(
        BoundsTarget<'id, 'arena, [BoundsObligation]>, BoundsScopeDischarge<'id>,
    ) -> R,
) -> Result<R, BoundsFailure<'arena>> {
    check_bounds(ir, accesses, requires, alloc)?;
    let target = BoundsTarget { _brand: Brand::PHANTOM, ir, requires, accesses };
    Ok(on_proved(target, BoundsScopeDischarge { _brand: Brand::PHANTOM }))
}

fn check_bounds<'arena>(
    ir: &mut VerifyIr<'arena>,
    accesses: &[BoundsObligation],
    requires: PredId,
    alloc: &BrandedAlloc<'arena, Alloc<'_>>,
) -> Result<(), BoundsFailure<'arena>> {
    if accesses.is_empty() {
        return Err(BoundsFailure::EmptyScope);
    }
    ir.pred(requires).map_err(BoundsFailure::InvalidRequires)?;
    if let Err(error) = ir.check_vc_cap(accesses.len()) {
        // The first excess index fits in usize because the slice is longer.
        return Err(BoundsFailure::Unknown {
            index: usize::try_from(ir.limits().max_vcs).unwrap_or(usize::MAX),
            reason: UnknownReason::IrError(error),
            hint: ProofHint::opaque_operation(
                "bounds scope exceeds the verification condition limit",
                "Split the source block into smaller blocks and verify every access in each.",
            ),
            steps_used: 0,
        });
    }
    // Check the entire input before generated nodes can occupy a later access's stale slot.
    for (index, access) in accesses.iter().enumerate() {
        let invalid = |error| BoundsFailure::InvalidAccess { index, error };
        ir.expr(access.idx).map_err(invalid)?;
        ir.expr(access.len).map_err(invalid)?;
    }
    let limit = ir.limits().max_steps;
    let budget = ProveBudget::from_limits(ir.limits(), 0);
    let mut steps = StepBudget::new(limit);
    for (index, access) in accesses.iter().enumerate() {
        let used = steps.used();
        if used == limit {
            return Err(BoundsFailure::Unknown {
                index,
                reason: UnknownReason::StepBudgetExhausted { used, limit },
                hint: ProofHint::fuel_exhausted(
                    u64::from(used), budget.step_fuel, 0, budget.conflict_fuel, "bounds scope",
                ),
                steps_used: used,
            });
        }
        let goal = access.predicate(ir, alloc)
            .and_then(|bounds| ir.implies(requires, bounds, alloc))
            .map_err(|error| {
                let reason = match error {
                    VerifyError::InvalidVar { .. }
                    | VerifyError::InvalidFunc { .. }
                    | VerifyError::InvalidExpr { .. }
                    | VerifyError::InvalidPred { .. }
                    | VerifyError::InvalidStmt { .. } => {
                        return BoundsFailure::InvalidAccess { index, error };
                    }
                    VerifyError::AllocFailure => UnknownReason::AllocFailure,
                    VerifyError::DepthExceeded { depth, limit } => {
                        UnknownReason::DepthExceeded { depth, limit }
                    }
                    VerifyError::StepBudgetExhausted { used, limit } => {
                        UnknownReason::StepBudgetExhausted { used, limit }
                    }
                    VerifyError::TooManyVars { .. }
                    | VerifyError::TooManyNodes { .. }
                    | VerifyError::TooManyVcs { .. }
                    | VerifyError::MissingDecreases { .. }
                    | VerifyError::MutualRecursionUnsupported { .. }
                    | VerifyError::InvalidSpecDef { .. }
                    | VerifyError::SubstitutionArity { .. }
                    | VerifyError::NonVariableLength { .. }
                    | VerifyError::TooManyArguments { .. }
                    | VerifyError::FuncArityMismatch { .. }
                    | VerifyError::NameTooLong { .. } => UnknownReason::IrError(error),
                };
                let hint = synthesize_proof_hint(
                    ir, requires, reason, budget, u64::from(used), 0, alloc,
                );
                BoundsFailure::Unknown { index, reason, hint, steps_used: used }
            })?;
        match prove_pred_with_step_budget(ir, goal, budget, &mut steps, alloc) {
            Verdict::Proved(_) => {}
            Verdict::Counterexample { model, steps_used, .. } => {
                return Err(BoundsFailure::Counterexample { index, model, steps_used });
            }
            Verdict::Unknown { reason, hint, steps_used, .. } => {
                return Err(BoundsFailure::Unknown { index, reason, hint, steps_used });
            }
        }
    }
    Ok(())
}

/// Outcome of [`UnsafeObligation::prove_and_discharge`], storing zero allocators.
pub enum UnsafeDischargeOutcome<'id> {
    Discharged {
        cert: ProofCert,
        backing_proof: VerifiedProof,
    },
    Counterexample {
        model: Model<'id>,
        steps_used: u32,
    },
    Unknown {
        reason: UnknownReason,
        hint: ProofHint,
        steps_used: u32,
    },
}

impl<'id> UnsafeDischargeOutcome<'id> {
    #[inline]
    pub fn cert(&self) -> Option<ProofCert> {
        match self {
            UnsafeDischargeOutcome::Discharged { cert, .. } => Some(*cert),
            UnsafeDischargeOutcome::Counterexample { .. }
            | UnsafeDischargeOutcome::Unknown { .. } => None,
        }
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        match self {
            UnsafeDischargeOutcome::Discharged { .. } | UnsafeDischargeOutcome::Unknown { .. } => {}
            UnsafeDischargeOutcome::Counterexample { model, .. } => model.free(alloc),
        }
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for UnsafeDischargeOutcome<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Writes an actionable diagnostic message into `out` if `ob.status` is
/// [`UnsafeProofStatus::Unproven`] without storing an allocator.
///
/// Format:
/// `"unproven unsafe obligation: <item_name> (+<span_offset>): <kind> (<guidance>) — discharge with ProofWitness"`
///
/// Returns `Ok(true)` if a diagnostic was written, or `Ok(false)` if the obligation is already
/// `Proved` or `TrustedAxiom`.
pub fn write_unproven_diagnostic(
    ob: &UnsafeObligation,
    item_name: &str,
    out: &mut CompactVec<u8>,
) -> Result<bool, UnsafeProveError> using alloc: Alloc<'_> {
    if !ob.status.is_unproven() {
        return Ok(false);
    }
    let mut offset_buf = [0u8; 12];
    let offset_len = format_u32_decimal(ob.span_offset, &mut offset_buf);
    let offset_slice = offset_buf.get(0..offset_len).ok_or(UnsafeProveError::AllocFailure)?;

    push_bytes(out, b"unproven unsafe obligation: ")?;
    push_bytes(out, item_name.as_bytes())?;
    push_bytes(out, b" (+")?;
    push_bytes(out, offset_slice)?;
    push_bytes(out, b"): ")?;
    push_bytes(out, ob.kind.tag().as_bytes())?;
    push_bytes(out, b" (")?;
    push_bytes(out, ob.kind.guidance().as_bytes())?;
    push_bytes(out, b") \xe2\x80\x94 discharge with ProofWitness")?;
    Ok(true)
}

fn push_bytes(
    out: &mut CompactVec<u8>,
    bytes: &[u8],
) -> Result<(), UnsafeProveError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(bytes).map_err(|_| UnsafeProveError::AllocFailure)
}

// ============================================================================
// Functional `refines` Checker (Imperative / SIMD / unsafe vs Pure Reference Spec)
// ============================================================================

/// Specification asserting that `impl_body` (writing `impl_output_var`) refines the pure
/// functional reference expression `spec_output` for every input satisfying
/// `precondition && domain_min <= domain_var <= domain_max`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RefinementSpec {
    pub spec_item: ItemId,
    pub spec_digest: SpecDigest,
    pub impl_item: ItemId,
    pub impl_digest: BodyDigest,
    pub proof_key: ProofKey,
    pub precondition: PredId,
    pub domain_var: VarId,
    pub domain_min: i128,
    pub domain_max: i128,
    pub spec_output: ExprId,
    pub impl_output_var: VarId,
    pub impl_body: StmtId,
}

/// Concrete counterexample witness emitted when an implementation diverges from its reference spec.
pub struct RefinementCounterexample<'id> {
    pub failing_vc: Option<VcObligation>,
    pub model: Model<'id>,
    pub steps_used: u32,
}

impl<'id> RefinementCounterexample<'id> {
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.model.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for RefinementCounterexample<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Result of [`check_refinement`], storing zero allocators.
pub enum RefinementOutcome<'id> {
    /// Proved mathematically across the entire bounded domain and sealed by [`ProofKernel`].
    Refined {
        cert: ProofCert,
        proof: VerifiedProof,
    },
    /// Concrete self-verified input assignment where the implementation violates the spec or a
    /// safety obligation.
    Mismatch {
        counterexample: RefinementCounterexample<'id>,
    },
    /// Solver could not soundly decide refinement (Rule 3: never silently accepted).
    Unknown {
        failing_vc: Option<VcObligation>,
        reason: UnknownReason,
        hint: ProofHint,
        steps_used: u32,
    },
}

impl<'id> RefinementOutcome<'id> {
    #[inline]
    pub fn cert(&self) -> Option<ProofCert> {
        match self {
            RefinementOutcome::Refined { cert, .. } => Some(*cert),
            RefinementOutcome::Mismatch { .. } | RefinementOutcome::Unknown { .. } => None,
        }
    }

    #[inline]
    pub fn is_refined(&self) -> bool {
        matches!(self, RefinementOutcome::Refined { .. })
    }

    #[inline]
    pub fn is_mismatch(&self) -> bool {
        matches!(self, RefinementOutcome::Mismatch { .. })
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        match self {
            RefinementOutcome::Refined { .. } | RefinementOutcome::Unknown { .. } => {}
            RefinementOutcome::Mismatch { counterexample } => counterexample.free(alloc),
        }
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for RefinementOutcome<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Verifies that an imperative / SIMD / `unsafe` implementation refines its pure functional
/// specification across `[domain_min, domain_max]` under `precondition`.
///
/// Reuses `blaze-verify`'s existing WP/Hoare VC generator + difference-logic/interval/congruence
/// solver (`verify_contract`) and seals accepted proofs through [`ProofKernel::check_witness`].
pub fn check_refinement<'id>(
    ir: &mut VerifyIr<'id>,
    spec: &RefinementSpec,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<RefinementOutcome<'id>, UnsafeProveError> {
    let sort = ir.var_info(spec.domain_var).map_err(UnsafeProveError::IrError)?.sort;
    if spec.domain_min > spec.domain_max
        || !sort.contains(spec.domain_min)
        || !sort.contains(spec.domain_max)
    {
        return Err(UnsafeProveError::InvalidDomainRange {
            min: spec.domain_min,
            max: spec.domain_max,
        });
    }

    ir.pred(spec.precondition).map_err(UnsafeProveError::IrError)?;
    ir.expr(spec.spec_output).map_err(UnsafeProveError::IrError)?;
    let body_digest = BodyDigest::from_ir_stmt(ir, spec.impl_body, alloc)
        .map_err(UnsafeProveError::IrError)?;
    if body_digest != spec.impl_digest {
        return Err(UnsafeProveError::KernelRejected(KernelReject::DigestMismatch {
            component: DigestComponent::RefinementImpl,
        }));
    }
    let dom_var_e = ir.var(spec.domain_var, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_min_e = ir.const_int(spec.domain_min, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_max_e = ir.const_int(spec.domain_max, alloc).map_err(UnsafeProveError::IrError)?;
    let ge_min = ir.le(dom_min_e, dom_var_e, alloc).map_err(UnsafeProveError::IrError)?;
    let le_max = ir.le(dom_var_e, dom_max_e, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_guard = ir.and(ge_min, le_max, alloc).map_err(UnsafeProveError::IrError)?;
    let full_req = ir.and(spec.precondition, dom_guard, alloc).map_err(UnsafeProveError::IrError)?;

    let impl_out_e = ir.var(spec.impl_output_var, alloc).map_err(UnsafeProveError::IrError)?;
    // Evaluate the reference on entry. Otherwise WP rewrites both sides when
    // the implementation overwrites an input used by the reference.
    let expected = ir.fresh_var(IntSort::Int, alloc).map_err(UnsafeProveError::IrError)?;
    let snapshot = ir.assign(expected, spec.spec_output, alloc).map_err(UnsafeProveError::IrError)?;
    let body = ir.seq(&[snapshot, spec.impl_body], alloc).map_err(UnsafeProveError::IrError)?;
    let expected_e = ir.var(expected, alloc).map_err(UnsafeProveError::IrError)?;
    let ensures = ir.eq(impl_out_e, expected_e, alloc).map_err(UnsafeProveError::IrError)?;

    let contract = ir
        .make_contract("refinement_check", full_req, ensures, body, alloc)
        .map_err(UnsafeProveError::IrError)?;

    let verdict = verify_contract(ir, &contract, alloc).map_err(UnsafeProveError::IrError)?;
    match verdict {
        Verdict::Proved(proof) => {
            let span_points = domain_point_count(spec.domain_min, spec.domain_max);
            let obligation = ProofObligation {
                proof_key: spec.proof_key,
                kind: ObligationKind::Refinement {
                    spec_digest: spec.spec_digest,
                    impl_digest: spec.impl_digest,
                    domain_min: spec.domain_min,
                    domain_max: spec.domain_max,
                    required_equivalence_digest: proof.digest(),
                },
            };
            let witness = ProofWitness::RefinementWitness(RefinementWitnessData {
                proof_key: spec.proof_key,
                spec_digest: spec.spec_digest,
                impl_digest: spec.impl_digest,
                verified_min: spec.domain_min,
                verified_max: spec.domain_max,
                checked_points: span_points,
                equivalence_proof: proof,
            });
            let cert = ProofKernel::check_witness(&obligation, &witness)
                .map_err(UnsafeProveError::KernelRejected)?;
            Ok(RefinementOutcome::Refined { cert, proof })
        }
        Verdict::Counterexample { failing_vc, model, steps_used } => {
            Ok(RefinementOutcome::Mismatch {
                counterexample: RefinementCounterexample { failing_vc, model, steps_used },
            })
        }
        Verdict::Unknown { failing_vc, reason, hint, steps_used } => {
            Ok(RefinementOutcome::Unknown { failing_vc, reason, hint, steps_used })
        }
    }
}

// ============================================================================
// Safe-Entry `ValidEntryArgs` Synthesis & Modular `ProofDb` Discharge
// ============================================================================

/// Soundness classification of a function parameter for automatic `ValidEntryArgs` safe-entry
/// precondition synthesis.
///
/// Safe Rust references, slices, `NonNull<T>`, `&UnsafeCell<T>`, and ZSTs carry compiler-
/// guaranteed validity invariants at function entry. Raw pointers (`*const T` / `*mut T`) carry
/// **zero** synthetic entry validity invariants and must be proved from `requires(...)`,
/// control-flow guards, or `#[blaze::proof(...)]`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EntryParamKind {
    /// `&T`: non-null, aligned, live, valid bit pattern (shared; no exclusive-mut guarantee).
    SharedRef { align: u32, is_zst: bool },
    /// `&mut T`: non-null, aligned, live, valid bit pattern, AND no mutable alias.
    MutRef { align: u32, is_zst: bool },
    /// `&[T]`: non-null, aligned, live, valid bit pattern, and non-negative slice length.
    SharedSlice { elem_align: u32 },
    /// `&mut [T]`: non-null, aligned, live, valid bit pattern, non-negative length, AND no mutable alias.
    MutSlice { elem_align: u32 },
    /// `core::ptr::NonNull<T>`: strictly non-null ONLY (not automatically live/aligned/in-bounds).
    NonNullPtr { align: u32 },
    /// `&UnsafeCell<T>`: non-null, aligned, live (interior mutability — NOT automatically no_mut_alias).
    UnsafeCellRef { align: u32 },
    /// `*const T` / `*mut T`: zero synthetic entry validity invariants.
    RawPtr { is_mut: bool },
    /// Zero-sized type (`()`): trivially non-null, aligned, live, and valid bit pattern.
    Zst,
    /// Ordinary scalar / value parameter (bounds come from its `IntSort`).
    Scalar,
}

/// Symbolic witness variables in a [`VerifyIr`] representing one parameter's pointer/slice
/// validity properties (`1` = holds, `0` = unknown/false) for `ValidEntryArgs` synthesis.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EntryParamFacts {
    pub kind: EntryParamKind,
    pub non_null: Option<VarId>,
    pub aligned: Option<VarId>,
    pub live: Option<VarId>,
    pub valid_bits: Option<VarId>,
    pub no_mut_alias: Option<VarId>,
    pub slice_len: Option<VarId>,
}

/// An element range and its full bounds goal. A live allocation may be empty.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DerefAccess {
    base: EntryParamFacts,
    offset: ExprId,
    width: ExprId,
    predicate: PredId,
}

impl DerefAccess {
    fn build<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        offset: ExprId,
        width: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        let Some(live) = base.live else { return Ok(None) };
        let len = match base.kind {
            EntryParamKind::SharedRef { .. }
            | EntryParamKind::MutRef { .. }
            | EntryParamKind::UnsafeCellRef { .. }
            | EntryParamKind::Zst => ir.const_int(1, alloc)?,
            EntryParamKind::SharedSlice { .. }
            | EntryParamKind::MutSlice { .. }
            | EntryParamKind::RawPtr { .. }
            | EntryParamKind::NonNullPtr { .. } => {
                let Some(len) = base.slice_len else { return Ok(None) };
                ir.var(len, alloc)?
            }
            EntryParamKind::Scalar => return Ok(None),
        };
        let live = ir.var(live, alloc)?;
        let one = ir.const_int(1, alloc)?;
        let zero = ir.const_int(0, alloc)?;
        let is_live = ir.eq(live, one, alloc)?;
        let offset_ok = ir.le(zero, offset, alloc)?;
        let width_ok = ir.le(zero, width, alloc)?;
        let end = ir.add(offset, width, alloc)?;
        let end_ok = ir.le(end, len, alloc)?;
        let start_ok = ir.and(is_live, offset_ok, alloc)?;
        let extent_ok = ir.and(width_ok, end_ok, alloc)?;
        let predicate = ir.and(start_ok, extent_ok, alloc)?;
        Ok(Some(Self { base, offset, width, predicate }))
    }

    /// Returns no goal when either liveness or allocation length is unavailable.
    pub fn new<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        offset: ExprId,
        width: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        Self::build(ir, base, offset, width, alloc)
    }

    pub fn single_element<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        offset: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        let width = ir.const_int(1, alloc)?;
        Self::build(ir, base, offset, width, alloc)
    }

    pub fn zero_offset_element<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        let offset = ir.const_int(0, alloc)?;
        Self::single_element(ir, base, offset, alloc)
    }

    pub fn extent<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        extent: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        let offset = ir.const_int(0, alloc)?;
        Self::build(ir, base, offset, extent, alloc)
    }

    /// Pointer arithmetic may reach the end only when no element is accessed.
    pub fn one_past_end<'id>(
        ir: &mut VerifyIr<'id>,
        base: EntryParamFacts,
        offset: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<Option<Self>, VerifyError> {
        let width = ir.const_int(0, alloc)?;
        Self::build(ir, base, offset, width, alloc)
    }

    pub const fn base(&self) -> EntryParamFacts {
        self.base
    }

    pub const fn offset(&self) -> ExprId {
        self.offset
    }

    pub const fn width(&self) -> ExprId {
        self.width
    }

    pub const fn predicate(&self) -> PredId {
        self.predicate
    }

    pub const fn into_obligation(&self, item_id: ItemId, span_offset: u32) -> UnsafeObligation {
        UnsafeObligation::new(item_id, span_offset, UnsafeObligationKind::PtrInBounds, self.predicate)
    }
}

fn conjoin_var_eq_one<'id>(
    ir: &mut VerifyIr<'id>,
    acc: PredId,
    var: Option<VarId>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    let Some(v) = var else { return Ok(acc) };
    let lhs = ir.var(v, alloc)?;
    let one = ir.const_int(1, alloc)?;
    let eq = ir.eq(lhs, one, alloc)?;
    ir.and(acc, eq, alloc)
}

fn conjoin_var_nonneg<'id>(
    ir: &mut VerifyIr<'id>,
    acc: PredId,
    var: Option<VarId>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    let Some(v) = var else { return Ok(acc) };
    let zero = ir.const_int(0, alloc)?;
    let rhs = ir.var(v, alloc)?;
    let le = ir.le(zero, rhs, alloc)?;
    ir.and(acc, le, alloc)
}

/// Synthesizes automatic `ValidEntryArgs` entry assumptions in `ir` for every safe parameter in
/// `params`, strictly respecting Rust's type-level soundness guarantees:
/// - `&T`: `non_null == 1 ∧ aligned == 1 ∧ live == 1 ∧ valid_bits == 1`
/// - `&mut T`: `&T` invariants ∧ `no_mut_alias == 1`
/// - `&[T]`: `&T` invariants ∧ `0 <= slice_len`
/// - `&mut [T]`: `&[T]` invariants ∧ `no_mut_alias == 1`
/// - `NonNull<T>`: `non_null == 1` ONLY
/// - `&UnsafeCell<T>`: `non_null == 1 ∧ aligned == 1 ∧ live == 1` (never `no_mut_alias`)
/// - `Zst`: `non_null == 1 ∧ aligned == 1 ∧ live == 1 ∧ valid_bits == 1`
/// - `RawPtr` / `Scalar`: adds zero synthetic assumptions.
pub fn synthesize_valid_entry_assumptions<'id>(
    ir: &mut VerifyIr<'id>,
    params: &[EntryParamFacts],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    let mut acc = ir.pred_true(alloc)?;
    for p in params {
        match p.kind {
            EntryParamKind::SharedRef { .. } | EntryParamKind::Zst => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.aligned, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.live, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.valid_bits, alloc)?;
            }
            EntryParamKind::MutRef { .. } => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.aligned, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.live, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.valid_bits, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.no_mut_alias, alloc)?;
            }
            EntryParamKind::SharedSlice { .. } => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.aligned, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.live, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.valid_bits, alloc)?;
                acc = conjoin_var_nonneg(ir, acc, p.slice_len, alloc)?;
            }
            EntryParamKind::MutSlice { .. } => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.aligned, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.live, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.valid_bits, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.no_mut_alias, alloc)?;
                acc = conjoin_var_nonneg(ir, acc, p.slice_len, alloc)?;
            }
            EntryParamKind::NonNullPtr { .. } => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
            }
            EntryParamKind::UnsafeCellRef { .. } => {
                acc = conjoin_var_eq_one(ir, acc, p.non_null, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.aligned, alloc)?;
                acc = conjoin_var_eq_one(ir, acc, p.live, alloc)?;
            }
            EntryParamKind::RawPtr { .. } | EntryParamKind::Scalar => {}
        }
    }
    Ok(acc)
}

/// Outcome of discharging an [`UnsafeObligation`] through a modular [`ProofDb`] cache.
pub enum UnsafeCachedDischarge<'id> {
    /// Reused a previously sealed [`ProofCert`] from [`ProofDb`] (callee bodies excluded from key).
    CacheHit { cert: ProofCert },
    /// Freshly proved by `blaze-verify`, sealed by [`ProofKernel::check_witness`], and cached.
    ProvedAndCached { cert: ProofCert, backing_proof: VerifiedProof },
    /// Refuted with a concrete counterexample model.
    Counterexample { model: Model<'id>, steps_used: u32 },
    /// Solver could not soundly decide the obligation (Rule 3: never silently accepted).
    Unknown { reason: UnknownReason, hint: ProofHint, steps_used: u32 },
}

impl<'id> UnsafeCachedDischarge<'id> {
    #[inline]
    pub fn cert(&self) -> Option<ProofCert> {
        match self {
            UnsafeCachedDischarge::CacheHit { cert }
            | UnsafeCachedDischarge::ProvedAndCached { cert, .. } => Some(*cert),
            UnsafeCachedDischarge::Counterexample { .. }
            | UnsafeCachedDischarge::Unknown { .. } => None,
        }
    }

    #[inline]
    pub fn is_cache_hit(&self) -> bool {
        matches!(self, UnsafeCachedDischarge::CacheHit { .. })
    }

    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        match self {
            UnsafeCachedDischarge::CacheHit { .. }
            | UnsafeCachedDischarge::ProvedAndCached { .. }
            | UnsafeCachedDischarge::Unknown { .. } => {}
            UnsafeCachedDischarge::Counterexample { model, .. } => model.free(alloc),
        }
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for UnsafeCachedDischarge<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Discharges `ob` using the modular content-addressed [`ProofDb`] keyed by `proof_key`
/// (`(item_body_digest, inline_spec_digest, ordered_callee_spec_digests)` — strictly excluding
/// callee bodies, Rule 21).
///
/// On cache hit with the exact obligation, predicate and rule mask, marks `ob.status` as
/// [`UnsafeProofStatus::Proved`] immediately without re-running the solver. On cache miss,
/// proves the predicate and inserts the sealed [`ProofCert`] into `db`.
/// A different proved goal under an occupied key returns
/// [`ProofDbError::ConflictingCertForKey`] and leaves the obligation unproven.
pub fn prove_or_reuse_unsafe_obligation<'id>(
    ob: &mut UnsafeObligation,
    ir: &VerifyIr<'id>,
    proof_key: ProofKey,
    db: &mut ProofDb<'id>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<UnsafeCachedDischarge<'id>, UnsafeProveError> {
    let required_mask = ob.kind.required_rule_mask();
    ob.status = UnsafeProofStatus::Unproven;
    let digest = match ob.obligation_digest(ir) {
        Ok(digest) => digest,
        Err(error @ VerifyError::StepBudgetExhausted { used, .. }) => {
            let reason = UnknownReason::IrError(error);
            let hint = synthesize_proof_hint(
                ir, ob.precondition, reason, ProveBudget::from_limits(ir.limits(), 0),
                u64::from(used), 0, alloc,
            );
            return Ok(UnsafeCachedDischarge::Unknown { reason, hint, steps_used: used });
        }
        Err(error) => return Err(UnsafeProveError::IrError(error)),
    };
    if let Some(cert) = db.get(proof_key) {
        let backing = ProofDigest::predicate(ir, ob.precondition)
            .map_err(UnsafeProveError::IrError)?;
        if cert.matches_unsafe_goal(digest, required_mask, backing) {
            ob.status = UnsafeProofStatus::Proved { cert_digest: cert.cert_digest() };
            return Ok(UnsafeCachedDischarge::CacheHit { cert });
        }
    }

    match ob.prove_goal(ir, proof_key, digest, alloc)? {
        UnsafeDischargeOutcome::Discharged { cert, backing_proof } => {
            if let Err(error) = db.insert(cert, alloc) {
                ob.status = UnsafeProofStatus::Unproven;
                return Err(UnsafeProveError::ProofDbError(error));
            }
            Ok(UnsafeCachedDischarge::ProvedAndCached { cert, backing_proof })
        }
        UnsafeDischargeOutcome::Counterexample { model, steps_used } => {
            Ok(UnsafeCachedDischarge::Counterexample { model, steps_used })
        }
        UnsafeDischargeOutcome::Unknown { reason, hint, steps_used } => {
            Ok(UnsafeCachedDischarge::Unknown { reason, hint, steps_used })
        }
    }
}
