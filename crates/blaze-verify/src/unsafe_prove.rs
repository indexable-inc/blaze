//! Gradual `unsafe` proof obligation escalation and functional `refines` checker (Rules 3, 18,
//! 21, 30, 71, 73, 74).
//!
//! - [`UnsafeObligationKind`] & [`UnsafeObligation`]: item-relative (`span_offset`, Rule 71)
//!   obligations for every `unsafe` precondition (`PtrInBounds`, `PtrAligned`, `PtrNonNull`,
//!   `NoMutableAlias`, `ValidBitPattern`, `CustomInvariant`), graduating from
//!   [`UnsafeProofStatus::Unproven`] to [`UnsafeProofStatus::Proved`] via [`ProofKernel`] or
//!   explicitly audited [`UnsafeProofStatus::TrustedAxiom`].
//! - [`write_unproven_diagnostic`]: zero-`core::fmt`, zero-stored-allocator actionable diagnostic
//!   builder emitting `"unproven unsafe obligation: ... — discharge with ProofWitness"`.
//! - [`RefinementSpec`] & [`check_refinement`]: proves that an imperative / SIMD / `unsafe`
//!   kernel matches a pure functional reference specification across bounded algebraic/interval
//!   preconditions using `blaze-verify`'s existing unbounded inductive solver and [`ProofKernel`],
//!   emitting a sealed [`ProofCert`] on success and a self-verified concrete counterexample on
//!   mismatch.

#![blaze::sans_io]

use blaze_own::{Alloc, BrandedAlloc, DropWith, UnmanagedVec};

use crate::ir::{
    ExprId, Model, PredId, StmtId, VarId, VerifyError, VerifyIr, format_u32_decimal,
};
use crate::proof_db::{
    BodyDigest, CertDigest, ItemId, KernelReject, ObligationDigest, ObligationKind, ProofCert,
    ProofKernel, ProofKey, ProofObligation, ProofWitness, RefinementWitnessData, SpecDigest,
    TaggedHasher, UnsafeDischargeWitnessData, rule_bits,
};
use crate::solver::{
    UnknownReason, Verdict, VerifiedProof, prove_pred, verify_contract,
};
use crate::vc::VcObligation;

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
            UnsafeObligationKind::PtrInBounds => "prove 0 <= offset < len for dereferenced pointer",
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
        let ob_digest = self.obligation_digest(ir).map_err(UnsafeProveError::IrError)?;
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
            Verdict::Unknown { reason, steps_used, .. } => {
                Ok(UnsafeDischargeOutcome::Unknown { reason, steps_used })
            }
        }
    }

    /// Discharges this obligation with an out-of-band [`ProofWitness`] verified by
    /// [`ProofKernel::check_witness`], transitioning `self.status` to `Proved` on acceptance.
    pub fn discharge_with_witness(
        &mut self,
        obligation: &ProofObligation,
        witness: &ProofWitness,
    ) -> Result<ProofCert, UnsafeProveError> {
        let cert = ProofKernel::check_witness(obligation, witness)
            .map_err(UnsafeProveError::KernelRejected)?;
        self.status = UnsafeProofStatus::Proved { cert_digest: cert.cert_digest() };
        Ok(cert)
    }

    /// Explicitly marks this obligation as an audited [`UnsafeProofStatus::TrustedAxiom`].
    /// Refuses empty justification strings loudly (Rule 3).
    pub fn mark_trusted_axiom(
        &mut self,
        reason: &str,
    ) -> Result<AxiomReasonDigest, UnsafeProveError> {
        if reason.is_empty() {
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
/// [`UnsafeProofStatus::Unproven`], using zero `core::fmt` and zero stored allocators.
///
/// Format:
/// `"unproven unsafe obligation: <item_name> (+<span_offset>): <kind> (<guidance>) — discharge with ProofWitness"`
///
/// Returns `Ok(true)` if a diagnostic was written, or `Ok(false)` if the obligation is already
/// `Proved` or `TrustedAxiom`.
pub fn write_unproven_diagnostic<'id>(
    ob: &UnsafeObligation,
    item_name: &str,
    out: &mut UnmanagedVec<'id, u8>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<bool, UnsafeProveError> {
    if !ob.status.is_unproven() {
        return Ok(false);
    }
    let mut offset_buf = [0u8; 12];
    let offset_len = format_u32_decimal(ob.span_offset, &mut offset_buf);
    let offset_slice = offset_buf.get(0..offset_len).ok_or(UnsafeProveError::AllocFailure)?;

    push_bytes(out, b"unproven unsafe obligation: ", alloc)?;
    push_bytes(out, item_name.as_bytes(), alloc)?;
    push_bytes(out, b" (+", alloc)?;
    push_bytes(out, offset_slice, alloc)?;
    push_bytes(out, b"): ", alloc)?;
    push_bytes(out, ob.kind.tag().as_bytes(), alloc)?;
    push_bytes(out, b" (", alloc)?;
    push_bytes(out, ob.kind.guidance().as_bytes(), alloc)?;
    push_bytes(out, b") \xe2\x80\x94 discharge with ProofWitness", alloc)?;
    Ok(true)
}

fn push_bytes<'id>(
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<(), UnsafeProveError> {
    out.try_extend_from_slice(alloc, bytes).map_err(|_| UnsafeProveError::AllocFailure)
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
    if spec.domain_min > spec.domain_max {
        return Err(UnsafeProveError::InvalidDomainRange {
            min: spec.domain_min,
            max: spec.domain_max,
        });
    }

    let dom_var_e = ir.var(spec.domain_var, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_min_e = ir.const_int(spec.domain_min, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_max_e = ir.const_int(spec.domain_max, alloc).map_err(UnsafeProveError::IrError)?;
    let ge_min = ir.le(dom_min_e, dom_var_e, alloc).map_err(UnsafeProveError::IrError)?;
    let le_max = ir.le(dom_var_e, dom_max_e, alloc).map_err(UnsafeProveError::IrError)?;
    let dom_guard = ir.and(ge_min, le_max, alloc).map_err(UnsafeProveError::IrError)?;
    let full_req = ir.and(spec.precondition, dom_guard, alloc).map_err(UnsafeProveError::IrError)?;

    let impl_out_e = ir.var(spec.impl_output_var, alloc).map_err(UnsafeProveError::IrError)?;
    let ensures = ir.eq(impl_out_e, spec.spec_output, alloc).map_err(UnsafeProveError::IrError)?;

    let contract = ir
        .make_contract("refinement_check", full_req, ensures, spec.impl_body, alloc)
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
        Verdict::Unknown { failing_vc, reason, steps_used } => {
            Ok(RefinementOutcome::Unknown { failing_vc, reason, steps_used })
        }
    }
}

fn domain_point_count(min: i128, max: i128) -> u64 {
    let diff = max.abs_diff(min);
    let points = diff.saturating_add(1);
    match u64::try_from(points) {
        Ok(v) => v,
        Err(_) => u64::MAX,
    }
}
