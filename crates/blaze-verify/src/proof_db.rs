//! Out-of-band content-addressed proof database and tiny Zero-TCB proof kernel (Rules 3, 18,
//! 21, 25, 26, 73, 74).
//!
//! - [`ProofKey`]: deterministic BLAKE3 digest over `(item_body_digest, inline_spec_digest,
//!   ordered_callee_contract_digests, ordered_unfolded_spec_digests)`. Proof calls depend on
//!   the contract alone. Unfolding a definition additionally depends on its body.
//! - [`ProofWitness`]: out-of-band checkable proof artifact (`BoundsWitness`,
//!   `InductiveInvariantWitness`, `RefinementWitness`, `UnsafeDischargeWitness`,
//!   `SmtUnsatCoreWitness`).
//! - [`ProofKernel::check_witness`]: tiny Zero-TCB, zero-allocation, zero-recursion checker
//!   returning a sealed [`ProofCert`] (Rule 74) or loud [`KernelReject`] (Rule 3).
//! - [`ProofDb`]: bounded, zero-stored-allocator (`CompactVec` + `BrandedAlloc` + `DropWith`)
//!   content-addressed proof store with canonical sorted lookup and integrity-checked binary
//!   serialization/deserialization.

#![blaze::sans_io]

use core::marker::PhantomData;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, LinearGuard};

use crate::ir::{ExprId, PredId, StepBudget, Stmt, StmtId, VarId, VerifyError, VerifyIr, hash_sort};
use crate::smtlib2::SmtLogic;
use crate::solver::{ProofDigest, VerifiedProof};

const DOMAIN_PROOF_KEY: &str = "blaze-verify v2 proof-key";
const DOMAIN_PROOF_CONTRACT: &str = "blaze-verify v2 proof-contract";
const DOMAIN_SPEC_DEF: &str = "blaze-verify v1 spec-definition";
const DOMAIN_BODY_DIGEST: &str = "blaze-verify v1 item-body";
const DOMAIN_SPEC_DIGEST: &str = "blaze-verify v1 item-spec";
const DOMAIN_OBLIGATION_DIGEST: &str = "blaze-verify v1 obligation";
const DOMAIN_QUERY_DIGEST: &str = "blaze-verify v1 smt-query";
const DOMAIN_SMT_COMMITMENT: &str = "blaze-verify v1 smt-unsat-core-commit";
const DOMAIN_PROOF_CERT: &str = "blaze-verify v1 proof-cert";
const DOMAIN_PROOF_DB_CHECKSUM: &str = "blaze-verify v1 proof-db-checksum";

const PROOF_DB_MAGIC: [u8; 8] = *b"BLZPRF01";
const PROOF_DB_HEADER_LEN: usize = 12;
const PROOF_DB_ENTRY_LEN: usize = 69;
const PROOF_DB_CHECKSUM_LEN: usize = 32;

const TAG_U8: u8 = 0x01;
const TAG_U32: u8 = 0x02;
const TAG_U64: u8 = 0x03;
const TAG_I128: u8 = 0x04;
const TAG_BYTES: u8 = 0x05;
const TAG_DIGEST: u8 = 0x06;
const TAG_CALLEE_CONTRACTS: u8 = 0x07;
const TAG_UNFOLDED_SPECS: u8 = 0x08;

/// Witness kind wire tags for [`ProofCert`] and [`ProofDb`] serialization.
pub mod witness_tags {
    pub const BOUNDS: u8 = 1;
    pub const INDUCTIVE_INVARIANT: u8 = 2;
    pub const REFINEMENT: u8 = 3;
    pub const UNSAFE_DISCHARGE: u8 = 4;
    pub const SMT_UNSAT_CORE: u8 = 5;
    pub const CONTRACT: u8 = 6;
}

/// Bitmask constants recording which proof kernel rules were verified for a [`ProofCert`].
pub mod rule_bits {
    pub const BOUNDS_LOWER: u32 = 1 << 0;
    pub const BOUNDS_UPPER: u32 = 1 << 1;
    pub const BOUNDS_SOLVER: u32 = 1 << 2;
    pub const INDUCTIVE_BASE: u32 = 1 << 3;
    pub const INDUCTIVE_STEP: u32 = 1 << 4;
    pub const INDUCTIVE_EXIT: u32 = 1 << 5;
    pub const REFINEMENT_DOMAIN: u32 = 1 << 6;
    pub const REFINEMENT_EQUIV: u32 = 1 << 7;
    pub const UNSAFE_PTR_BOUNDS: u32 = 1 << 8;
    pub const UNSAFE_PTR_ALIGN: u32 = 1 << 9;
    pub const UNSAFE_PTR_NON_NULL: u32 = 1 << 10;
    pub const UNSAFE_NO_ALIAS: u32 = 1 << 11;
    pub const UNSAFE_BIT_PATTERN: u32 = 1 << 12;
    pub const UNSAFE_CUSTOM_INV: u32 = 1 << 13;
    pub(super) const UNSAFE_RULES: u32 = UNSAFE_PTR_BOUNDS | UNSAFE_PTR_ALIGN
        | UNSAFE_PTR_NON_NULL | UNSAFE_NO_ALIAS | UNSAFE_BIT_PATTERN | UNSAFE_CUSTOM_INV;
    pub const SMT_UNSAT_CORE: u32 = 1 << 14;
    pub const CONTRACT: u32 = 1 << 15;
}

/// Dense typed identifier for a verified code item across `proof_db`, `unsafe_prove`, and `codedb`
/// (Rules 30, 73).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ItemId(pub u32);

/// Content-addressed BLAKE3 digest of an item's implementation body.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BodyDigest(pub [u8; 32]);

impl BodyDigest {
    /// Computes a domain-separated [`BodyDigest`] over raw body bytes.
    pub fn from_bytes(bytes: &[u8]) -> BodyDigest {
        let mut w = TaggedHasher::new(DOMAIN_BODY_DIGEST);
        w.write_bytes(bytes);
        BodyDigest(w.finish())
    }

    /// Computes a deterministic [`BodyDigest`] from a structured [`VerifyIr`] statement body
    /// iteratively (zero recursion, bounded by `VerifyLimits::max_steps`).
    pub fn from_ir_stmt<'id>(
        ir: &VerifyIr<'id>,
        root: StmtId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<BodyDigest, VerifyError> {
        let limits = ir.limits();
        let mut w = TaggedHasher::new(DOMAIN_BODY_DIGEST);
        let mut work = LinearGuard::new(CompactVec::new(), move |v: CompactVec<StmtId>| {
            v.drop_with(*alloc.alloc());
        });
        with alloc = *alloc.alloc() { work.try_push(root) }
            .map_err(|_| VerifyError::AllocFailure)?;

        let mut steps = StepBudget::new(limits.max_steps);
        while let Some(stmt_id) = work.pop() {
            steps.step()?;
            match ir.stmt(stmt_id)? {
                Stmt::Nop => {
                    w.write_u8(1);
                }
                Stmt::Seq { start, len } => {
                    w.write_u8(2);
                    w.write_u32(len);
                    let children = ir.seq_items(start, len);
                    if u32::try_from(children.len()) != Ok(len) {
                        return Err(VerifyError::InvalidStmt { stmt: stmt_id, count: ir.stmt_count() });
                    }
                    for &child in children.iter().rev() {
                        with alloc = *alloc.alloc() { work.try_push(child) }
                            .map_err(|_| VerifyError::AllocFailure)?;
                    }
                }
                Stmt::Assign { var, expr } => {
                    w.write_u8(3);
                    w.write_var(ir, var)?;
                    w.write_expr(ir, expr)?;
                }
                Stmt::If { cond, then_branch, else_branch } => {
                    w.write_u8(4);
                    w.write_pred(ir, cond)?;
                    with alloc = *alloc.alloc() { work.try_push(else_branch) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                    with alloc = *alloc.alloc() { work.try_push(then_branch) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }
                Stmt::While { invariant, cond, body } => {
                    w.write_u8(5);
                    w.write_pred(ir, invariant)?;
                    w.write_pred(ir, cond)?;
                    with alloc = *alloc.alloc() { work.try_push(body) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }
                Stmt::IndexCheck { idx, len, label } => {
                    w.write_u8(6);
                    w.write_expr(ir, idx)?;
                    w.write_expr(ir, len)?;
                    w.write_u32(label);
                }
                Stmt::DisjointCheck { i, j, label } => {
                    w.write_u8(7);
                    w.write_expr(ir, i)?;
                    w.write_expr(ir, j)?;
                    w.write_u32(label);
                }
                Stmt::NonOverflowCheck { expr, min, max, label } => {
                    w.write_u8(8);
                    w.write_expr(ir, expr)?;
                    w.write_i128(min);
                    w.write_i128(max);
                    w.write_u32(label);
                }
                Stmt::Assert { pred, label } => {
                    w.write_u8(9);
                    w.write_pred(ir, pred)?;
                    w.write_u32(label);
                }
                Stmt::Assume { pred } => {
                    w.write_u8(10);
                    w.write_pred(ir, pred)?;
                }
                Stmt::Call {
                    callee, args_start, args_len, requires, ensures, is_recursive, measure, label,
                } => {
                    w.write_u8(11);
                    let args = ir.app_args(args_start, args_len);
                    if args.len() != usize::from(args_len)
                        || args.len() != usize::from(ir.func_info(callee)?.arity.0)
                    {
                        return Err(VerifyError::InvalidSpecDef { func: callee });
                    }
                    w.write_bytes(ir.func_name(callee).as_bytes());
                    w.write_u32(u32::from(args_len));
                    for &arg in args {
                        w.write_expr(ir, arg)?;
                    }
                    w.write_pred(ir, requires)?;
                    w.write_pred(ir, ensures)?;
                    w.write_u8(u8::from(is_recursive));
                    w.write_measure(ir, measure)?;
                    w.write_u32(label);
                }
            }
        }
        Ok(BodyDigest(w.finish()))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed BLAKE3 digest of an item's contract or an unfolded definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SpecDigest(pub [u8; 32]);

impl SpecDigest {
    /// Computes a domain-separated [`SpecDigest`] over raw specification bytes.
    pub fn from_bytes(bytes: &[u8]) -> SpecDigest {
        let mut w = TaggedHasher::new(DOMAIN_SPEC_DIGEST);
        w.write_bytes(bytes);
        SpecDigest(w.finish())
    }

    /// Computes a deterministic [`SpecDigest`] over a `VerifyIr` `(requires, ensures)` pair.
    pub fn from_ir_contract(
        ir: &VerifyIr<'_>,
        requires: PredId,
        ensures: PredId,
    ) -> Result<SpecDigest, VerifyError> {
        Self::from_proof_contract(ir, &[], requires, ensures, None)
    }

    /// Bind each argument position to its formal and domain, including unused formals.
    /// The implementation body remains private to the callee.
    pub fn from_proof_contract(
        ir: &VerifyIr<'_>,
        params: &[VarId],
        requires: PredId,
        ensures: PredId,
        decreases: Option<ExprId>,
    ) -> Result<Self, VerifyError> {
        let mut w = TaggedHasher::new(DOMAIN_PROOF_CONTRACT);
        w.write_u32(u32::try_from(params.len())
            .map_err(|_| VerifyError::TooManyArguments { count: params.len() })?);
        for &param in params {
            w.write_var(ir, param)?;
        }
        w.write_pred(ir, requires)?;
        w.write_pred(ir, ensures)?;
        w.write_measure(ir, decreases)?;
        Ok(Self(w.finish()))
    }

    /// Hash a definition with its own parameter slice, excluding the slice's storage offset.
    pub fn from_spec_def(
        ir: &VerifyIr<'_>,
        def: crate::spec::SpecDef,
        params: &[VarId],
    ) -> Result<Self, VerifyError> {
        let symbol = ir.func_info(def.symbol)?;
        if params.len() != usize::from(def.params_len) || params.len() != usize::from(symbol.arity.0) {
            return Err(VerifyError::InvalidSpecDef { func: def.symbol });
        }
        let mut w = TaggedHasher::new(DOMAIN_SPEC_DEF);
        w.write_bytes(ir.func_name(def.symbol).as_bytes());
        w.write_u8(symbol.arity.0);
        for &param in params {
            w.write_var(ir, param)?;
        }
        hash_sort(def.result_sort, &mut w.inner);
        w.write_expr(ir, def.body)?;
        w.write_measure(ir, def.decreases)?;
        Ok(Self(w.finish()))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed BLAKE3 digest uniquely identifying one safety or unsafe obligation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObligationDigest(pub [u8; 32]);

impl ObligationDigest {
    pub fn from_bytes(bytes: &[u8]) -> ObligationDigest {
        let mut w = TaggedHasher::new(DOMAIN_OBLIGATION_DIGEST);
        w.write_bytes(bytes);
        ObligationDigest(w.finish())
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed BLAKE3 digest of a deterministic SMT-LIB2 query payload.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueryDigest(pub [u8; 32]);

impl QueryDigest {
    pub fn from_smtlib2(query_bytes: &[u8]) -> QueryDigest {
        let mut w = TaggedHasher::new(DOMAIN_QUERY_DIGEST);
        w.write_bytes(query_bytes);
        QueryDigest(w.finish())
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed BLAKE3 digest sealing a verified [`ProofCert`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CertDigest(pub [u8; 32]);

impl CertDigest {
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed key for an out-of-band proof record (Rules 21, 25, 65).
///
/// Proof implementations are private to each callee. Unfolded definitions are part of the proof.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ProofKey(pub [u8; 32]);

impl ProofKey {
    /// Each ordered dependency list starts with a distinct tag. Fixed-width digest records
    /// have their own tag, so moving a digest across the boundary always changes the key.
    pub fn derive(
        item_body_digest: BodyDigest,
        inline_spec_digest: SpecDigest,
        ordered_callee_contract_digests: &[SpecDigest],
        ordered_unfolded_spec_digests: &[SpecDigest],
    ) -> ProofKey {
        Self::derive_from_callees(
            item_body_digest,
            inline_spec_digest,
            ordered_callee_contract_digests.iter(),
            ordered_unfolded_spec_digests,
        )
    }

    /// Hash sorted dependency records directly, without copying their digests into a second buffer.
    pub(super) fn derive_from_callees<'a>(
        item_body_digest: BodyDigest,
        inline_spec_digest: SpecDigest,
        ordered_callee_contract_digests: impl Iterator<Item = &'a SpecDigest>,
        ordered_unfolded_spec_digests: &[SpecDigest],
    ) -> ProofKey {
        let mut w = TaggedHasher::new(DOMAIN_PROOF_KEY);
        w.write_digest(&item_body_digest.0);
        w.write_digest(&inline_spec_digest.0);
        w.feed_slice(&[TAG_CALLEE_CONTRACTS]);
        for spec in ordered_callee_contract_digests {
            w.write_digest(&spec.0);
        }
        w.feed_slice(&[TAG_UNFOLDED_SPECS]);
        for spec in ordered_unfolded_spec_digests {
            w.write_digest(&spec.0);
        }
        ProofKey(w.finish())
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Specification of a proof obligation checked by [`ProofKernel::check_witness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProofObligation {
    pub proof_key: ProofKey,
    pub kind: ObligationKind,
}

/// Typed obligation class defining the exact mathematical check the Zero-TCB kernel performs.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ObligationKind {
    /// Proves `0 <= idx < len` for all `idx ∈ [index_min, index_max]` and `len >= len_min`.
    Bounds {
        index_min: i128,
        index_max: i128,
        len_min: i128,
        required_solver_digest: Option<ProofDigest>,
    },
    /// Proves an unbounded inductive loop invariant (`base`, `step`, `exit`) backed by solver proofs.
    InductiveInvariant {
        base_vc_digest: ProofDigest,
        step_vc_digest: ProofDigest,
        exit_vc_digest: ProofDigest,
        invariant_digest: SpecDigest,
    },
    /// Proves an imperative / SIMD / `unsafe` implementation refines a pure reference spec on
    /// `[domain_min, domain_max]`.
    Refinement {
        spec_digest: SpecDigest,
        impl_digest: BodyDigest,
        domain_min: i128,
        domain_max: i128,
        /// Digest expected from solving this refinement's verification conditions.
        required_equivalence_digest: ProofDigest,
    },
    /// Discharges an `unsafe` proof obligation identified by `obligation_digest` and required rules.
    UnsafeDischarge {
        obligation_digest: ObligationDigest,
        required_rule_mask: u32,
        required_backing_digest: ProofDigest,
    },
    /// Certifies an external SMT-LIB2 UNSAT core for `query_digest` in `logic`.
    SmtUnsatCore {
        query_digest: QueryDigest,
        logic: SmtLogic,
        min_core_clauses: u32,
    },
}

impl ObligationKind {
    #[inline]
    pub const fn witness_tag(self) -> u8 {
        match self {
            ObligationKind::Bounds { .. } => witness_tags::BOUNDS,
            ObligationKind::InductiveInvariant { .. } => witness_tags::INDUCTIVE_INVARIANT,
            ObligationKind::Refinement { .. } => witness_tags::REFINEMENT,
            ObligationKind::UnsafeDischarge { .. } => witness_tags::UNSAFE_DISCHARGE,
            ObligationKind::SmtUnsatCore { .. } => witness_tags::SMT_UNSAT_CORE,
        }
    }
}

/// Witness payload for [`ProofWitness::BoundsWitness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BoundsWitnessData {
    pub proof_key: ProofKey,
    pub proven_lower: i128,
    pub proven_upper: i128,
    pub proven_len_min: i128,
    pub solver_proof: Option<VerifiedProof>,
}

/// Witness payload for [`ProofWitness::InductiveInvariantWitness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct InductiveInvariantWitnessData {
    pub proof_key: ProofKey,
    pub base_proof: VerifiedProof,
    pub step_proof: VerifiedProof,
    pub exit_proof: VerifiedProof,
    pub invariant_digest: SpecDigest,
}

/// Witness payload for [`ProofWitness::RefinementWitness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RefinementWitnessData {
    pub proof_key: ProofKey,
    pub spec_digest: SpecDigest,
    pub impl_digest: BodyDigest,
    pub verified_min: i128,
    pub verified_max: i128,
    /// Number of covered integer points, saturated at `u64::MAX` for symbolic proofs.
    pub checked_points: u64,
    pub equivalence_proof: VerifiedProof,
}

/// Witness payload for [`ProofWitness::UnsafeDischargeWitness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnsafeDischargeWitnessData {
    pub proof_key: ProofKey,
    pub obligation_digest: ObligationDigest,
    pub discharged_rule_mask: u32,
    pub backing_proof: VerifiedProof,
}

/// Witness payload for [`ProofWitness::SmtUnsatCoreWitness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SmtUnsatCoreWitnessData {
    pub proof_key: ProofKey,
    pub query_digest: QueryDigest,
    pub logic: SmtLogic,
    pub core_clause_count: u32,
    pub unsat_core_digest: [u8; 32],
    pub contradiction_commitment: [u8; 32],
}

/// Out-of-band checkable proof artifact verified by [`ProofKernel::check_witness`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProofWitness {
    BoundsWitness(BoundsWitnessData),
    InductiveInvariantWitness(InductiveInvariantWitnessData),
    RefinementWitness(RefinementWitnessData),
    UnsafeDischargeWitness(UnsafeDischargeWitnessData),
    SmtUnsatCoreWitness(SmtUnsatCoreWitnessData),
}

impl ProofWitness {
    #[inline]
    pub const fn proof_key(&self) -> ProofKey {
        match self {
            ProofWitness::BoundsWitness(d) => d.proof_key,
            ProofWitness::InductiveInvariantWitness(d) => d.proof_key,
            ProofWitness::RefinementWitness(d) => d.proof_key,
            ProofWitness::UnsafeDischargeWitness(d) => d.proof_key,
            ProofWitness::SmtUnsatCoreWitness(d) => d.proof_key,
        }
    }

    #[inline]
    pub const fn tag(&self) -> u8 {
        match self {
            ProofWitness::BoundsWitness(_) => witness_tags::BOUNDS,
            ProofWitness::InductiveInvariantWitness(_) => witness_tags::INDUCTIVE_INVARIANT,
            ProofWitness::RefinementWitness(_) => witness_tags::REFINEMENT,
            ProofWitness::UnsafeDischargeWitness(_) => witness_tags::UNSAFE_DISCHARGE,
            ProofWitness::SmtUnsatCoreWitness(_) => witness_tags::SMT_UNSAT_CORE,
        }
    }
}

/// Names which digest failed equality inside [`KernelReject::DigestMismatch`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DigestComponent {
    BoundsSolver,
    InductiveBase,
    InductiveStep,
    InductiveExit,
    InductiveInvariant,
    RefinementSpec,
    RefinementImpl,
    RefinementEquivalence,
    UnsafeObligation,
    UnsafeBacking,
    SmtQuery,
    SmtCommitment,
    Contract,
}

/// Loud, typed refusal returned by [`ProofKernel::check_witness`] (Rules 3, 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KernelReject {
    ProofKeyMismatch {
        expected: ProofKey,
        got: ProofKey,
    },
    WitnessKindMismatch {
        expected_tag: u8,
        got_tag: u8,
    },
    EmptyBoundsRange {
        min: i128,
        max: i128,
    },
    LowerBoundNegative {
        proven_lower: i128,
    },
    LowerBoundTooNarrow {
        proven_lower: i128,
        required_min: i128,
    },
    UpperBoundTooNarrow {
        proven_upper: i128,
        required_max: i128,
    },
    UpperBoundNotBelowLen {
        proven_upper: i128,
        proven_len_min: i128,
    },
    LenBoundExceedsGuarantee {
        proven_len_min: i128,
        guaranteed_len_min: i128,
    },
    MissingSolverProof,
    EmptyProofObject {
        component: DigestComponent,
    },
    DigestMismatch {
        component: DigestComponent,
    },
    InvalidRuleMask {
        required: u32,
        provided: u32,
    },
    DomainNotCovered {
        required_min: i128,
        required_max: i128,
        covered_min: i128,
        covered_max: i128,
    },
    InsufficientRefinementPoints {
        checked: u64,
    },
    SmtLogicMismatch {
        expected: SmtLogic,
        got: SmtLogic,
    },
    InsufficientUnsatCore {
        provided: u32,
        required_min: u32,
    },
    ZeroUnsatCoreDigest,
}

/// Only the kernel can supply evidence. Decoded records retain their wire data
/// for comparison but cannot discharge obligations until replayed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProofCert {
    replayed: bool,
    cert_digest: CertDigest,
    proof_key: ProofKey,
    checked_rules_mask: u32,
    witness_kind_tag: u8,
}

impl ProofCert {
    pub(crate) fn matches_unsafe_goal(
        &self,
        obligation: ObligationDigest,
        rules: u32,
        backing: ProofDigest,
    ) -> bool {
        *self == Self::seal_unsafe(self.proof_key, obligation, rules, backing)
    }

    fn seal_unsafe(
        key: ProofKey,
        obligation: ObligationDigest,
        rules: u32,
        backing: ProofDigest,
    ) -> Self {
        let mut w = TaggedHasher::new(DOMAIN_PROOF_CERT);
        w.write_digest(&obligation.0);
        w.write_u32(rules);
        w.write_digest(backing.as_bytes());
        Self::seal(key, rules, witness_tags::UNSAFE_DISCHARGE, w.finish())
    }

    #[inline]
    pub const fn cert_digest(&self) -> CertDigest {
        self.cert_digest
    }

    #[inline]
    pub const fn proof_key(&self) -> ProofKey {
        self.proof_key
    }

    #[inline]
    pub const fn checked_rules_mask(&self) -> u32 {
        self.checked_rules_mask
    }

    #[inline]
    pub const fn witness_kind_tag(&self) -> u8 {
        self.witness_kind_tag
    }

    fn seal(
        proof_key: ProofKey,
        checked_rules_mask: u32,
        witness_kind_tag: u8,
        witness_commitment: [u8; 32],
    ) -> ProofCert {
        let mut w = TaggedHasher::new(DOMAIN_PROOF_CERT);
        w.write_digest(&proof_key.0);
        w.write_u32(checked_rules_mask);
        w.write_u8(witness_kind_tag);
        w.write_digest(&witness_commitment);
        ProofCert {
            replayed: true,
            cert_digest: CertDigest(w.finish()),
            proof_key,
            checked_rules_mask,
            witness_kind_tag,
        }
    }
}

/// Computes the deterministic cryptographic commitment binding an SMT UNSAT core to its query.
pub fn compute_smt_unsat_commitment(
    query_digest: QueryDigest,
    logic: SmtLogic,
    core_clause_count: u32,
    unsat_core_digest: [u8; 32],
) -> [u8; 32] {
    let mut w = TaggedHasher::new(DOMAIN_SMT_COMMITMENT);
    w.write_digest(&query_digest.0);
    let logic_tag: u8 = match logic {
        SmtLogic::QfLia => 1,
        SmtLogic::QfBv64 => 2,
    };
    w.write_u8(logic_tag);
    w.write_u32(core_clause_count);
    w.write_digest(&unsat_core_digest);
    w.finish()
}

/// Self-hosted Zero-TCB proof checker.
///
/// Performs zero allocations, zero IO, and zero recursion. Every witness mismatch, incomplete
/// obligation, or ungrounded bound is rejected loudly with [`KernelReject`] (Rule 3).
pub struct ProofKernel;

impl ProofKernel {
    /// The compiler supplies the typed item identity and ordered call edges.
    /// The solver supplies the checked signature and exact unfolding dependencies.
    pub fn check_contract(
        body: BodyDigest,
        callees: &[SpecDigest],
        result: &crate::solver::SpecVerdict<'_>,
    ) -> Result<ProofCert, KernelReject> {
        let (signature, proof) = result.checked_contract().ok_or(KernelReject::MissingSolverProof)?;
        let proof_key = ProofKey::derive(
            body, signature, callees, result.unfolded_spec_digests.as_slice(),
        );
        if proof.vc_count() == 0 {
            return Err(KernelReject::EmptyProofObject { component: DigestComponent::Contract });
        }
        Ok(ProofCert::seal(
            proof_key,
            rule_bits::CONTRACT,
            witness_tags::CONTRACT,
            *proof.digest().as_bytes(),
        ))
    }

    /// Checks `witness` against `obligation`, returning a sealed [`ProofCert`] on acceptance.
    pub fn check_witness(
        obligation: &ProofObligation,
        witness: &ProofWitness,
    ) -> Result<ProofCert, KernelReject> {
        let got_key = witness.proof_key();
        if got_key != obligation.proof_key {
            return Err(KernelReject::ProofKeyMismatch {
                expected: obligation.proof_key,
                got: got_key,
            });
        }

        let expected_tag = obligation.kind.witness_tag();
        let got_tag = witness.tag();
        let mismatch = KernelReject::WitnessKindMismatch { expected_tag, got_tag };
        match obligation.kind {
            ObligationKind::Bounds { index_min, index_max, len_min, required_solver_digest } => {
                let ProofWitness::BoundsWitness(data) = witness else {
                    return Err(mismatch);
                };
                check_bounds_witness(
                    obligation.proof_key,
                    index_min,
                    index_max,
                    len_min,
                    required_solver_digest,
                    data,
                )
            }
            ObligationKind::InductiveInvariant {
                base_vc_digest,
                step_vc_digest,
                exit_vc_digest,
                invariant_digest,
            } => {
                let ProofWitness::InductiveInvariantWitness(data) = witness else {
                    return Err(mismatch);
                };
                check_inductive_witness(
                    obligation.proof_key,
                    base_vc_digest,
                    step_vc_digest,
                    exit_vc_digest,
                    invariant_digest,
                    data,
                )
            }
            ObligationKind::Refinement {
                spec_digest, impl_digest, domain_min, domain_max, required_equivalence_digest,
            } => {
                let ProofWitness::RefinementWitness(data) = witness else {
                    return Err(mismatch);
                };
                check_refinement_witness(
                    obligation.proof_key,
                    spec_digest,
                    impl_digest,
                    domain_min,
                    domain_max,
                    required_equivalence_digest,
                    data,
                )
            }
            ObligationKind::UnsafeDischarge {
                obligation_digest,
                required_rule_mask,
                required_backing_digest,
            } => {
                let ProofWitness::UnsafeDischargeWitness(data) = witness else {
                    return Err(mismatch);
                };
                check_unsafe_discharge_witness(
                    obligation.proof_key,
                    obligation_digest,
                    required_rule_mask,
                    required_backing_digest,
                    data,
                )
            }
            ObligationKind::SmtUnsatCore { query_digest, logic, min_core_clauses } => {
                let ProofWitness::SmtUnsatCoreWitness(data) = witness else {
                    return Err(mismatch);
                };
                check_smt_unsat_core_witness(
                    obligation.proof_key,
                    query_digest,
                    logic,
                    min_core_clauses,
                    data,
                )
            }
        }
    }
}

fn check_bounds_witness(
    proof_key: ProofKey,
    index_min: i128,
    index_max: i128,
    len_min: i128,
    required_solver_digest: Option<ProofDigest>,
    data: &BoundsWitnessData,
) -> Result<ProofCert, KernelReject> {
    if index_min > index_max {
        return Err(KernelReject::EmptyBoundsRange { min: index_min, max: index_max });
    }
    if data.proven_lower < 0 {
        return Err(KernelReject::LowerBoundNegative { proven_lower: data.proven_lower });
    }
    if data.proven_lower > index_min {
        return Err(KernelReject::LowerBoundTooNarrow {
            proven_lower: data.proven_lower,
            required_min: index_min,
        });
    }
    if data.proven_upper < index_max {
        return Err(KernelReject::UpperBoundTooNarrow {
            proven_upper: data.proven_upper,
            required_max: index_max,
        });
    }
    if data.proven_upper >= data.proven_len_min {
        return Err(KernelReject::UpperBoundNotBelowLen {
            proven_upper: data.proven_upper,
            proven_len_min: data.proven_len_min,
        });
    }
    if data.proven_len_min > len_min {
        return Err(KernelReject::LenBoundExceedsGuarantee {
            proven_len_min: data.proven_len_min,
            guaranteed_len_min: len_min,
        });
    }

    let mut rules = rule_bits::BOUNDS_LOWER | rule_bits::BOUNDS_UPPER;
    let mut w = TaggedHasher::new(DOMAIN_PROOF_CERT);
    w.write_i128(data.proven_lower);
    w.write_i128(data.proven_upper);
    w.write_i128(data.proven_len_min);

    match (required_solver_digest, data.solver_proof) {
        (Some(expected_digest), Some(proof)) => {
            if proof.vc_count() == 0 {
                return Err(KernelReject::EmptyProofObject {
                    component: DigestComponent::BoundsSolver,
                });
            }
            if proof.digest() != expected_digest {
                return Err(KernelReject::DigestMismatch {
                    component: DigestComponent::BoundsSolver,
                });
            }
            rules |= rule_bits::BOUNDS_SOLVER;
            w.write_digest(proof.digest().as_bytes());
        }
        (Some(_), None) => return Err(KernelReject::MissingSolverProof),
        (None, Some(proof)) => {
            if proof.vc_count() == 0 {
                return Err(KernelReject::EmptyProofObject {
                    component: DigestComponent::BoundsSolver,
                });
            }
            rules |= rule_bits::BOUNDS_SOLVER;
            w.write_digest(proof.digest().as_bytes());
        }
        (None, None) => {}
    }

    Ok(ProofCert::seal(proof_key, rules, witness_tags::BOUNDS, w.finish()))
}

fn check_inductive_witness(
    proof_key: ProofKey,
    base_vc_digest: ProofDigest,
    step_vc_digest: ProofDigest,
    exit_vc_digest: ProofDigest,
    invariant_digest: SpecDigest,
    data: &InductiveInvariantWitnessData,
) -> Result<ProofCert, KernelReject> {
    if data.base_proof.vc_count() == 0 {
        return Err(KernelReject::EmptyProofObject { component: DigestComponent::InductiveBase });
    }
    if data.step_proof.vc_count() == 0 {
        return Err(KernelReject::EmptyProofObject { component: DigestComponent::InductiveStep });
    }
    if data.exit_proof.vc_count() == 0 {
        return Err(KernelReject::EmptyProofObject { component: DigestComponent::InductiveExit });
    }
    if data.base_proof.digest() != base_vc_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::InductiveBase });
    }
    if data.step_proof.digest() != step_vc_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::InductiveStep });
    }
    if data.exit_proof.digest() != exit_vc_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::InductiveExit });
    }
    if data.invariant_digest != invariant_digest {
        return Err(KernelReject::DigestMismatch {
            component: DigestComponent::InductiveInvariant,
        });
    }

    let mut w = TaggedHasher::new(DOMAIN_PROOF_CERT);
    w.write_digest(data.base_proof.digest().as_bytes());
    w.write_digest(data.step_proof.digest().as_bytes());
    w.write_digest(data.exit_proof.digest().as_bytes());
    w.write_digest(&data.invariant_digest.0);

    let rules =
        rule_bits::INDUCTIVE_BASE | rule_bits::INDUCTIVE_STEP | rule_bits::INDUCTIVE_EXIT;
    Ok(ProofCert::seal(proof_key, rules, witness_tags::INDUCTIVE_INVARIANT, w.finish()))
}

pub(crate) fn domain_point_count(min: i128, max: i128) -> u64 {
    u64::try_from(max.abs_diff(min)).unwrap_or(u64::MAX).saturating_add(1)
}

fn check_refinement_witness(
    proof_key: ProofKey,
    spec_digest: SpecDigest,
    impl_digest: BodyDigest,
    domain_min: i128,
    domain_max: i128,
    required_equivalence_digest: ProofDigest,
    data: &RefinementWitnessData,
) -> Result<ProofCert, KernelReject> {
    if data.spec_digest != spec_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::RefinementSpec });
    }
    if data.impl_digest != impl_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::RefinementImpl });
    }
    if domain_min > domain_max {
        return Err(KernelReject::EmptyBoundsRange { min: domain_min, max: domain_max });
    }
    if data.verified_min > domain_min || data.verified_max < domain_max {
        return Err(KernelReject::DomainNotCovered {
            required_min: domain_min,
            required_max: domain_max,
            covered_min: data.verified_min,
            covered_max: data.verified_max,
        });
    }
    // Compare against the span so even a full i128 domain cannot overflow.
    if u128::from(data.checked_points) <= data.verified_max.abs_diff(data.verified_min) {
        return Err(KernelReject::InsufficientRefinementPoints { checked: data.checked_points });
    }
    if data.equivalence_proof.vc_count() == 0 {
        return Err(KernelReject::EmptyProofObject {
            component: DigestComponent::RefinementEquivalence,
        });
    }
    if data.equivalence_proof.digest() != required_equivalence_digest {
        return Err(KernelReject::DigestMismatch {
            component: DigestComponent::RefinementEquivalence,
        });
    }

    let mut w = TaggedHasher::new(DOMAIN_PROOF_CERT);
    w.write_digest(&data.spec_digest.0);
    w.write_digest(&data.impl_digest.0);
    w.write_i128(data.verified_min);
    w.write_i128(data.verified_max);
    w.write_u64(data.checked_points);
    w.write_digest(data.equivalence_proof.digest().as_bytes());

    let rules = rule_bits::REFINEMENT_DOMAIN | rule_bits::REFINEMENT_EQUIV;
    Ok(ProofCert::seal(proof_key, rules, witness_tags::REFINEMENT, w.finish()))
}

fn check_unsafe_discharge_witness(
    proof_key: ProofKey,
    obligation_digest: ObligationDigest,
    required_rule_mask: u32,
    required_backing_digest: ProofDigest,
    data: &UnsafeDischargeWitnessData,
) -> Result<ProofCert, KernelReject> {
    if data.obligation_digest != obligation_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::UnsafeObligation });
    }
    if required_rule_mask == 0 || required_rule_mask & !rule_bits::UNSAFE_RULES != 0
        || data.discharged_rule_mask != required_rule_mask
    {
        return Err(KernelReject::InvalidRuleMask {
            required: required_rule_mask,
            provided: data.discharged_rule_mask,
        });
    }
    if data.backing_proof.vc_count() == 0 {
        return Err(KernelReject::EmptyProofObject { component: DigestComponent::UnsafeBacking });
    }
    if data.backing_proof.digest() != required_backing_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::UnsafeBacking });
    }

    Ok(ProofCert::seal_unsafe(
        proof_key,
        obligation_digest,
        required_rule_mask,
        required_backing_digest,
    ))
}

fn check_smt_unsat_core_witness(
    _proof_key: ProofKey,
    query_digest: QueryDigest,
    logic: SmtLogic,
    min_core_clauses: u32,
    data: &SmtUnsatCoreWitnessData,
) -> Result<ProofCert, KernelReject> {
    if data.query_digest != query_digest {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::SmtQuery });
    }
    if data.logic != logic {
        return Err(KernelReject::SmtLogicMismatch { expected: logic, got: data.logic });
    }
    let effective_min = if min_core_clauses == 0 { 1 } else { min_core_clauses };
    if data.core_clause_count < effective_min {
        return Err(KernelReject::InsufficientUnsatCore {
            provided: data.core_clause_count,
            required_min: effective_min,
        });
    }
    if data.unsat_core_digest == [0u8; 32] {
        return Err(KernelReject::ZeroUnsatCoreDigest);
    }
    let expected_commit = compute_smt_unsat_commitment(
        data.query_digest,
        data.logic,
        data.core_clause_count,
        data.unsat_core_digest,
    );
    if data.contradiction_commitment != expected_commit {
        return Err(KernelReject::DigestMismatch { component: DigestComponent::SmtCommitment });
    }

    // Anyone can compute this commitment for a satisfiable query. The wire
    // witness contains neither clauses nor a refutation to replay.
    Err(KernelReject::MissingSolverProof)
}

// ============================================================================
// Bounded Content-Addressed ProofDb
// ============================================================================

/// Explicit capacity cap for [`ProofDb`] (Rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProofDbLimits {
    pub max_entries: u32,
}

impl ProofDbLimits {
    pub const SHIPPED: ProofDbLimits = ProofDbLimits { max_entries: 65_536 };
    pub const SMALLEST: ProofDbLimits = ProofDbLimits { max_entries: 4 };
}

/// Outcome of inserting a [`ProofCert`] into [`ProofDb`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InsertOutcome {
    Inserted,
    AlreadyCached,
}

/// Typed error returned by [`ProofDb`] operations (Rules 3, 18, 21, 26).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofDbError {
    AllocFailure,
    CapacityExceeded {
        count: u32,
        limit: u32,
    },
    /// Rule 21 (`keys-cover-every-input`): two distinct certificates under one [`ProofKey`] are
    /// always refused, never overwritten.
    ConflictingCertForKey {
        key: ProofKey,
        existing: CertDigest,
        incoming: CertDigest,
    },
    TruncatedData {
        actual_len: usize,
        min_len: usize,
    },
    InvalidMagic,
    ChecksumMismatch,
    LengthMismatch {
        expected: usize,
        actual: usize,
    },
    UnsortedOrDuplicateKey,
    InvalidCertRecord,
}

/// Bounded, zero-stored-allocator content-addressed database mapping [`ProofKey`] -> [`ProofCert`].
///
/// Entries are kept in canonical ascending [`ProofKey`] order for deterministic O(log N) lookups
/// and byte-identical serialization across machines (Rule 25).
pub struct ProofDb<'id> {
    _brand: PhantomData<Brand<'id>>,
    entries: CompactVec<ProofCert>,
    limits: ProofDbLimits,
}

impl<'id> ProofDb<'id> {
    #[inline]
    pub const fn new(limits: ProofDbLimits) -> ProofDb<'id> {
        ProofDb { _brand: PhantomData, entries: CompactVec::new(), limits }
    }

    #[inline]
    pub const fn limits(&self) -> ProofDbLimits {
        self.limits
    }

    #[inline]
    pub fn len(&self) -> u32 {
        match u32::try_from(self.entries.len()) {
            Ok(n) => n,
            Err(_) => self.limits.max_entries,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// A complete snapshot is unavailable until every decoded entry has been
    /// replayed. Use `get` for individual verified entries during replay.
    pub fn entries(&self) -> &[ProofCert] {
        let entries = self.entries.as_slice();
        if entries.iter().all(|cert| cert.replayed) { entries } else { &[] }
    }

    /// Inserts a verified [`ProofCert`], refusing key collisions with differing certificates.
    pub fn insert(
        &mut self,
        cert: ProofCert,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<InsertOutcome, ProofDbError> {
        if !cert.replayed {
            return Err(ProofDbError::InvalidCertRecord);
        }
        let key = cert.proof_key();
        match self.entries.as_slice().binary_search_by_key(&key, ProofCert::proof_key) {
            Ok(idx) => match self.entries.as_mut_slice().get_mut(idx) {
                Some(existing) if *existing == cert => Ok(InsertOutcome::AlreadyCached),
                Some(existing) if !existing.replayed && existing.cert_digest == cert.cert_digest
                    && existing.checked_rules_mask == cert.checked_rules_mask
                    && existing.witness_kind_tag == cert.witness_kind_tag => {
                    *existing = cert;
                    Ok(InsertOutcome::Inserted)
                }
                Some(existing) => Err(ProofDbError::ConflictingCertForKey {
                    key,
                    existing: existing.cert_digest(),
                    incoming: cert.cert_digest(),
                }),
                None => Err(ProofDbError::InvalidCertRecord),
            },
            Err(insert_pos) => {
                let count = self.len();
                if count >= self.limits.max_entries {
                    return Err(ProofDbError::CapacityExceeded {
                        count,
                        limit: self.limits.max_entries,
                    });
                }
                with alloc = *alloc.alloc() { self.entries.try_insert_shift(insert_pos, cert) }
                    .map_err(|_| ProofDbError::AllocFailure)?;
                Ok(InsertOutcome::Inserted)
            }
        }
    }

    /// Looks up a sealed [`ProofCert`] by [`ProofKey`] in O(log N).
    #[inline]
    pub fn get(&self, key: ProofKey) -> Option<ProofCert> {
        let slice = self.entries.as_slice();
        match slice.binary_search_by_key(&key, ProofCert::proof_key) {
            Ok(idx) => slice.get(idx).copied().filter(|cert| cert.replayed),
            Err(_) => None,
        }
    }

    /// Returns `true` when `key` has a cached [`ProofCert`].
    #[inline]
    pub fn contains(&self, key: ProofKey) -> bool {
        self.get(key).is_some()
    }

    /// Encodes the entire [`ProofDb`] into `out` in a deterministic, integrity-checked binary
    /// format (`BLZPRF01` header + sorted entries + trailing 32-byte BLAKE3 checksum).
    pub fn encode(
        &self,
        out: &mut CompactVec<u8>,
    ) -> Result<usize, ProofDbError> using alloc: Alloc<'_> {
        let start_len = out.len();
        let entry_count = u32::try_from(self.entries.len()).map_err(|_| ProofDbError::InvalidCertRecord)?;
        let entries_bytes = self
            .entries
            .len()
            .checked_mul(PROOF_DB_ENTRY_LEN)
            .ok_or(ProofDbError::InvalidCertRecord)?;
        let total_len = PROOF_DB_HEADER_LEN
            .checked_add(entries_bytes)
            .and_then(|v| v.checked_add(PROOF_DB_CHECKSUM_LEN))
            .ok_or(ProofDbError::InvalidCertRecord)?;

        out.try_reserve(total_len).map_err(|_| ProofDbError::AllocFailure)?;
        out.try_extend_from_slice(&PROOF_DB_MAGIC).map_err(|_| ProofDbError::AllocFailure)?;
        let count_bytes = entry_count.to_le_bytes();
        out.try_extend_from_slice(&count_bytes).map_err(|_| ProofDbError::AllocFailure)?;

        for cert in self.entries.as_slice() {
            out.try_extend_from_slice(&cert.proof_key.0)
                .map_err(|_| ProofDbError::AllocFailure)?;
            out.try_extend_from_slice(&cert.cert_digest.0)
                .map_err(|_| ProofDbError::AllocFailure)?;
            let mask_bytes = cert.checked_rules_mask.to_le_bytes();
            out.try_extend_from_slice(&mask_bytes)
                .map_err(|_| ProofDbError::AllocFailure)?;
            out.try_push(cert.witness_kind_tag)
                .map_err(|_| ProofDbError::AllocFailure)?;
        }

        let payload = out
            .as_slice()
            .get(start_len..)
            .ok_or(ProofDbError::InvalidCertRecord)?;
        let checksum = compute_proof_db_checksum(payload);
        out.try_extend_from_slice(&checksum).map_err(|_| ProofDbError::AllocFailure)?;
        Ok(total_len)
    }

    /// Decodes a [`ProofDb`] from deterministic binary bytes, verifying magic, length, trailing
    /// BLAKE3 checksum, capacity limit, strict sorted key order, and valid record invariants.
    pub fn decode(
        bytes: &[u8],
        limits: ProofDbLimits,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProofDb<'id>, ProofDbError> {
        let min_len = PROOF_DB_HEADER_LEN + PROOF_DB_CHECKSUM_LEN;
        if bytes.len() < min_len {
            return Err(ProofDbError::TruncatedData { actual_len: bytes.len(), min_len });
        }

        let magic = bytes.get(0..8).ok_or(ProofDbError::InvalidMagic)?;
        if magic != PROOF_DB_MAGIC {
            return Err(ProofDbError::InvalidMagic);
        }

        let checksum_split = bytes
            .len()
            .checked_sub(PROOF_DB_CHECKSUM_LEN)
            .ok_or(ProofDbError::TruncatedData { actual_len: bytes.len(), min_len })?;
        let payload = bytes
            .get(0..checksum_split)
            .ok_or(ProofDbError::TruncatedData { actual_len: bytes.len(), min_len })?;
        let stored_checksum = bytes
            .get(checksum_split..)
            .ok_or(ProofDbError::TruncatedData { actual_len: bytes.len(), min_len })?;
        let expected_checksum = compute_proof_db_checksum(payload);
        if stored_checksum != expected_checksum {
            return Err(ProofDbError::ChecksumMismatch);
        }

        let count_slice = payload.get(8..12).ok_or(ProofDbError::InvalidCertRecord)?;
        let count = read_u32_le(count_slice).ok_or(ProofDbError::InvalidCertRecord)?;
        if count > limits.max_entries {
            return Err(ProofDbError::CapacityExceeded { count, limit: limits.max_entries });
        }

        let count_usize = usize::try_from(count).map_err(|_| ProofDbError::InvalidCertRecord)?;
        let expected_len = PROOF_DB_HEADER_LEN
            .checked_add(
                count_usize
                    .checked_mul(PROOF_DB_ENTRY_LEN)
                    .ok_or(ProofDbError::InvalidCertRecord)?,
            )
            .and_then(|v| v.checked_add(PROOF_DB_CHECKSUM_LEN))
            .ok_or(ProofDbError::InvalidCertRecord)?;
        if bytes.len() != expected_len {
            return Err(ProofDbError::LengthMismatch {
                expected: expected_len,
                actual: bytes.len(),
            });
        }

        let mut entries =
            LinearGuard::new(CompactVec::new(), move |v: CompactVec<ProofCert>| {
                v.drop_with(*alloc.alloc());
            });
        with alloc = *alloc.alloc() { entries.try_reserve(count_usize) }
            .map_err(|_| ProofDbError::AllocFailure)?;

        let mut offset = PROOF_DB_HEADER_LEN;
        let mut prev_key: Option<ProofKey> = None;
        let mut idx: u32 = 0;
        while idx < count {
            let key_end = offset + 32;
            let cert_end = key_end + 32;
            let mask_end = cert_end + 4;
            let tag_end = mask_end + 1;

            let key_bytes =
                read_bytes32(payload.get(offset..key_end).ok_or(ProofDbError::InvalidCertRecord)?)
                    .ok_or(ProofDbError::InvalidCertRecord)?;
            let cert_bytes = read_bytes32(
                payload.get(key_end..cert_end).ok_or(ProofDbError::InvalidCertRecord)?,
            )
            .ok_or(ProofDbError::InvalidCertRecord)?;
            let mask = read_u32_le(
                payload.get(cert_end..mask_end).ok_or(ProofDbError::InvalidCertRecord)?,
            )
            .ok_or(ProofDbError::InvalidCertRecord)?;
            let tag = *payload.get(mask_end).ok_or(ProofDbError::InvalidCertRecord)?;

            let valid_rules = match tag {
                witness_tags::BOUNDS => {
                    let required = rule_bits::BOUNDS_LOWER | rule_bits::BOUNDS_UPPER;
                    mask == required || mask == (required | rule_bits::BOUNDS_SOLVER)
                }
                witness_tags::INDUCTIVE_INVARIANT => mask == (
                    rule_bits::INDUCTIVE_BASE | rule_bits::INDUCTIVE_STEP | rule_bits::INDUCTIVE_EXIT
                ),
                witness_tags::REFINEMENT => {
                    mask == (rule_bits::REFINEMENT_DOMAIN | rule_bits::REFINEMENT_EQUIV)
                }
                witness_tags::UNSAFE_DISCHARGE => mask != 0 && mask & !rule_bits::UNSAFE_RULES == 0,
                witness_tags::SMT_UNSAT_CORE => false,
                witness_tags::CONTRACT => mask == rule_bits::CONTRACT,
                _ => return Err(ProofDbError::InvalidCertRecord),
            };
            if !valid_rules || key_bytes == [0; 32] || cert_bytes == [0; 32] {
                return Err(ProofDbError::InvalidCertRecord);
            }

            let proof_key = ProofKey(key_bytes);
            if let Some(prev) = prev_key {
                if proof_key <= prev {
                    return Err(ProofDbError::UnsortedOrDuplicateKey);
                }
            }
            prev_key = Some(proof_key);

            let cert = ProofCert {
                replayed: false,
                cert_digest: CertDigest(cert_bytes),
                proof_key,
                checked_rules_mask: mask,
                witness_kind_tag: tag,
            };
            with alloc = *alloc.alloc() { entries.try_push(cert) }
                .map_err(|_| ProofDbError::AllocFailure)?;
            offset = tag_end;
            idx += 1;
        }

        let raw_entries = LinearGuard::dismiss(entries);
        Ok(ProofDb { _brand: PhantomData, entries: raw_entries, limits })
    }

    /// Releases the backing buffer explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.entries.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for ProofDb<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

// ============================================================================
// Tagged deterministic hashing & byte helpers (zero `as` casts, zero raw-key-bytes)
// ============================================================================

pub(crate) struct TaggedHasher {
    inner: blaze_blake3::Hasher,
}

impl TaggedHasher {
    #[inline]
    pub(crate) fn new(domain: &str) -> TaggedHasher {
        TaggedHasher { inner: blaze_blake3::Hasher::new_derive_key(domain) }
    }

    #[inline]
    fn feed_slice(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    #[inline]
    pub(crate) fn write_u8(&mut self, val: u8) {
        let buf = [TAG_U8, val];
        self.feed_slice(&buf);
    }

    #[inline]
    pub(crate) fn write_u32(&mut self, val: u32) {
        let [b0, b1, b2, b3] = val.to_le_bytes();
        let buf = [TAG_U32, b0, b1, b2, b3];
        self.feed_slice(&buf);
    }

    #[inline]
    pub(crate) fn write_u64(&mut self, val: u64) {
        let [b0, b1, b2, b3, b4, b5, b6, b7] = val.to_le_bytes();
        let buf = [TAG_U64, b0, b1, b2, b3, b4, b5, b6, b7];
        self.feed_slice(&buf);
    }

    #[inline]
    pub(crate) fn write_i128(&mut self, val: i128) {
        let tag = [TAG_I128];
        let bytes = val.to_le_bytes();
        self.feed_slice(&tag);
        self.feed_slice(&bytes);
    }

    #[inline]
    pub(crate) fn write_digest(&mut self, digest: &[u8; 32]) {
        let tag = [TAG_DIGEST];
        self.feed_slice(&tag);
        self.feed_slice(digest);
    }

    #[inline]
    pub(crate) fn write_bytes(&mut self, bytes: &[u8]) {
        let len_u64 = match u64::try_from(bytes.len()) {
            Ok(n) => n,
            Err(_) => 0,
        };
        let [b0, b1, b2, b3, b4, b5, b6, b7] = len_u64.to_le_bytes();
        let header = [TAG_BYTES, b0, b1, b2, b3, b4, b5, b6, b7];
        self.feed_slice(&header);
        self.feed_slice(bytes);
    }

    fn write_var(&mut self, ir: &VerifyIr<'_>, var: VarId) -> Result<(), VerifyError> {
        let info = ir.var_info(var)?;
        // Distinct binders may share both spelling and sort.
        self.write_u32(var.0);
        self.write_bytes(ir.var_name(var).as_bytes());
        hash_sort(info.sort, &mut self.inner);
        Ok(())
    }

    fn write_measure(&mut self, ir: &VerifyIr<'_>, measure: Option<ExprId>) -> Result<(), VerifyError> {
        self.write_u8(u8::from(measure.is_some()));
        if let Some(expr) = measure {
            self.write_expr(ir, expr)?;
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn write_expr(&mut self, ir: &VerifyIr<'_>, expr: ExprId) -> Result<(), VerifyError> {
        ir.hash_expr_into(expr, &mut self.inner, 0)
    }

    #[inline]
    pub(crate) fn write_pred(&mut self, ir: &VerifyIr<'_>, pred: PredId) -> Result<(), VerifyError> {
        ir.hash_pred_into(pred, &mut self.inner, 0)
    }

    #[inline]
    pub(crate) fn finish(self) -> [u8; 32] {
        self.inner.finalize()
    }
}

fn compute_proof_db_checksum(payload: &[u8]) -> [u8; 32] {
    let mut w = TaggedHasher::new(DOMAIN_PROOF_DB_CHECKSUM);
    w.write_bytes(payload);
    w.finish()
}

fn read_u32_le(slice: &[u8]) -> Option<u32> {
    let arr: [u8; 4] = match slice.try_into() {
        Ok(a) => a,
        Err(_) => return None,
    };
    Some(u32::from_le_bytes(arr))
}

fn read_bytes32(slice: &[u8]) -> Option<[u8; 32]> {
    match slice.try_into() {
        Ok(a) => Some(a),
        Err(_) => None,
    }
}
