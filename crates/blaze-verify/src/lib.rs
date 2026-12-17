//! `blaze-verify`: fast `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`
//! unbounded inductive deductive verifier and SMT-LIB2 bridge for `requires` / `ensures` /
//! `invariant` contracts (`#[blaze::verified]`).
//!
//! - [`ir`]: flat-arena IR (`VerifyIr`, `Expr`, `Pred`, `Stmt`, `FnContract`) with dense typed
//!   IDs (`VarId`, `ExprId`, `PredId`, `StmtId`), `i128` internal arithmetic, and **zero stored
//!   allocators** (`CompactVec` + `&BrandedAlloc<'id, Alloc<'_>>` + `DropWith`).
//! - [`vc`]: unbounded inductive Hoare/WP VC generator (`generate_vcs`) proving loop invariants
//!   and safety obligations for ALL `N ∈ 0..usize::MAX` without loop unrolling, with
//!   frame-preserving havoc over loop-modified variables.
//! - [`solver`]: fast in-process difference-logic (Bellman-Ford negative-cycle detection) +
//!   0-slack SCC congruence closure + disequality split-on-demand + interval arithmetic prover
//!   returning unforgeable [`VerifiedProof`] (Rule 74), self-verified concrete
//!   [`Verdict::Counterexample`], or explicit [`Verdict::Unknown`] (Rule 3).
//! - [`smtlib2`]: deterministic `#![no_std]` SMT-LIB2 emitter (`QF_LIA` / `QF_BV`) writing into
//!   a bounded caller buffer for any `Unknown` obligation or external solver audit.
//! - [`plant`]: typed planted-bug seam (`VerifyPlant`) for `blaze-sim` soundness oracle controls.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

/// Keep scratch storage paired with its release capability across early returns.
fn scratch_vec<'a, T>(alloc: Alloc<'a>) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc))
}

pub mod codedb;
pub mod hint;
pub mod ir;
pub mod laws;
pub mod plant;
pub mod proof_db;
mod rewrite;
pub mod smtlib2;
pub mod solver;
pub mod spec;
pub mod tv_cert;
pub mod unsafe_prove;
pub mod vc;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_2040;

pub use codedb::{
    AddItemOpts, CallEdge, CodeDb, CodeDbError, CodeDbLimits, HotUnverifiedEntry,
    HotUnverifiedResult, ItemProofStatus, ItemRecord, NameSpan, ObligationSpan,
    ProofCoverageSummary, SpecChange, SpecImpactResult, UnprovenUnsafeHit, UnprovenUnsafeResult,
};
pub use hint::ProofHint;
pub use ir::{
    CmpOp, Expr, ExprId, FnContract, FnMode, FuncArity, FuncSymId, FuncSymInfo, IntSort, Model,
    ModelBinding, ModelKey, Pred, PredId, ProveBudget, StepBudget, Stmt, StmtId, VarId, VarInfo, VcId,
    VerifyError, VerifyIr, VerifyLimits,
};
pub use laws::{
    ALGEBRAIC_LAW_CERT_DOMAIN, AlgebraicLawForm, LawCheckResult, LawFuel, LawKind, LawObligation,
    LawPlant, LawProofHint,
    LawProofWitness, LeanTheorem, LeanTheoremError, NeedsProofReason, ProofFnLawDecl,
    ProofFnLawError, TraitLaw, VerifiedLawProof, VerifiedLawSet, Witness, WitnessReason,
    check_law_obligation, emit_lean_law_obligation, falsify_hash_eq_laws,
    falsify_hash_eq_laws_planted, falsify_ord_laws, falsify_ord_laws_planted,
    falsify_pattern_domain_laws, falsify_pattern_domain_laws_planted,
};
pub use plant::VerifyPlant;
pub use proof_db::{
    BodyDigest, BoundsWitnessData, CertDigest, DigestComponent, InductiveInvariantWitnessData,
    InsertOutcome, ItemId, KernelReject, ObligationDigest, ObligationKind, ProofCert, ProofDb,
    ProofDbError, ProofDbLimits, ProofKernel, ProofKey, ProofObligation, ProofWitness, QueryDigest,
    RefinementWitnessData, SmtUnsatCoreWitnessData, SpecDigest, UnsafeDischargeWitnessData,
    compute_smt_unsat_commitment, rule_bits, witness_tags,
};
pub use smtlib2::{SmtEmitError, SmtLogic, emit_smtlib2};
pub use rewrite::{lower_ite_and_bool_terms, substitute_expr, substitute_pred};
pub use spec::{
    LemmaContract, SpecDef, SpecEnv, SpecInstantiation, UnfoldFuel, instantiate_spec_definitions,
};
pub use solver::{
    AssumeWitness, ProofDigest, UnknownReason, Verdict, VerifiedProof, prove_pred,
    SpecVerdict, prove_pred_with_specs, verify_contract_with_specs, verify_spec_def_termination,
    prove_pred_planted, prove_pred_with_budget, verify_contract, verify_contract_planted,
    verify_contract_with_budget,
};
pub use tv_cert::{
    AssumeAtom, AssumeHint, AssumeLowerReport, AssumeScope, RegMapEntry, TvAirBlock, TvAirInst,
    TvAirTerm, TvBinOp, TvCertDigest, TvCertError, TvCertReport, TvCertificate, TvExprId,
    TvExprNode, TvIntCond, TvUnOp, TvWidth, assume_hint_to_tv_inst, compute_tv_cert_digest,
    emit_transval_cert, lower_contract_to_assume_hints, lower_pred_to_assume_hints,
    verify_contract_and_lower_assumes,
};
pub use unsafe_prove::{
    AxiomReasonDigest, BoundsFailure, BoundsDischarge, BoundsScopeDischarge, BoundsTarget, DerefAccess,
    EntryParamFacts, EntryParamKind,
    RefinementCounterexample, RefinementOutcome, RefinementSpec, UnsafeCachedDischarge,
    UnsafeDischargeOutcome, UnsafeObligation, UnsafeObligationKind, UnsafeProofStatus,
    UnsafeProveError, check_refinement, prove_or_reuse_unsafe_obligation,
    synthesize_valid_entry_assumptions, verify_bounds_hazard, verify_bounds_scope,
    write_unproven_diagnostic,
};
pub use vc::{
    BoundsObligation, VcKind, VcObligation, VcSet, generate_spec_termination_vcs, generate_vcs,
    generate_vcs_planted, generate_vcs_with_specs,
};
