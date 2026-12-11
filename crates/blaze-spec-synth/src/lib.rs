//! `blaze-spec-synth`: Spec-First Verified Synthesis Engine for Blaze.
//!
//! End-to-end `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` synthesis pipeline
//! turning declarative `#[blaze::spec]` contracts into Lean-4-proved, interleaved-A/B-verified
//! native implementations:
//!
//! 1. **[`spec`] (`SpecExpr`, `Precondition`, `Postcondition`, `SpecDecl`, `eval_spec`)**:
//!    Pure total 64-bit bitvector + boolean + conditional DAG IR mapping 1-to-1 to
//!    `BlazeSemantics.Air.AirExpr`, with exact Alive2 UB/div-by-zero semantics and
//!    deterministic DAG [`blaze_bench::SiliconCost`] lowering.
//! 2. **[`oracle`] (`run_differential_oracle`, `Counterexample`)**:
//!    Zero-allocation pre-filter testing exhaustive boundary vectors, precondition-aware domain
//!    sweeps, and deterministic `blaze_rng::SplitMix64` vectors before invoking Lean 4,
//!    immediately shrinking any soundness failure to a minimal [`Counterexample`].
//! 3. **[`lean_proof`] (`emit_lean_proof_into`, `verify_proof_receipt`, `VerifiedProofReceipt`)**:
//!    Emits self-contained Lean 4.35.0 equivalence modules importing `BlazeSemantics.Air` and
//!    `Std.Tactic.BVDecide`, enforces zero banned tokens (`sorry`, `axiom`, `unsafe`, `admit`,
//!    `implemented_by`, `native_decide`), and seals Rule-74 BLAKE3 proof receipts.
//! 4. **[`pipeline`] (`SpecSynthPipeline`, `SynthesisVerdict`, `SynthesisRun`)**:
//!    Drives `SpecDecl -> CandidateSet -> DiffOracleFilter -> CostRank -> EmitLeanProof ->
//!    VerifyProofReceipt -> InterleavedABBenchGate -> SynthesisVerdict::Promoted`.
//! 5. **[`builtin_specs`]**:
//!    Six canonical low-level Blaze synthesis benchmarks (`is_pow2_u64`, `align_up_pow2_u64`,
//!    `branchless_min_u64`, `has_zero_byte_swar`, `div_by_pow2_u64`, `mod_pow2_u64`) with
//!    fast SWAR/branchless/shift-mask candidates and intentionally-buggy decoys.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(blaze::as_cast)]

pub mod builtin_specs;
pub mod lean_proof;
pub mod oracle;
pub mod pipeline;
pub mod spec;

#[cfg(test)]
mod tests;

pub use builtin_specs::{
    BUILTIN_SPEC_COUNT, SpecBundle, align_up_pow2_u64_bundle, all_builtin_specs,
    branchless_min_u64_bundle, div_by_pow2_u64_bundle, has_zero_byte_swar_bundle,
    is_pow2_u64_bundle, mod_pow2_u64_bundle,
};
pub use lean_proof::{
    EXPECTED_LEAN_VERSION, LeanEmitError, LeanProofModule, LeanSourceBuf, MAX_LEAN_PROOF_BYTES,
    NameBuf, ProofReceiptClaim, ProofVerifyError, VerifiedProofReceipt, audit_lean_source,
    digest_spec_decl, digest_spec_expr, emit_lean_proof_into, verify_proof_receipt,
};
pub use oracle::{
    Counterexample, DEFAULT_ORACLE_RANDOM_VECTORS, DEFAULT_ORACLE_SEED, OracleConfig, OracleError,
    OracleVerdict, run_differential_oracle,
};
pub use pipeline::{
    BenchRunner, Candidate, CandidateEvaluation, CandidateSet, CandidateStage, CandidateStrategy,
    EvalInterleavedRunner, MAX_CANDIDATES, PipelineConfig, PipelineError, ProofVerifier,
    RejectingProofVerifier, RejectionReason, SiliconModeledBenchRunner, SpecSynthPipeline,
    StructuralLeanReceiptVerifier, SynthesisRun, SynthesisVerdict,
};
pub use spec::{
    BinOp, CostObjective, ExprId, IntCond, MAX_ARITY, MAX_EXPR_NODES, Postcondition, Precondition,
    PrimitivePrecond, SpecBuilder, SpecDecl, SpecError, SpecExpr, SpecNode, UnOp, ValId, Width,
    estimate_silicon_cost, eval_spec,
};
