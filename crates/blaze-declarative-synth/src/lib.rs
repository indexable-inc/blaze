//! `blaze-declarative-synth`: Spec-Only Declarative Synthesis Engine for Blaze.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` synthesis engine with zero
//! third-party dependencies and zero heap allocation:
//!
//! 1. **[`decl`] (`SpecOnlyFn`, `SpecProp`, `SynthObjective`, `TargetChip`)**:
//!    Spec-only function declarations with **zero hand-written implementation body** — capturing
//!    parameter types, QTT multiplicities, `requires`, `ensures`, optimization objective, and
//!    target silicon chip.
//! 2. **[`underspec`] (`UnderSpecAuditor`, `CheaterKind`, `UnderSpecWarning`)**:
//!    "Monkey's-Paw" under-specification detector testing trivial cheating implementations
//!    (`ReturnZero`, `ReturnConstant`, `ReturnEmpty`, `ReturnIdentity`, `ReturnFirstArg`,
//!    `ReturnAllZerosSameLen`, `DropHalf`) before synthesis, catching missing invariants such as
//!    omitting `IsPermutation` on an `IsSorted` contract.
//! 3. **[`rel_plan`] (`RelQuery`, `RelOp`, `TableStats`, `PhysicalPlan`, `RelPlanner`)**:
//!    Declarative `Table<T>` relational query planner turning `Filter`, `Project`, `HashJoin`,
//!    `SortBy`, `GroupAggregate`, and `Limit` specs plus `IsSorted`/`Associative` invariants into
//!    cost-optimal physical execution plans (`BinarySearchPointLookup`, `HashJoinBuildProbe`,
//!    `MergeJoinSorted`, `SimdColumnarScanSoa`, `ParallelTreeReduce`, `TopKHeap`).
//! 4. **[`cache`] (`ProvenImplKey`, `ProvenImplRecord`, `ProvenImplCache`)**:
//!    Domain-separated BLAKE3 content-addressed O(1) proven-implementation cache keyed by
//!    `BLAKE3("blaze-decl-synth-v1" || canonical_spec || target_chip || objective)`.
//! 5. **[`synth`] (`SynthOrchestrator`, `SynthStage`, `LeanObligation`, `BenchAbGate`)**:
//!    Explicit end-to-end state machine:
//!    `AuditUnderSpec -> LookupProvenCache -> SynthesizeCandidates -> VerifyAgainstEnsuresAndQtt
//!     -> EmitLeanObligation -> BenchmarkAB -> StoreProvenImpl`.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(
    blaze::sans_io_core,
    blaze::std_use,
    blaze::implicit_allocator,
    blaze::process_static,
    blaze::as_cast
)]

pub mod cache;
pub mod decl;
pub mod rel_plan;
pub mod synth;
pub mod underspec;

#[cfg(test)]
mod tests;

pub use cache::{
    CACHE_DOMAIN_TAG, CacheError, DEFAULT_CACHE_SLOTS, ProvenImplCache, ProvenImplKey,
    ProvenImplRecord, SiliconCostSummary, SynthStrategy,
};
pub use decl::{
    AssocOp, CapacityExceeded, FixedStr, FixedVec, MAX_PARAMS, MAX_PROPS, ParamDecl, ParamList,
    PropList, QttUsage, SpecDeclError, SpecOnlyFn, SpecProp, SpecTy, SynthObjective, TargetChip,
    ValueRef, hash_spec_canonical,
};
pub use rel_plan::{
    ColumnSchema, EvaluatedPlan, FilterPred, MAX_COLUMNS, MAX_PLAN_CANDIDATES,
    MAX_QUERY_INVARIANTS, MAX_REL_NODES, MAX_TABLES, PhysicalPlan, PlanCost, RelNodeId, RelOp,
    RelPlanError, RelPlanner, RelQuery, SynthesizedRelPlan, TableDescriptor, TableStats,
    ceil_log2_u64, hash_physical_plan_canonical, hash_rel_query_canonical,
};
pub use synth::{
    AnalyticalBenchGate, BenchAbGate, BenchAbOutcome, CandidateKernel, CandidatePool,
    ExternalLlmSynthesizer, LeanObligation, LeanObligationSummary, LeanProofDischarger,
    MAX_LEAN_OBLIGATION_BYTES, MAX_SYNTH_CANDIDATES, MAX_TRACE_STAGES, NoopLlmSynthesizer,
    StructuralLeanDischarger, SynthCandidate, SynthError, SynthOrchestrator, SynthReport,
    SynthRequest, SynthStage, SynthStatus, SynthTrace, compute_candidate_ir_hash,
    emit_lean_obligation,
};
pub use underspec::{
    CHEATER_BANK, CheaterKind, CustomPropOracle, EvalVal, MAX_CHEATER_WARNINGS, MAX_WITNESS_CASES,
    MAX_WITNESS_LEN, RejectUnknownCustomOracle, SeqBuf, SuggestedInvariant, UnderSpecAuditReport,
    UnderSpecAuditor, UnderSpecError, UnderSpecWarning, WitnessInput, eval_spec_prop,
    generate_valid_witnesses, resolve_value_ref, run_cheater,
};
