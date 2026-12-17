//! `blaze-kernel`: Public Narrow-Waist Universal Proof Kernel for Blaze.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero stored allocators,
//! zero ambient state. Separates a small trusted kernel from untrusted
//! pluggable solvers that all discharge into the exact same narrow waist:
//!
//! 1. **[`graph`] (`KernelGraph`, `DefHash`, `NodeKind`, `NodeIdx`)**: 5-kind (`Data`, `Term`,
//!    `Spec`, `Rule`, `Lowering`) content-addressed BLAKE3 single-slab SoA graph with O(1)
//!    deduplicating interning and invariant-branded 4-byte indices.
//! 2. **[`kernel`] (`ProofKernel`, `MemSafetyProof`, `VerifiedMemSafety`, `KernelProof`,
//!    `ProofProducer`)**: Single-pass kernel with trusted assumption lookups
//!    verifying QTT `{Zero, One, Many}` multiplicities & ghost erasure (reusing `blaze_qtt::Qty`),
//!    definitional/congruence equality, checked interval/difference arithmetic, Horn-clause proof
//!    trees, non-monotonic linear resource/frame traces, and zero-overhead cross-game composition.
//! 3. **[`egglog`] (`EGraph`, `EgglogEngine`)**: Untrusted e-graph (union-find + hashcons +
//!    congruence closure + proof-forest explanation) fused with a seminaive indexed hash-join
//!    Horn-clause engine. Indexing new facts costs `O(|delta|)` on average per iteration.
//!    Join work additionally depends on the number of matching candidates.
//! 4. **[`resource`] (`ResourceSolver`)**: Untrusted non-monotonic linear resource, loan,
//!    lexical region teardown, and `P * Q` frame-splitting solver.
//! 5. **[`arith`] (`ArithOracle`)**: Untrusted exact `i128` interval & difference-logic oracle
//!    for bounds elimination and disjoint byte-slice proofs.
//! 6. **[`games`] (`RustTraitGame`, `BorrowGame`, `RegionGame`, `SepLogicGame`)**: Four pluggable
//!    library games over the shared solver basis discharging into the exact same `MemSafetyProof`
//!    waist with zero runtime overhead.
//!
//! Verification is relative to the supplied assumptions. Consumers must establish trust in
//! rules, base facts and equality axioms independently of the proof producer.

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

pub mod arith;
pub mod egglog;
pub mod games;
pub mod graph;
pub mod kernel;
pub mod resource;

#[cfg(test)]
mod tests;

pub use arith::{ArithError, ArithOracle, ArithQuery, Interval, MAX_ARITH_EDGES, MAX_ARITH_VARS};
pub use egglog::{
    EGraph, EgglogEngine, EgglogError, EgglogQuery, EqUnionRule, FuelBudget, SaturationStats,
};
pub use games::{
    BorrowGame, BorrowProgram, FrameSplitSpec, GameError, RegionGame, RegionProgram,
    RustTraitGame, SepLogicGame, SepLogicProgram, TraitQuery,
};
pub use graph::{
    DefHash, GraphError, InternResult, KernelGraph, NodeColumns, NodeIdx, NodeInput, NodeKind,
    NodeView,
};
pub use kernel::{
    AccessMode, ArgPattern, ArithClaim, ArithProof, Atom, BoundaryContract, CallBinding,
    CalleeInvocation, CompositionProof, DeclaredEqAxiom, DiffEdgeWitness, DisjointClass, EClassId,
    EqStep, EqTermNode, EqualityProof, Fact, HornClause, KernelError, KernelProof, LoanId,
    MAX_ARITY, MAX_BODY_ATOMS, MAX_BOUNDARY_SLOTS, MAX_DIFF_CHAIN, MAX_ENODE_ARITY,
    MAX_NEQ_CONSTRAINTS, MAX_QTT_CERT_BINDINGS, MAX_QTT_CERT_DEPTH, MAX_RULE_VARS,
    MAX_TRACKED_LOANS, MAX_TRACKED_RESOURCES, MemSafetyProof, ProofKernel, ProofProducer,
    ProofStep, ProofTree, QttBindingDecl, QttCheckOp, QttTermCert, Qty, RelationId, ResourceId,
    ResourceOp, ResourceProof, ResourceSlot, RuleId, SafetyGameKind, ScopeId, StepDerivation,
    TermOp, VerifiedArith, VerifiedDerivation, VerifiedEquality, VerifiedMemSafety, VerifiedQtt,
    VerifiedResource, compute_arith_proof_digest, compute_eq_proof_digest,
    compute_mem_safety_digest, compute_proof_tree_digest, compute_resource_proof_digest,
    hash_eq_term,
};
pub use resource::{ResourceError, ResourceQuery, ResourceSolver};
