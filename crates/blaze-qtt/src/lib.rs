//! `blaze-qtt`: Quantitative Dependent Type System (`0`/`1`/`ω` multiplicities + ghost erasure),
//! Automatic Refinement & Difference-Logic Discharger with `BlazeSemantics` Lean 4 Obligation
//! Export, and Opt-In Structural & Well-Founded Termination Checker (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party dependencies).
//!
//! 1. **[`qtt`] (`Qty`, `check_qtt`, `erase_ghost`)**: Exact `{0, 1, ω}` Quantitative Type Theory
//!    semiring verifying strict ghost erasure (`ghost_nodes_remaining == 0`, rejecting any
//!    `Zero -> Runtime` flow with [`QttError::GhostLeakToRuntime`]), exact-once linearity with
//!    branch-arm agreement (`LinearDropped`, `LinearDuplicated`, `LinearBranchMismatch`), and
//!    zero-cost observation of `Many`/`One` values inside `Zero` proof contexts (`0 * ω = 0`).
//! 2. **[`refine`] (`LinExpr`, `RefPred`, `PredArena`, `discharge`)**: Canonical linear integer
//!    normalizer, integer difference-logic Bellman-Ford solver with sound counterexample
//!    verification, interval propagation for no-overflow proofs, power-of-two/alignment/modular
//!    preservation, and `BlazeSemantics`-compatible Lean 4 proof obligation generation for
//!    nonlinear or inductive properties.
//! 3. **[`termination`] (`FnMode`, `TermGraph`, `check_termination`, `derive_nat_measure_rel`)**:
//!    Opt-in well-founded lexicographic termination checker enforced strictly on
//!    `Ghost`/`Proof`/`PureTotal` functions while explicitly skipping `Runtime` actor `loop {}`s
//!    and drivers.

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

pub mod qtt;
pub mod refine;
pub mod termination;

#[cfg(test)]
mod tests;

pub use qtt::{
    BindingId, ErasedIr, ErasedParam, ErasedRhs, ErasedStmt, LeakSite, MAX_EVAL_STORES,
    MAX_QTT_BINDINGS, MAX_QTT_BRANCH_DEPTH, MAX_QTT_CALL_ARGS, MAX_QTT_STMTS, QttBinOp,
    QttCheckReport, QttError, QttIr, QttParam, QttRhs, QttStmt, Qty, RuntimeEvalOutcome,
    RuntimeQty, check_qtt, erase_ghost, eval_erased_runtime, eval_qtt_runtime,
};
pub use refine::{
    Counterexample, DischargeResult, LeanGoal, LeanObligationBuf, LeanReason, LinExpr,
    MAX_ASSUMPTIONS, MAX_CASE_SPLITS, MAX_CEX_VARS, MAX_DIFF_EDGES, MAX_DIFF_NODES, MAX_DIFF_VARS,
    MAX_LEAN_BUF, MAX_LIN_TERMS, MAX_MOD_FACTS, MAX_PREDS, MAX_VAR_NAMES, PredArena, PredId,
    ProofStep, RefPred, RefineError, VarId, VarNames, discharge, discharge_simple,
    verify_counterexample,
};
pub use termination::{
    CallEdgeSpec, FnMode, FuncId, FuncTermDecl, MAX_MEASURE_ARITY, MAX_TERM_CALLS, MAX_TERM_FUNCS,
    MeasureDomain, MeasureRel, MeasureSpec, TermGraph, TerminationError, TerminationReport,
    check_termination, derive_nat_measure_rel,
};
