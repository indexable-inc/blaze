//! Blaze's `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` formal verification and
//! abstract interpretation engine with zero stored allocators and Rule-74 proof tokens.
//!
//! # Six Formal Engines
//!
//! 1. [`octagon`]: Miné Octagon abstract domain over `2n` signed variables (`±v_i ± v_j <= c`),
//!    Galois connections (`alpha`/`gamma`), tight integer closure with strengthening, exact
//!    transfer functions, standard & threshold widening, narrowing, and
//!    [`BoundsCheckElidedProof`].
//! 2. [`sct`]: Lee-Jones-Ben-Amram Size-Change Termination over transitive call-graph composition
//!    and idempotent cycle checks, emitting [`TerminatingLoopProof`].
//! 3. [`tv`]: Per-pass symbolic Translation Validation & Poison/UB refinement over compact
//!    SSA/CFG IR, emitting BLAKE3-sealed [`ValidatedTransformProof`].
//! 4. [`cegar`]: Counterexample-Guided Abstraction Refinement using Cartesian Octagon predicate
//!    abstraction and Craig-style interpolant discovery, emitting [`CegarSafetyProof`] or a
//!    verified [`RealCounterexample`].
//! 5. [`rely_guarantee`]: Compositional Rely-Guarantee concurrency verifier over 2-state Octagons,
//!    emitting [`RelyGuaranteeProof`].
//! 6. [`stutter`]: Namjoshi well-founded stuttering simulation (`#[blaze::refines]`), emitting
//!    [`StutteringRefinementProof`] or a minimal distinguishing [`StutterCounterexample`].

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod cegar;
pub mod error;
pub mod octagon;
pub mod plant;
pub mod rely_guarantee;
pub mod sct;
pub mod stutter;
pub mod tv;

#[cfg(test)]
mod tests;

pub use cegar::{
    CegarConfig, CegarError, CegarOutcome, CegarSafetyProof, CegarSystem, CegarTransition,
    MAX_CEGAR_PREDICATES, RealCounterexample, verify_cegar,
};
pub use error::{FormalError, ProofDigest};
pub use octagon::{
    Bound, BoundsCheckElidedProof, BoundsProofError, OctAssign, OctConstraint, Octagon, VarId, bar,
};
pub use plant::FormalPlant;
pub use rely_guarantee::{
    ConcurrentProgram, RelationConstraint, RelyGuaranteeProof, RgError, RgStep, ThreadSpec,
    verify_rely_guarantee, verify_rely_guarantee_planted,
};
pub use sct::{
    CallArc, CallSpec, DEFAULT_MAX_CLOSURE_GRAPHS, FuncId, ParamEdge, ParamIdx, SctFailure,
    SctProgram, TerminatingLoopProof, verify_termination, verify_termination_planted,
};
pub use stutter::{
    Lts, ObsLabel, StateId, StutterCounterexample, StutterError, StutterOutcome,
    StutterRefusalReason, StutteringRefinementProof, verify_stuttering_simulation,
};
pub use tv::{
    BlockId, EvalOutcome, FuncIr, IrBlock, IrOp, MAX_CFG_DEPTH, Terminator, TvRejection, ValId,
    ValidatedTransformProof, digest_ir, eval_ir, validate_transform, validate_transform_planted,
};
