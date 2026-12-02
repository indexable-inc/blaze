//! Typed planted-bug seam for `blaze-sim` soundness and completeness oracle controls (Rule 53).
//!
//! Shipped entry points pass [`blaze_own::planted::NoPlant`] (zero-sized, compiled away).
//! Simulation tests activate individual [`VerifyPlant`] variants to prove the oracle catches each
//! bug class (`SkipNegativeCycleCheck`, `DropLoopInductiveStep`, `IgnoreDisequality`,
//! `SkipCongruencePropagation`).

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Planted bugs for verifying the soundness oracle of `blaze-verify`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerifyPlant {
    /// Normal behavior — no planted bug.
    None,
    /// Skips the final negative-cycle detection pass in Bellman-Ford and falsely claims `Proved`.
    SkipNegativeCycleCheck,
    /// Drops the loop inductive-step obligation `(invariant && cond) ==> wp(body, invariant)`.
    DropLoopInductiveStep,
    /// Ignores asserted disequalities (`x != y`) during theory checking.
    IgnoreDisequality,
    /// Skips congruence propagation (`a == b ==> f(a) == f(b)` and `len(a) == len(b)`).
    SkipCongruencePropagation,
}

impl Plants for VerifyPlant {}
