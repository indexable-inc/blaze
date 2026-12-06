//! Planted-bug switches for `blaze-gpu-emit` differential simulation controls (Rule 43 / D165).
//!
//! Shipped entry points pass [`blaze_fixed::planted::NoPlant`], so every branch compiles away at
//! zero cost. Differential DST controls pass [`blaze_fixed::planted::Plant`] to prove the
//! structurizer oracle catches each bug class.

/// Known-bad structurizer mutations used as negative controls in the `blaze-sim` DST.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StructurizePlant {
    /// Corrupts the target scope depth of a structured `Break` jump (off-by-one break depth).
    WrongBreakDepth,
    /// Drops a structured `Continue` loop-latch backedge instead of repeating the loop header.
    DropLoopLatch,
}

/// Known-bad GPU safety verifier mutations used as negative controls in safety tests / DSTs (Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SafetyPlant {
    /// Skips the uniformity / convergent-barrier verification pass entirely.
    SkipUniformityCheck,
    /// Skips tainting loads from mutable (`Global`/`Shared`/`Local`/`Generic`) memory as `Varying`.
    SkipMutableLoadTaint,
    /// Skips checking convergent `Op::Call` sites under divergent control flow.
    SkipConvergentCallCheck,
    /// Skips the non-terminating / infinite-loop successor post-dominator fix (reintroduces the
    /// TinyWGSL deadlock false negative where an exit-less branch lets a post-branch barrier pass).
    SkipInfiniteLoopPostdomFix,
    /// Skips propagating divergent `branch_lvl` onto outgoing edge block parameters of `Br`/`Switch`.
    SkipBranchEdgeTaint,
    /// Skips the `Pod` / raw-pointer / buffer-bounds verification & clamping plan pass.
    SkipBoundsAndPodCheck,
    /// Skips the GPU loop-fuel / static-bound instrumentation pass.
    SkipLoopFuelPass,
}
